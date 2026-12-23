/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Original Lean 4 formalization code and newly synthesized certificate entries are
released under the MIT license (see LICENSE). Adapted order-6 basis graph indexing
and flag-algebra certificate structures/tables from Chucheng Xiang ([Xia2026b])
are subject to CC-BY-4.0 attribution terms (see THIRD_PARTY_NOTICES.md and ATTRIBUTION.md).
-/
module

public import CH96a.GraphCore
public import CH96a.Kronecker
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CH96a.PSD

open scoped BigOperators

/-- Universal Kronecker base `B = 2^48`. Exceeds `2^42 + 20 * 2^42 = 21 * 2^42 < 2^48` for all
43 PSD blocks (`max|Q| < 2^42`, `max|V| < 2^21`, `max_r = 20`). -/
def KBASE : Nat := 281474976710656

/-- Right-fold Horner evaluation of a function `f : Nat → Nat` over `0 .. n - 1` at base `b`:
`hornerFn b f n = ∑ i < n, f i * b ^ i`. -/
def hornerFn (b : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | lo, n + 1 => f lo + b * hornerFn b f (lo + 1) n

theorem hornerFn_eq_sum (b : Nat) (f : Nat → Nat) (lo n : Nat) :
    hornerFn b f lo n = ∑ i : Fin n, f (lo + i.val) * b ^ i.val := by
  induction n generalizing lo with
  | zero => simp [hornerFn]
  | succ n ih =>
    rw [hornerFn, ih (lo + 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : lo + 1 + i.val = lo + (i.val + 1) := by omega
    rw [hidx]
    ring

/-- 2D Horner packing of `f : Nat → Nat → Nat` over `i < m`, `j < w` at base `B`:
`horner2D B f m w = ∑ j < w, ∑ i < m, f i j * B ^ (i + m * j)`. -/
def horner2D (B : Nat) (f : Nat → Nat → Nat) (m : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j0, w + 1 => hornerFn B (fun i => f i j0) 0 m + (B ^ m) * horner2D B f m (j0 + 1) w

/-- Variant taking precomputed `BM = B ^ m` so the kernel NEVER calls `Nat.pow B m`! -/
def horner2DFast (B BM : Nat) (f : Nat → Nat → Nat) (m : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j0, w + 1 => hornerFn B (fun i => f i j0) 0 m + BM * horner2DFast B BM f m (j0 + 1) w

theorem horner2DFast_eq_sum (B BM m : Nat) (hBM : BM = B ^ m) (f : Nat → Nat → Nat) (j0 w : Nat) :
    horner2DFast B BM f m j0 w =
      ∑ j : Fin w, ∑ i : Fin m, f i.val (j0 + j.val) * B ^ (i.val + m * j.val) := by
  subst hBM
  induction w generalizing j0 with
  | zero => simp [horner2DFast]
  | succ w ih =>
    rw [horner2DFast, ih (j0 + 1), hornerFn_eq_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Nat.mul_zero, Nat.zero_add, Fin.val_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : j0 + 1 + j.val = j0 + (j.val + 1) := by omega
    have hexp : i.val + m * (j.val + 1) = m + (i.val + m * j.val) := by ring
    rw [hidx, hexp, pow_add]
    ring

/-- Sum of `r` Kronecker column products `(Ap*Cm + Am*Cp, Ap*Cp + Am*Cm)` for chunk `[j0, j0 + w)`. -/
def sumKronCols (B BM : Nat) (m j0 w : Nat) (V : Nat → Nat → SVal) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let (lhsRest, rhsRest) := sumKronCols B BM m j0 w V k
    let ap := hornerFn B (fun i => (V i k).pos) 0 m
    let am := hornerFn B (fun i => (V i k).neg) 0 m
    let cp := hornerFn BM (fun j => (V j k).pos) j0 w
    let cm := hornerFn BM (fun j => (V j k).neg) j0 w
    (lhsRest + (ap * cm + am * cp), rhsRest + (ap * cp + am * cm))

theorem sumKronCols_eq_sums (B BM m : Nat) (hBM : BM = B ^ m) (j0 w r : Nat) (V : Nat → Nat → SVal) :
    sumKronCols B BM m j0 w V r =
      (∑ k : Fin r,
        ((∑ i : Fin m, (V i.val k.val).pos * B ^ i.val) * (∑ j : Fin w, (V (j0 + j.val) k.val).neg * B ^ (m * j.val)) +
         (∑ i : Fin m, (V i.val k.val).neg * B ^ i.val) * (∑ j : Fin w, (V (j0 + j.val) k.val).pos * B ^ (m * j.val))),
       ∑ k : Fin r,
        ((∑ i : Fin m, (V i.val k.val).pos * B ^ i.val) * (∑ j : Fin w, (V (j0 + j.val) k.val).pos * B ^ (m * j.val)) +
         (∑ i : Fin m, (V i.val k.val).neg * B ^ i.val) * (∑ j : Fin w, (V (j0 + j.val) k.val).neg * B ^ (m * j.val)))) := by
  subst hBM
  induction r with
  | zero => simp [sumKronCols]
  | succ r ih =>
    rw [sumKronCols, ih]
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, hornerFn_eq_sum]
    have hpow : ∀ j : Fin w, (B ^ m) ^ j.val = B ^ (m * j.val) := fun j => (pow_mul B m j.val).symm
    simp_rw [Nat.zero_add, hpow]

/-- Check a single column-chunk `[j0, j0 + w)` of `Q == V * V^T` via ONE Kronecker `Nat.beq`! -/
def checkKronChunk (BM m j0 w r : Nat) (Q : Nat → Nat → SVal) (V : Nat → Nat → SVal) : Bool :=
  let qp := horner2DFast KBASE BM (fun i j => (Q i j).pos) m j0 w
  let qm := horner2DFast KBASE BM (fun i j => (Q i j).neg) m j0 w
  let (kl, kr) := sumKronCols KBASE BM m j0 w V r
  Nat.beq (qp + kl) (qm + kr)

/-- Soundness of `checkKronChunk`: given `BM = KBASE ^ m`, `r ≤ 20`, `|Q i j| ≤ 2^42`, `|V i k| ≤ 2^21`,
and `checkKronChunk BM m j0 w r Q V = true`, EVERY entry `(i, j0 + j)` equals `∑ k, V i k * V (j0+j) k`! -/
theorem checkKronChunk_sound {BM m j0 w r : Nat}
    (hBM : BM = KBASE ^ m) (hr : r ≤ 60)
    (Q : Nat → Nat → SVal) (V : Nat → Nat → SVal)
    (hQbound : ∀ (i : Fin m) (j : Fin w), (Q i.val (j0 + j.val)).pos + (Q i.val (j0 + j.val)).neg ≤ 4398046511104)
    (hVbound : ∀ (i : Fin m) (k : Fin r), (V i.val k.val).pos + (V i.val k.val).neg ≤ 2097152)
    (hVboundC : ∀ (j : Fin w) (k : Fin r), (V (j0 + j.val) k.val).pos + (V (j0 + j.val) k.val).neg ≤ 2097152)
    (hchk : checkKronChunk BM m j0 w r Q V = true) :
    ∀ (i : Fin m) (j : Fin w),
      (Q i.val (j0 + j.val)).toInt = ∑ k : Fin r, (V i.val k.val).toInt * (V (j0 + j.val) k.val).toInt := by
  unfold checkKronChunk at hchk
  rw [horner2DFast_eq_sum KBASE BM m hBM, horner2DFast_eq_sum KBASE BM m hBM,
      sumKronCols_eq_sums KBASE BM m hBM] at hchk
  dsimp only at hchk
  have heq := Nat.eq_of_beq_eq_true hchk
  have hb : ∀ (i : Fin m) (j : Fin w),
      ((Q i.val (j0 + j.val)).pos : ℤ) + ((Q i.val (j0 + j.val)).neg : ℤ) +
        ∑ k : Fin r, (((V i.val k.val).pos : ℤ) + ((V i.val k.val).neg : ℤ)) *
          (((V (j0 + j.val) k.val).pos : ℤ) + ((V (j0 + j.val) k.val).neg : ℤ)) < (KBASE : ℤ) := by
    intro i j
    have hq : ((Q i.val (j0 + j.val)).pos : ℤ) + ((Q i.val (j0 + j.val)).neg : ℤ) ≤ 4398046511104 := by
      exact_mod_cast hQbound i j
    have hsum_le :
        ∑ k : Fin r, (((V i.val k.val).pos : ℤ) + ((V i.val k.val).neg : ℤ)) *
          (((V (j0 + j.val) k.val).pos : ℤ) + ((V (j0 + j.val) k.val).neg : ℤ)) ≤
        ∑ _k : Fin r, (4398046511104 : ℤ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : ((V i.val k.val).pos : ℤ) + ((V i.val k.val).neg : ℤ) ≤ 2097152 := by
        exact_mod_cast hVbound i k
      have h2 : ((V (j0 + j.val) k.val).pos : ℤ) + ((V (j0 + j.val) k.val).neg : ℤ) ≤ 2097152 := by
        exact_mod_cast hVboundC j k
      have h1nn : (0 : ℤ) ≤ ((V i.val k.val).pos : ℤ) + ((V i.val k.val).neg : ℤ) := by positivity
      have h2nn : (0 : ℤ) ≤ ((V (j0 + j.val) k.val).pos : ℤ) + ((V (j0 + j.val) k.val).neg : ℤ) := by positivity
      nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hrZ : (r : ℤ) ≤ 60 := by exact_mod_cast hr
    have hK : (KBASE : ℤ) = 281474976710656 := rfl
    nlinarith
  exact kronecker_block_eq
    (fun i k => (V i.val k.val).pos) (fun i k => (V i.val k.val).neg)
    (fun j k => (V (j0 + j.val) k.val).pos) (fun j k => (V (j0 + j.val) k.val).neg)
    (fun i j => (Q i.val (j0 + j.val)).pos) (fun i j => (Q i.val (j0 + j.val)).neg)
    hb heq

end CH96a.PSD
