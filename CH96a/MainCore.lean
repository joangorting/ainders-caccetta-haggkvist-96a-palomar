/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CH96a.Extremal
public import CH96a.LowerBound
public import CH96a.Coverage.CovAll
public import CH96a.CertBridgeEval3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace CH96a

open CH96a.CertData
open CH96a.Coverage
open scoped BigOperators

/-- `certSym` is invariant under vertex relabeling by any permutation `σ : Perm (Fin 6)`. -/
theorem certSym_iso (m d : ℕ) {R₁ R₂ : Fin 6 → Fin 6 → Bool} (σ : Equiv.Perm (Fin 6))
    (hiso : ∀ u v : Fin 6, R₁ (σ u) (σ v) = R₂ u v) :
    certSym m d R₁ = certSym m d R₂ := by
  unfold certSym
  refine (Fintype.sum_equiv (Equiv.mulLeft σ)
    (fun π => certRaw m d (fun u v => R₂ (π u) (π v)))
    (fun π => certRaw m d (fun u v => R₁ (π u) (π v))) fun π => ?_).symm
  have heq : (fun u v => R₂ (π u) (π v)) = (fun u v => R₁ ((σ * π) u) ((σ * π) v)) := by
    funext u v
    exact (hiso (π u) (π v)).symm
  rw [heq]; rfl

/-- Core finite Caccetta–Häggkvist upper bound theorem, parameterized by the
`6,583`-graph `F_6` certificate negativity check. -/
theorem exists_directed_triangle_of_F6_cert
    (hF6_neg : ∀ j : Fin 6583,
      ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
        (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true)
    (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hE : ∀ u v, E u v → ¬ E v u)
    (hdeg : ∀ v, (16933 / 50000 : ℝ) * (n : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ)) :
    ∃ u v w, E u v ∧ E v w ∧ E w u := by
  classical
  by_contra hno
  have h3 : ∀ u v w, E u v → E v w → ¬ E w u := fun u v w huv hvw hwu => hno ⟨u, v, w, huv, hvw, hwu⟩
  -- Convert real `ncard` out-degree bound into exact integer inequality `16933 * n ≤ 50000 * deg⁺(v)`.
  have hdegNat : ∀ v : Fin n, 16933 * n ≤ 50000 * (Finset.univ.filter (fun w => E v w)).card := by
    intro v
    have hset : ({w : Fin n | E v w} : Set (Fin n)) = ↑(Finset.univ.filter (fun w => E v w)) := by
      ext w; simp
    have hnc : {w : Fin n | E v w}.ncard = (Finset.univ.filter (fun w => E v w)).card := by
      rw [hset, Set.ncard_coe_finset]
    have hv := hdeg v
    rw [hnc] at hv
    have hr : (16933 : ℝ) * (n : ℝ) ≤ 50000 * ((Finset.univ.filter (fun w => E v w)).card : ℝ) := by
      linarith
    exact_mod_cast hr
  -- Pass to an extremal exact `d`-out-regular oriented graph `(X, E')` on `m > 0` vertices.
  obtain ⟨X, _, _, m, d, E', _, hm_pos, hm_card, hratio, hE', h3', hreg, hext⟩ :=
    exists_extremal_out_regular n hn 16933 50000 (by omega) E hE h3 hdegNat
  -- Step 1: Nonnegativity of the `S_6`-symmetrized certificate summed over all `φ : Fin 6 → X`.
  have hraw_nn : 0 ≤ ∑ φ : Fin 6 → X, certRaw m d (pullback E' φ) :=
    sum_certRaw_nonneg m d hm_card E' hE' h3' hreg hext
  have hsym_nn : 0 ≤ ∑ φ : Fin 6 → X, certSym m d (pullback E' φ) :=
    sum_symmetrized_nonneg E' (certRaw m d) hraw_nn
  -- Step 2: Strict negativity of `certSym m d (pullback E' φ)` for EVERY `φ : Fin 6 → X`.
  have hsym_neg : ∀ φ : Fin 6 → X, certSym m d (pullback E' φ) < 0 := by
    intro φ
    have hfree : IsC3Free (pullback E' φ) :=
      ⟨pullback_asymm E' hE' φ, pullback_c3free E' h3' φ⟩
    obtain ⟨j, σ, hiso⟩ := exists_iso_F6 (pullback E' φ) hfree
    have hiso' : ∀ u v : Fin 6, pullback E' φ (σ u) (σ v) = (BasisData.getF6 j.val).toRel u v := hiso
    rw [certSym_iso m d σ hiso']
    have hasymm_j : ∀ u v : Fin 6,
        (BasisData.getF6 j.val).edge u.val v.val = true →
        (BasisData.getF6 j.val).edge v.val u.val = false := by
      intro u v huv
      have h1 : pullback E' φ (σ u) (σ v) = true := (hiso' u v).trans huv
      have h2 := hfree.1 (σ u) (σ v) h1
      exact (hiso' v u).symm.trans h2
    have hc3_j : ∀ u v w : Fin 6,
        (BasisData.getF6 j.val).edge u.val v.val = true →
        (BasisData.getF6 j.val).edge v.val w.val = true →
        (BasisData.getF6 j.val).edge w.val u.val = false := by
      intro u v w huv hvw
      have h1 : pullback E' φ (σ u) (σ v) = true := (hiso' u v).trans huv
      have h2 : pullback E' φ (σ v) (σ w) = true := (hiso' v w).trans hvw
      have h3'' := hfree.2 (σ u) (σ v) (σ w) h1 h2
      exact (hiso' w u).symm.trans h3''
    obtain ⟨dw, hdw, hchk⟩ := hF6_neg j
    rw [certSym_eq_evalF6Graph m d (BasisData.getF6 j.val) hasymm_j hc3_j dw hdw]
    exact ABVal.affine_neg_of_check hchk hm_pos hratio
  -- Step 3: Since `|X| = m > 0`, `Fin 6 → X` is nonempty, so the sum is strictly negative — contradiction!
  have hX_ne : Nonempty X := Fintype.card_pos_iff.mp (hm_card.symm ▸ hm_pos)
  obtain ⟨x0⟩ := hX_ne
  have huniv_ne : (Finset.univ : Finset (Fin 6 → X)).Nonempty :=
    ⟨fun _ => x0, Finset.mem_univ _⟩
  have hsum_neg : ∑ φ : Fin 6 → X, certSym m d (pullback E' φ) < 0 := by
    have hlt := Finset.sum_lt_sum_of_nonempty huniv_ne (fun φ _ => hsym_neg φ)
    simpa using hlt
  linarith

end CH96a
