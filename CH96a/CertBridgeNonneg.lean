/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CH96a.CertSpec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace CH96a

open scoped BigOperators
open CH96a.CertData

section CodeBounds

theorem pairTrit_lt_three (a b : Bool) : pairTrit a b < 3 := by
  cases a <;> cases b <;> decide

theorem g6_trit_lt_three (g : G6) (u v : Nat) : g.trit u v < 3 :=
  pairTrit_lt_three _ _

theorem code3_lt (g : G6) (a b c : Nat) : g.code3 a b c < 27 := by
  unfold G6.code3; change _ + 3 * (_ + 3 * _) < 27
  have h1 := g6_trit_lt_three g a b
  have h2 := g6_trit_lt_three g a c
  have h3 := g6_trit_lt_three g b c
  omega

theorem code4_lt (g : G6) (a b c d : Nat) : g.code4 a b c d < 729 := by
  unfold G6.code4; change _ + 3 * (_ + 3 * (_ + 3 * (_ + 3 * (_ + 3 * _)))) < 729
  have h1 := g6_trit_lt_three g a b; have h2 := g6_trit_lt_three g a c
  have h3 := g6_trit_lt_three g a d; have h4 := g6_trit_lt_three g b c
  have h5 := g6_trit_lt_three g b d; have h6 := g6_trit_lt_three g c d
  omega

theorem code4_2_lt (g : G6) (r0 r1 a b : Nat) : g.code4_2 r0 r1 a b < 243 := by
  unfold G6.code4_2; change _ + 3 * (_ + 3 * (_ + 3 * (_ + 3 * _))) < 243
  have h1 := g6_trit_lt_three g r0 a; have h2 := g6_trit_lt_three g r0 b
  have h3 := g6_trit_lt_three g r1 a; have h4 := g6_trit_lt_three g r1 b
  have h5 := g6_trit_lt_three g a b
  omega

theorem code4_3_lt (g : G6) (r0 r1 r2 a : Nat) : g.code4_3 r0 r1 r2 a < 27 := by
  unfold G6.code4_3; change _ + 3 * (_ + 3 * _) < 27
  have h1 := g6_trit_lt_three g r0 a; have h2 := g6_trit_lt_three g r1 a
  have h3 := g6_trit_lt_three g r2 a
  omega

theorem code5_4_lt (g : G6) (r0 r1 r2 r3 a : Nat) : g.code5_4 r0 r1 r2 r3 a < 81 := by
  unfold G6.code5_4; change _ + 3 * (_ + 3 * (_ + 3 * _)) < 81
  have h1 := g6_trit_lt_three g r0 a; have h2 := g6_trit_lt_three g r1 a
  have h3 := g6_trit_lt_three g r2 a; have h4 := g6_trit_lt_three g r3 a
  omega

/-- Soundness of `checkTreeAMGM`: every index `c < n` satisfies `μ * μ ≤ 4 * p * w`. -/
theorem checkTreeAMGM_sound {n : Nat} {pmu : Nat → Nat × Nat} {wfn : Nat → Nat}
    (h : checkTreeAMGM n pmu wfn = true) :
    ∀ c, c < n → (pmu c).2 * (pmu c).2 ≤ 4 * (pmu c).1 * wfn c := by
  unfold checkTreeAMGM at h
  induction n with
  | zero => intro c hc; omega
  | succ k ih =>
    simp only [checkTreeAMGM.go, Bool.and_eq_true] at h
    intro c hc
    by_cases hck : c = k
    · subst hck
      exact Nat.le_of_ble_eq_true h.1
    · exact ih h.2 c (by omega)

/-- Extracting edge information from `g.code3 a b c = 12` (`0→2, 1→2`) or `= 13` (`0→1, 0→2, 1→2`),
when `g` is asymmetric on `{a, b, c}`! -/
theorem code3_12_edges (g : G6) (a b c : Nat) (h : g.code3 a b c = 12) :
    g.edge a c = true ∧ g.edge b c = true := by
  unfold G6.code3 G6.trit pairTrit at h
  cases hac : g.edge a c <;> cases hca : g.edge c a <;>
  cases hbc : g.edge b c <;> cases hcb : g.edge c b <;>
  cases hab : g.edge a b <;> cases hba : g.edge b a <;>
  simp_all

theorem code3_13_edges (g : G6) (a b c : Nat) (h : g.code3 a b c = 13) :
    g.edge a c = true ∧ g.edge b c = true := by
  unfold G6.code3 G6.trit pairTrit at h
  cases hac : g.edge a c <;> cases hca : g.edge c a <;>
  cases hbc : g.edge b c <;> cases hcb : g.edge c b <;>
  cases hab : g.edge a b <;> cases hba : g.edge b a <;>
  simp_all

theorem code3_21_edges (g : G6) (a b c : Nat) (h : g.code3 a b c = 21) :
    g.edge a c = true ∧ g.edge c b = true := by
  unfold G6.code3 G6.trit pairTrit at h
  cases hac : g.edge a c <;> cases hca : g.edge c a <;>
  cases hbc : g.edge b c <;> cases hcb : g.edge c b <;>
  cases hab : g.edge a b <;> cases hba : g.edge b a <;>
  simp_all

theorem code3_24_edges (g : G6) (a b c : Nat) (h : g.code3 a b c = 24) :
    g.edge c a = true ∧ g.edge c b = true := by
  unfold G6.code3 G6.trit pairTrit at h
  cases hac : g.edge a c <;> cases hca : g.edge c a <;>
  cases hbc : g.edge b c <;> cases hcb : g.edge c b <;>
  cases hab : g.edge a b <;> cases hba : g.edge b a <;>
  simp_all

end CodeBounds

section WSOSHelper

variable {X : Type*} [Fintype X]

/-- Weighted SOS variant where the nonnegative weight `W θ` is itself a sum `∑ w : X, W θ w ≥ 0`
over the 6th vertex `w : X`. -/
theorem sum_wsos_weighted_nonneg {k s M r : ℕ}
    (eIdx : Fin 6 ≃ (Fin k ⊕ Fin s) ⊕ (Fin s ⊕ Fin 1))
    (W : (Fin k → X) → X → ℤ) (hW : ∀ θ, 0 ≤ ∑ w : X, W θ w)
    (f : (Fin k → X) → (Fin s → X) → Fin M)
    (V : Fin M → Fin r → ℤ) :
    0 ≤ ∑ φ : Fin 6 → X,
      let θ : Fin k → X := fun i => φ (eIdx.symm (Sum.inl (Sum.inl i)))
      let u1 : Fin s → X := fun i => φ (eIdx.symm (Sum.inl (Sum.inr i)))
      let u2 : Fin s → X := fun i => φ (eIdx.symm (Sum.inr (Sum.inl i)))
      let w : X := φ (eIdx.symm (Sum.inr (Sum.inr 0)))
      W θ w * ∑ c : Fin r, V (f θ u1) c * V (f θ u2) c := by
  let e : (Fin 6 → X) ≃ ((Fin k → X) × (Fin s → X)) × ((Fin s → X) × (Fin 1 → X)) :=
    (Equiv.arrowCongr eIdx (Equiv.refl X)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ X).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ X) (Equiv.sumArrowEquivProdArrow _ _ X)))
  have hrew :
      (∑ φ : Fin 6 → X,
        let θ : Fin k → X := fun i => φ (eIdx.symm (Sum.inl (Sum.inl i)))
        let u1 : Fin s → X := fun i => φ (eIdx.symm (Sum.inl (Sum.inr i)))
        let u2 : Fin s → X := fun i => φ (eIdx.symm (Sum.inr (Sum.inl i)))
        let w : X := φ (eIdx.symm (Sum.inr (Sum.inr 0)))
        W θ w * ∑ c : Fin r, V (f θ u1) c * V (f θ u2) c) =
      ∑ p : ((Fin k → X) × (Fin s → X)) × ((Fin s → X) × (Fin 1 → X)),
        W p.1.1 (p.2.2 0) * ∑ c : Fin r, V (f p.1.1 p.1.2) c * V (f p.1.1 p.2.1) c :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hrew, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hreord :
      (∑ b : Fin k → X, ∑ a : Fin s → X, ∑ c : Fin s → X, ∑ d : Fin 1 → X,
        W b (d 0) * ∑ l : Fin r, V (f b a) l * V (f b c) l) =
      ∑ b : Fin k → X, (∑ w : X, W b w) * ∑ l : Fin r,
        (∑ a : Fin s → X, V (f b a) l) * (∑ c : Fin s → X, V (f b c) l) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner :
        (∑ a : Fin s → X, ∑ c : Fin s → X, ∑ d : Fin 1 → X,
          W b (d 0) * ∑ l : Fin r, V (f b a) l * V (f b c) l) =
        ∑ a : Fin s → X, ∑ c : Fin s → X,
          (∑ w : X, W b w) * ∑ l : Fin r, V (f b a) l * V (f b c) l := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ (fun _ => rfl)
    rw [hinner]
    simp_rw [← Finset.mul_sum]
    congr 1
    have hsq : ∀ l : Fin r,
        (∑ a : Fin s → X, V (f b a) l) * (∑ c : Fin s → X, V (f b c) l) =
        ∑ a : Fin s → X, ∑ c : Fin s → X, V (f b a) l * V (f b c) l := fun l => by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [hsq]
    calc ∑ a : Fin s → X, ∑ c : Fin s → X, ∑ l : Fin r, V (f b a) l * V (f b c) l
        = ∑ a : Fin s → X, ∑ l : Fin r, ∑ c : Fin s → X, V (f b a) l * V (f b c) l :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ l : Fin r, ∑ a : Fin s → X, ∑ c : Fin s → X, V (f b a) l * V (f b c) l :=
          Finset.sum_comm
  rw [hreord]
  refine Finset.sum_nonneg fun b _ => mul_nonneg (hW b) ?_
  exact Finset.sum_nonneg fun l _ => mul_self_nonneg _

end WSOSHelper

end CH96a
