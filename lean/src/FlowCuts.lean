import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Signed cuts for an arc-indexed digraph, with no restrictions on loops or multiplicities. -/

namespace TwoComponentFlows

open Finset

variable {V A I : Type*} [DecidableEq V] [Fintype A]

def incidence (s t : A → V) (U : Finset V) (a : A) : ℤ :=
  (if s a ∈ U then 1 else 0) - (if t a ∈ U then 1 else 0)

noncomputable def net (s t : A → V) (U : Finset V) (z : A → ℝ) : ℝ :=
  ∑ a, (incidence s t U a : ℝ) * z a

def feasible (s t : A → V) (C : I → Finset (Finset V)) (f : I → Finset V → ℤ) :
    Set (A → ℝ) :=
  {z | ∀ i, ∀ U ∈ C i, net s t U z ≤ f i U}

/-- The signed incidence convention agrees with the outgoing minus incoming flow. -/
theorem signed_cut (s t : A → V) (U : Finset V) (z : A → ℝ) :
    (∑ a : A, (((if s a ∈ U then 1 else 0) - (if t a ∈ U then 1 else 0) : ℤ) : ℝ) * z a) =
    (∑ a : A with s a ∈ U ∧ t a ∉ U, z a) - ∑ a : A with s a ∉ U ∧ t a ∈ U, z a := by
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hs : s a ∈ U <;> by_cases ht : t a ∈ U <;> simp [hs, ht]

/-- If the only non-loop endpoints are `s e` and `t e`, the singleton cut at
`s e` determines every cut, with sign given by the column of `e`. -/
private theorem factor_net (s t : A → V) (e : A) (he : s e ≠ t e)
    (pair : ∀ a, s a ≠ t a →
      (s a = s e ∧ t a = t e) ∨ (s a = t e ∧ t a = s e))
    (U : Finset V) (z : A → ℝ) :
    net s t U z = (incidence s t U e : ℝ) * net s t {s e} z := by
  unfold net
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : s a = t a
  · simp [incidence, ha]
  rcases pair a ha with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · simp [incidence, hs, ht, he.symm]
  · by_cases h₁ : s e ∈ U <;> by_cases h₂ : t e ∈ U <;>
      simp [incidence, hs, ht, he.symm, h₁, h₂]

/-- Rounding down also preserves a lower bound, since its right-hand side is integral. -/
private theorem round_bound (d b : ℤ) (r : ℝ) (hd : d = 0 ∨ d = 1 ∨ d = -1)
    (h : (d : ℝ) * r ≤ b) : (d : ℝ) * (⌊r⌋ : ℝ) ≤ b := by
  rcases hd with rfl | rfl | rfl
  · simpa using h
  · simp only [Int.cast_one, one_mul] at h ⊢
    exact (Int.floor_le r).trans h
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h ⊢
    have lower : -b ≤ ⌊r⌋ := Int.le_floor.mpr (by rw [Int.cast_neg]; exact neg_le.mp h)
    exact neg_le.mpr (by exact_mod_cast lower)

/-- Put the rounded total on one actual arc. A system consisting only of loops
has identically zero cut rows, even if the arc type is empty. -/
theorem integral_of_one_pair (s t : A → V) (C : I → Finset (Finset V))
    (f : I → Finset V → ℤ) (h : (feasible s t C f).Nonempty)
    (pair : ∀ e, s e ≠ t e → ∀ a, s a ≠ t a →
      (s a = s e ∧ t a = t e) ∨ (s a = t e ∧ t a = s e)) :
    ∃ w : A → ℤ, (fun a => (w a : ℝ)) ∈ feasible s t C f := by
  classical
  obtain ⟨z, hz⟩ := h
  by_cases active : ∃ e, s e ≠ t e
  · obtain ⟨e, he⟩ := active
    let r := net s t {s e} z
    refine ⟨fun a => if a = e then ⌊r⌋ else 0, ?_⟩
    intro i U hU
    have bound := hz i U hU
    rw [factor_net s t e he (pair e he)] at bound
    have sign : incidence s t U e = 0 ∨ incidence s t U e = 1 ∨ incidence s t U e = -1 := by
      unfold incidence
      split_ifs <;> decide
    simpa [net, Int.cast_ite, mul_ite] using round_bound _ _ r sign bound
  · have loop : ∀ a, s a = t a := fun a => by_contra fun ha => active ⟨a, ha⟩
    refine ⟨fun _ => 0, ?_⟩
    intro i U hU
    simpa [net, incidence, loop] using hz i U hU

end TwoComponentFlows
