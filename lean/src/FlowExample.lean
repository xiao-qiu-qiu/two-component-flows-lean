import FlowCuts
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The two disjoint arcs, their complementary families and the primal polyhedron. -/

namespace TwoComponentFlows.Example

open Finset

def s : Fin 2 → Fin 4 := ![0, 2]
def t : Fin 2 → Fin 4 := ![1, 3]

def C : Fin 2 → Finset (Finset (Fin 4)) :=
  ![{{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}]

def f (i : Fin 2) (U : Finset (Fin 4)) : ℤ :=
  if i = 0 then (if 0 ∈ U then 1 else -1) else 0

def R := Relation.EqvGen (fun x y => ∃ a, s a = x ∧ t a = y)

theorem separate : ¬ R 0 2 := by
  have same {x y} (h : R x y) : x.val / 2 = y.val / 2 := by
    induction h with
    | rel x y h =>
      obtain ⟨a, rfl, rfl⟩ := h
      fin_cases a <;> rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact fun h => (by decide : (0 : Fin 4).val / 2 ≠ (2 : Fin 4).val / 2) (same h)

theorem cover (v : Fin 4) : R 0 v ∨ R 2 v := by
  fin_cases v
  · exact .inl (.refl _)
  · exact .inl (.rel _ _ ⟨0, rfl, rfl⟩)
  · exact .inr (.refl _)
  · exact .inr (.rel _ _ ⟨1, rfl, rfl⟩)

theorem proper : ∀ i, ∀ U ∈ C i, U.Nonempty ∧ U ≠ univ := by
  decide +kernel

theorem complementary : ∀ i, ∀ U ∈ C i, ∀ W ∈ C i, U ≠ W →
    U ∩ W = ∅ ∧ U ∪ W = univ := by
  decide +kernel

theorem crossing : ∀ i, ∀ U ∈ C i, ∀ W ∈ C i,
    (U ∩ W).Nonempty → U ∪ W ≠ univ →
    U ∩ W ∈ C i ∧ U ∪ W ∈ C i ∧ f i (U ∩ W) + f i (U ∪ W) ≤ f i U + f i W := by
  intro i U hU W hW _ hproper
  have same : U = W := by_contra fun h => hproper (complementary i U hU W hW h).2
  subst W
  simp [hU]

def P := feasible s t C f

theorem rows (z : Fin 2 → ℝ) :
    z ∈ P ↔ (z 0 + z 1 ≤ 1 ∧ -z 0 - z 1 ≤ -1) ∧
      (z 0 - z 1 ≤ 0 ∧ -z 0 + z 1 ≤ 0) := by
  simp [P, feasible, C, f, Fin.forall_fin_two, net, incidence, s, t, Fin.sum_univ_two,
    sub_eq_add_neg]

theorem rational :
    ∀ i, ∀ U ∈ C i, ∑ a, (incidence s t U a : ℚ) * (1 / 2 : ℚ) ≤ f i U := by
  decide +kernel

theorem singleton_flow : P = {fun _ => (1 / 2 : ℝ)} := by
  ext z
  rw [rows, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    funext a
    fin_cases a <;> simp <;> linarith
  · rintro rfl
    norm_num

theorem half_mem : (fun _ => (1 / 2 : ℝ)) ∈ P := by
  rw [singleton_flow]
  exact Set.mem_singleton _

theorem half_not_int (n : ℤ) : (n : ℝ) ≠ 1 / 2 := by
  intro h
  have h' : 2 * n = (1 : ℤ) := by
    exact_mod_cast (show 2 * (n : ℝ) = 1 by linarith)
  omega

theorem no_integer : ¬ ∃ w : Fin 2 → ℤ, (fun a => (w a : ℝ)) ∈ P := by
  rintro ⟨w, hw⟩
  rw [singleton_flow, Set.mem_singleton_iff] at hw
  exact half_not_int (w 0) (congrFun hw 0)

theorem not_integral :
    P ≠ convexHull ℝ (P ∩ Set.range (fun w : Fin 2 → ℤ => fun a => (w a : ℝ))) := by
  have empty : P ∩ Set.range (fun w : Fin 2 → ℤ => fun a => (w a : ℝ)) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨hz, w, rfl⟩
    exact no_integer ⟨w, hz⟩
  rw [empty, convexHull_empty]
  exact Set.nonempty_iff_ne_empty.mp ⟨_, half_mem⟩

/-- In the nonempty-face formulation of integrality, the whole polyhedron
already witnesses failure. -/
theorem face_failure :
    ¬ ∀ F : Set (Fin 2 → ℝ), F.Nonempty → Convex ℝ F → IsExtreme ℝ P F →
      ∃ w : Fin 2 → ℤ, (fun a => (w a : ℝ)) ∈ F := by
  intro h
  apply no_integer
  exact h P ⟨_, half_mem⟩ (by simp [singleton_flow]) .rfl

end TwoComponentFlows.Example
