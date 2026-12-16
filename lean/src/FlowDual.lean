import FlowExample

/-! The objective selecting the first arc has a rational optimal dual. In fact
the two column equations force the cost of *every* feasible dual to be 1/2. -/

namespace TwoComponentFlows.Example

def c : Fin 2 → ℤ := ![1, 0]

noncomputable def obj (w : Fin 2 → ℤ) (z : Fin 2 → ℝ) : ℝ :=
  ∑ a, (w a : ℝ) * z a

def dual (w : Fin 2 → ℤ) : Set (Fin 2 → Finset (Fin 4) → ℝ) :=
  {y | (∀ i, ∀ U ∈ C i, 0 ≤ y i U) ∧
    ∀ a, ∑ i, ∑ U ∈ C i, y i U * (incidence s t U a : ℝ) = (w a : ℝ)}

noncomputable def cost (y : Fin 2 → Finset (Fin 4) → ℝ) : ℝ :=
  ∑ i, ∑ U ∈ C i, y i U * (f i U : ℝ)

noncomputable def d (_ : Fin 2) (U : Finset (Fin 4)) : ℝ := if 0 ∈ U then 1 / 2 else 0

theorem max_x : IsGreatest (obj c '' P) (1 / 2) := by
  rw [singleton_flow, Set.image_singleton]
  simp [obj, c, Fin.sum_univ_two]

private theorem first_family : ({0, 2} : Finset (Fin 4)) ≠ {1, 3} := by decide
private theorem second_family : ({0, 3} : Finset (Fin 4)) ≠ {1, 2} := by decide

theorem dual_witness : d ∈ dual c ∧ cost d = 1 / 2 := by
  norm_num [dual, cost, c, d, s, t, C, f, incidence, Fin.forall_fin_two, Fin.sum_univ_two,
    first_family, second_family]

theorem cost_eq {y} (hy : y ∈ dual c) : cost y = 1 / 2 := by
  have h₀ := hy.2 0
  have h₁ := hy.2 1
  simp [cost, c, s, t, C, f, incidence, Fin.sum_univ_two, first_family, second_family]
    at h₀ h₁ ⊢
  linarith

theorem min_cost : IsLeast (cost '' dual c) (1 / 2) := by
  refine ⟨⟨_, dual_witness.1, dual_witness.2⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (cost_eq hy).ge

theorem no_integer_dual :
    ¬ ∃ Y : Fin 2 → Finset (Fin 4) → ℤ, (fun i U => (Y i U : ℝ)) ∈ dual c := by
  rintro ⟨Y, hY⟩
  apply half_not_int (∑ i, ∑ U ∈ C i, Y i U * f i U)
  push_cast
  exact cost_eq hY

theorem not_tdi :
    ¬ ∀ w, (∃ r, IsGreatest (obj w '' P) r) →
      ∃ Y : Fin 2 → Finset (Fin 4) → ℤ,
        let y := fun i U => (Y i U : ℝ)
        y ∈ dual w ∧ IsLeast (cost '' dual w) (cost y) := by
  intro h
  obtain ⟨Y, hY, _⟩ := h c ⟨_, max_x⟩
  exact no_integer_dual ⟨Y, hY⟩

end TwoComponentFlows.Example
