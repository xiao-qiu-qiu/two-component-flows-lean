import FlowBounds
import FlowDual

/-! Public statements. All graph, polyhedron and dual data below are local
bindings, so the types use only Lean and Mathlib constants. -/

namespace TwoComponentFlows

open Finset

/-- The two components are represented by 0 and 2. Within either family the
distinct sets are complementary. Both the primal and dual use the same rows. -/
theorem counterexample :
    let s : Fin 2 → Fin 4 := ![0, 2]
    let t : Fin 2 → Fin 4 := ![1, 3]
    let R := Relation.EqvGen (fun x y => ∃ a, s a = x ∧ t a = y)
    let C : Fin 2 → Finset (Finset (Fin 4)) := ![{{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}]
    let f := fun (i : Fin 2) (U : Finset (Fin 4)) =>
      if i = 0 then (if 0 ∈ U then (1 : ℤ) else -1) else 0
    let M := fun (U : Finset (Fin 4)) (a : Fin 2) =>
      (if s a ∈ U then 1 else 0 : ℤ) - (if t a ∈ U then 1 else 0)
    let P := {z : Fin 2 → ℝ | ∀ i, ∀ U ∈ C i, ∑ a, (M U a : ℝ) * z a ≤ f i U}
    let obj := fun (w : Fin 2 → ℤ) (z : Fin 2 → ℝ) => ∑ a, (w a : ℝ) * z a
    let D := fun (w : Fin 2 → ℤ) => {y : Fin 2 → Finset (Fin 4) → ℝ |
      (∀ i, ∀ U ∈ C i, 0 ≤ y i U) ∧ ∀ a, ∑ i, ∑ U ∈ C i, y i U * (M U a : ℝ) = (w a : ℝ)}
    let cost := fun (y : Fin 2 → Finset (Fin 4) → ℝ) => ∑ i, ∑ U ∈ C i, y i U * (f i U : ℝ)
    let c : Fin 2 → ℤ := ![1, 0]
    let d := fun (_ : Fin 2) (U : Finset (Fin 4)) => if 0 ∈ U then (1 / 2 : ℝ) else 0
    (¬ R 0 2) ∧ (∀ v, R 0 v ∨ R 2 v) ∧
    (∀ i, ∀ U ∈ C i, U.Nonempty ∧ U ≠ univ) ∧
    (∀ i, ∀ U ∈ C i, ∀ W ∈ C i, U ≠ W → U ∩ W = ∅ ∧ U ∪ W = univ) ∧
    (∀ i, ∀ U ∈ C i, ∀ W ∈ C i, (U ∩ W).Nonempty → U ∪ W ≠ univ →
      U ∩ W ∈ C i ∧ U ∪ W ∈ C i ∧ f i (U ∩ W) + f i (U ∪ W) ≤ f i U + f i W) ∧
    (∀ z, z ∈ P ↔ (z 0 + z 1 ≤ 1 ∧ -z 0 - z 1 ≤ -1) ∧
      (z 0 - z 1 ≤ 0 ∧ -z 0 + z 1 ≤ 0)) ∧
    (∀ i, ∀ U ∈ C i, ∑ a, (M U a : ℚ) * (1 / 2 : ℚ) ≤ f i U) ∧
    P = {fun _ => (1 / 2 : ℝ)} ∧
    (¬ ∃ w : Fin 2 → ℤ, (fun a => (w a : ℝ)) ∈ P) ∧
    P ≠ convexHull ℝ (P ∩ Set.range (fun w : Fin 2 → ℤ => fun a => (w a : ℝ))) ∧
    (¬ ∀ F : Set (Fin 2 → ℝ), F.Nonempty → Convex ℝ F → IsExtreme ℝ P F →
      ∃ w : Fin 2 → ℤ, (fun a => (w a : ℝ)) ∈ F) ∧
    IsGreatest (obj c '' P) (1 / 2) ∧
    (d ∈ D c ∧ cost d = 1 / 2) ∧
    (∀ y ∈ D c, cost y = 1 / 2) ∧
    IsLeast (cost '' D c) (1 / 2) ∧
    (¬ ∃ Y : Fin 2 → Finset (Fin 4) → ℤ, (fun i U => (Y i U : ℝ)) ∈ D c) ∧
    (¬ ∀ w, (∃ r, IsGreatest (obj w '' P) r) →
      ∃ Y : Fin 2 → Finset (Fin 4) → ℤ,
        let y := fun i U => (Y i U : ℝ)
        y ∈ D w ∧ IsLeast (cost '' D w) (cost y)) := by
  exact ⟨Example.separate, Example.cover, Example.proper, Example.complementary,
    Example.crossing, Example.rows, Example.rational, Example.singleton_flow,
    Example.no_integer, Example.not_integral, Example.face_failure, Example.max_x,
    Example.dual_witness, fun _ => Example.cost_eq, Example.min_cost, Example.no_integer_dual,
    Example.not_tdi⟩

/-- The proposed extension of ACZ Theorem 9 to at most two weak components is
false. Among every three vertices, two must lie in the same weak component. -/
theorem acz_extension_false :
    ¬ ∀ (n m : ℕ) (s t : Fin m → Fin n) (C : Fin 2 → Finset (Finset (Fin n)))
        (f : Fin 2 → Finset (Fin n) → ℤ),
      let R := Relation.EqvGen (fun x y => ∃ a, s a = x ∧ t a = y)
      let M := fun (U : Finset (Fin n)) (a : Fin m) =>
        (if s a ∈ U then 1 else 0 : ℤ) - (if t a ∈ U then 1 else 0)
      let P := {z : Fin m → ℝ | ∀ i, ∀ U ∈ C i, ∑ a, (M U a : ℝ) * z a ≤ f i U}
      let D := fun (w : Fin m → ℤ) => {y : Fin 2 → Finset (Fin n) → ℝ |
        (∀ i, ∀ U ∈ C i, 0 ≤ y i U) ∧ ∀ a, ∑ i, ∑ U ∈ C i, y i U * (M U a : ℝ) = (w a : ℝ)}
      let cost := fun (y : Fin 2 → Finset (Fin n) → ℝ) => ∑ i, ∑ U ∈ C i, y i U * (f i U : ℝ)
      (∀ u v x, R u v ∨ R u x ∨ R v x) →
      (∀ i, ∀ U ∈ C i, U.Nonempty ∧ U ≠ univ) →
      (∀ i, ∀ U ∈ C i, ∀ W ∈ C i, (U ∩ W).Nonempty → U ∪ W ≠ univ →
        U ∩ W ∈ C i ∧ U ∪ W ∈ C i ∧ f i (U ∩ W) + f i (U ∪ W) ≤ f i U + f i W) →
      ∀ w : Fin m → ℤ, (∃ r, IsGreatest ((fun z => ∑ a, (w a : ℝ) * z a) '' P) r) →
        ∃ Y : Fin 2 → Finset (Fin n) → ℤ,
          let y := fun i U => (Y i U : ℝ)
          y ∈ D w ∧ IsLeast (cost '' D w) (cost y) := by
  intro h
  apply Example.not_tdi
  refine h 4 2 Example.s Example.t Example.C Example.f ?_ Example.proper Example.crossing
  intro u v x
  have join {p a b} (ha : Example.R p a) (hb : Example.R p b) : Example.R a b :=
    .trans _ _ _ (.symm _ _ ha) hb
  rcases Example.cover u with hu | hu <;> rcases Example.cover v with hv | hv
  · exact .inl (join hu hv)
  · exact .inr ((Example.cover x).imp (join hu) (join hv))
  · exact .inr ((Example.cover x).symm.imp (join hu) (join hv))
  · exact .inl (join hu hv)

/-- The product order gives both minima simultaneously, attained by the same
digraph. Its vertices and arcs are labelled by `Fin p.1` and `Fin p.2`. -/
theorem sharp_minimum :
    IsLeast {p : ℕ × ℕ |
      ∃ (s t : Fin p.2 → Fin p.1) (C : Fin 2 → Finset (Finset (Fin p.1)))
          (f : Fin 2 → Finset (Fin p.1) → ℤ),
        let R := Relation.EqvGen (fun x y => ∃ a, s a = x ∧ t a = y)
        let M := fun (U : Finset (Fin p.1)) (a : Fin p.2) =>
          (if s a ∈ U then 1 else 0 : ℤ) - (if t a ∈ U then 1 else 0)
        let P := {z : Fin p.2 → ℝ | ∀ i, ∀ U ∈ C i, ∑ a, (M U a : ℝ) * z a ≤ f i U}
        (∃ u v, ¬ R u v ∧ ∀ x, R u x ∨ R v x) ∧
        (∀ i, ∀ U ∈ C i, U.Nonempty ∧ U ≠ univ) ∧
        (∀ i, ∀ U ∈ C i, ∀ W ∈ C i, (U ∩ W).Nonempty → U ∪ W ≠ univ →
          U ∩ W ∈ C i ∧ U ∪ W ∈ C i ∧ f i (U ∩ W) + f i (U ∪ W) ≤ f i U + f i W) ∧
        P.Nonempty ∧ ¬ ∃ w : Fin p.2 → ℤ, (fun a => (w a : ℝ)) ∈ P} (4, 2) := by
  constructor
  · exact ⟨Example.s, Example.t, Example.C, Example.f, ⟨0, 2, Example.separate, Example.cover⟩,
      Example.proper, Example.crossing, ⟨_, Example.half_mem⟩, Example.no_integer⟩
  · rintro ⟨n, m⟩ ⟨s, t, C, f, _, _, _, hp, hn⟩
    obtain ⟨_, hm, hv⟩ := minimum_size s t C f hp hn
    exact ⟨by simpa using hv, by simpa using hm⟩

end TwoComponentFlows
