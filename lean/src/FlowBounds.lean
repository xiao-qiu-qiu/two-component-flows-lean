import FlowThree

namespace TwoComponentFlows

open Finset

/-- Neither lower bound needs assumptions on connectivity or on the families. -/
theorem minimum_size {V A I : Type*} [DecidableEq V] [Fintype V] [Fintype A]
    (s t : A → V) (C : I → Finset (Finset V)) (f : I → Finset V → ℤ) :
    let M := fun (U : Finset V) (a : A) =>
      (if s a ∈ U then 1 else 0 : ℤ) - (if t a ∈ U then 1 else 0)
    let P := {z : A → ℝ | ∀ i, ∀ U ∈ C i, ∑ a, (M U a : ℝ) * z a ≤ f i U}
    P.Nonempty → (¬ ∃ w : A → ℤ, (fun a => (w a : ℝ)) ∈ P) →
      2 ≤ #(univ.filter fun a : A => s a ≠ t a) ∧ 2 ≤ Fintype.card A ∧ 4 ≤ Fintype.card V := by
  intro M P hp hn
  have bad := mt (integral_of_one_pair s t C f hp) hn
  let nonloops := univ.filter fun a : A => s a ≠ t a
  have hA : 2 ≤ #nonloops := by
    by_contra! h
    apply bad
    intro e he a ha
    have one : #nonloops ≤ 1 := by omega
    have eq := card_le_one.mp one a (mem_filter.mpr ⟨mem_univ a, ha⟩)
      e (mem_filter.mpr ⟨mem_univ e, he⟩)
    exact .inl ⟨congrArg s eq, congrArg t eq⟩
  refine ⟨hA, hA.trans (card_le_univ nonloops), ?_⟩
  by_contra! h
  have hV : Fintype.card V ≤ 3 := by omega
  have conn (u v : V) : Relation.EqvGen (fun x y => ∃ a, s a = x ∧ t a = y) u v := by
    by_contra hd
    exact bad (samePair_of_small s t ⟨u, v, hd⟩ hV)
  -- A failure of the one-pair condition supplies three distinct vertices.
  apply bad
  intro e he a ha
  have endpoints (v : V) : v = s e ∨ v = t e := by
    by_contra! hv
    exact hn (integral_of_three s t C f hp hV he hv.1.symm hv.2.symm conn)
  have hs := endpoints (s a)
  have ht := endpoints (t a)
  grind only

end TwoComponentFlows
