import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

namespace TwoComponentFlows

theorem cover_of_three {V : Type*} [Fintype V] {p r q : V} (hV : Fintype.card V ≤ 3)
    (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) (x : V) :
    x = p ∨ x = r ∨ x = q := by
  classical
  have hcard := Finset.card_triple_eq_three_iff.mpr ⟨hpr, hpq, hrq⟩
  have full : ({p, r, q} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (hV.trans_eq hcard.symm))
  have hx := Finset.mem_univ x
  rw [← full] at hx
  simpa using hx

/-- In a disconnected graph on at most three vertices, all nonloops have the same
unordered pair of endpoints. -/
theorem samePair_of_small {V A : Type*} [Fintype V] (s t : A → V)
    (hd : ∃ u v : V, ¬ Relation.EqvGen (fun x y => ∃ a : A, s a = x ∧ t a = y) u v)
    (hV : Fintype.card V ≤ 3) (e : A) (he : s e ≠ t e) (a : A) (ha : s a ≠ t a) :
    (s a = s e ∧ t a = t e) ∨ (s a = t e ∧ t a = s e) := by
  let R := Relation.EqvGen (fun x y => ∃ b : A, s b = x ∧ t b = y)
  have edge (b : A) : R (s b) (t b) := .rel _ _ ⟨b, rfl, rfl⟩
  obtain ⟨u, v, huv⟩ := hd
  obtain ⟨z, hsz⟩ : ∃ z, ¬ R (s e) z := by
    by_cases h : R (s e) u
    · exact ⟨v, fun hv => huv (.trans _ _ _ (.symm _ _ h) hv)⟩
    · exact ⟨u, h⟩
  have htz : ¬ R (t e) z := fun h => hsz (.trans _ _ _ (edge e) h)
  have hne : s e ≠ z := fun h => hsz (h ▸ .refl _)
  have cover := cover_of_three hV he hne (fun h => htz (h ▸ .refl _))
  -- If either endpoint were z, the other would have to be z as well.
  have hs := cover (s a)
  have ht := cover (t a)
  have hst := edge a
  have hts : R (t a) (s a) := .symm _ _ hst
  grind only

end TwoComponentFlows
