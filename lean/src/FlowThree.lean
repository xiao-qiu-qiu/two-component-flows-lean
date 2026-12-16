import FlowCuts
import FlowGraph
import Mathlib.Tactic.Ring

/-! The connected three-vertex case. For an ordering p, r, q of the vertices
realize the balances by two transfers, p → r and r → q. Every cut is then a
difference of two members of {0, x, y}. Rounding *both* transfers down preserves
every such difference bound with integer right-hand side. -/

namespace TwoComponentFlows

open Finset

variable {V A I : Type*} [DecidableEq V] [Fintype A]

private noncomputable def coeff (U : Finset V) (u v : V) : ℝ :=
  (if u ∈ U then 1 else 0) - (if v ∈ U then 1 else 0)

private theorem net_add_int (s t : A → V) (U : Finset V) (w v : A → ℤ) :
    net s t U (fun a => ((w a + v a : ℤ) : ℝ)) =
    net s t U (fun a => (w a : ℝ)) + net s t U (fun a => (v a : ℝ)) := by
  simp [net, mul_add, sum_add_distrib]

/-- A signed integer transfer can be routed along any weak path. -/
private theorem transfer (s t : A → V) {u v : V}
    (h : Relation.EqvGen (fun x y => ∃ a, s a = x ∧ t a = y) u v) (k : ℤ) :
    ∃ w : A → ℤ, ∀ U, net s t U (fun a => (w a : ℝ)) = coeff U u v * k := by
  classical
  induction h with
  | rel x y h =>
    obtain ⟨a, rfl, rfl⟩ := h
    refine ⟨fun b => if b = a then k else 0, fun U => ?_⟩
    simp [net, incidence, coeff, Int.cast_ite, mul_ite]
  | refl x =>
    exact ⟨fun _ => 0, fun U => by simp [net, coeff]⟩
  | symm x y _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨fun a => -w a, fun U => ?_⟩
    simp only [Int.cast_neg, net, mul_neg, sum_neg_distrib]
    rw [show ∑ a, (incidence s t U a : ℝ) * (w a : ℝ) = _ from hw U]
    simp [coeff, ← neg_mul]
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨w, hw⟩ := ih₁
    obtain ⟨v, hv⟩ := ih₂
    refine ⟨fun a => w a + v a, fun U => ?_⟩
    rw [net_add_int, hw, hv, ← add_mul]
    simp [coeff]

private theorem decompose [Fintype V] (s t : A → V) (hV : Fintype.card V ≤ 3)
    {p r q : V} (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) (U : Finset V) (z : A → ℝ) :
    net s t U z = coeff U p r * net s t {p} z + coeff U r q * (-net s t {q} z) := by
  unfold net
  rw [mul_neg, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have cover := cover_of_three hV hpr hpq hrq
  rcases cover (s a) with hs | hs | hs <;> rcases cover (t a) with ht | ht | ht <;>
    simp [incidence, coeff, hs, ht, hpr.symm, hpq, hpq.symm, hrq, Int.cast_ite] <;> ring

private theorem floor_difference (x y : ℝ) (b : ℤ) (h : x - y ≤ b) :
    (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) ≤ b := by
  have h' := Int.floor_mono (sub_le_iff_le_add.mp h)
  rw [Int.floor_intCast_add] at h'
  exact_mod_cast sub_le_iff_le_add.mpr h'

private theorem round_path (p r q : V) (U : Finset V) (x y : ℝ) (b : ℤ) :
    coeff U p r * x + coeff U r q * y ≤ b →
    coeff U p r * (⌊x⌋ : ℝ) + coeff U r q * (⌊y⌋ : ℝ) ≤ b := by
  -- The middle vertex switches which endpoint can supply a positive term.
  let a := if r ∈ U then (if q ∈ U then 0 else y) else (if p ∈ U then x else 0)
  let c := if r ∈ U then (if p ∈ U then 0 else x) else (if q ∈ U then y else 0)
  have step := floor_difference a c b
  by_cases hp : p ∈ U <;> by_cases hr : r ∈ U <;> by_cases hq : q ∈ U <;>
    simp [a, c, coeff, hp, hr, hq, sub_eq_add_neg, add_comm] at step ⊢ <;> exact step

theorem integral_of_three [Fintype V] (s t : A → V) (C : I → Finset (Finset V))
    (f : I → Finset V → ℤ) (hp : (feasible s t C f).Nonempty) (hV : Fintype.card V ≤ 3)
    {p r q : V} (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q)
    (conn : ∀ u v, Relation.EqvGen (fun x y => ∃ a, s a = x ∧ t a = y) u v) :
    ∃ w : A → ℤ, (fun a => (w a : ℝ)) ∈ feasible s t C f := by
  obtain ⟨z, hz⟩ := hp
  let x := net s t {p} z
  let y := -net s t {q} z
  obtain ⟨w, hw⟩ := transfer s t (conn p r) ⌊x⌋
  obtain ⟨v, hv⟩ := transfer s t (conn r q) ⌊y⌋
  refine ⟨fun a => w a + v a, ?_⟩
  intro i U hU
  rw [net_add_int, hw, hv]
  apply round_path p r q U x y
  rw [← decompose s t hV hpr hpq hrq U z]
  exact hz i U hU

end TwoComponentFlows
