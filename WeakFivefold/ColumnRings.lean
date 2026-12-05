module

public import WeakFivefold.ColumnMatch
public import WeakFivefold.ColumnPairs

@[expose] public section

/-! The unit-shell classification and the last positive-height reduction
on two-sided columns. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

theorem column_unpaired (h : M.BothRays) {p : E} (ap : ¬ Axial p) : ¬ M.PairedSite p := by
  rintro ⟨hp,q,hq,e⟩
  have aq : ¬ Axial q := by
    intro a
    have fixq : turn q = q := by
      ext i
      fin_cases i
      · simp [turn_apply_zero, a.1, a.2]
      · simp [turn_apply_one, a.1, a.2]
      · rfl
    have e' : M.Linked (turn q) (turn p) := M.linked_rotate (M.linked_symm e) 1
    rw [fixq] at e'
    exact ap (axial_of_turn_fixed (M.shell_link_unique hq (M.unit_rotate hp 1) hp e' (M.linked_symm e)))
  have a := M.shell_matched_height h hp hq ap aq e hp ap
  have b := M.shell_matched_height h hp hq ap aq e hq aq
  exact M.matched_half_heights_impossible h hp.1 hq.1 ap hp.2 e.2.2.1 e.2.2.2
    (by linarith) (by linarith)

theorem column_unit_separation (h : M.BothRays) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (hne : p ≠ q) :
    M.d ≤ dist p q := by
  by_contra! hd
  exact M.column_unpaired h ap ⟨hp,q,hq,hp.1,hq.1,hne,hd⟩

theorem column_distinct_rings (h : M.BothRays) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (aq : ¬ Axial q)
    (hd : q ∉ pentagon p) :
    q 2 * p 2 < 0 ∧ 32 / 100 * M.d < |p 2| ∧ 32 / 100 * M.d < |q 2| ∧
      ∀ a, M.Short a → 64 / 100 * M.d < dist a 0 := by
  have np := M.column_unpaired h ap
  have nq := M.column_unpaired h aq
  exact ⟨M.unpaired_opposite hp hq ap aq np hd, M.unpaired_tall h hp hq aq np hd,
    M.unpaired_tall h hq hp ap nq (fun e => hd (pentagon_symm e)),
    fun _ ha => M.two_ring_short_gap h hp hq ap aq np nq hd ha⟩

end Fivefold.Model

namespace Fivefold.Coordinates
open Fivefold.Cycle
variable {M : Model} {R : Cycle.Ring} {v : View R} {x y : E}

theorem Chart.reverse_site (C : Chart M v x y) (hx : x ∈ M.X) :
    M.UnitSite (C.axis.F x) ∧ ¬ Axial (C.axis.F x) ∧ |C.axis.F x 2| = M.d * v.b := by
  have hxy : dist x y ^ 2 = M.d ^ 2 := by
    rw [dist_comm, C.edge.distanceX, C.edge.edgeX, C.edge.edgeY, C.edge.edgeZ]
    ring
  refine ⟨(M.realizes_unit C.axis.origin C.axis.cluster_eq x).mpr
    ⟨hx,(sq_eq_sq₀ dist_nonneg M.positive.le).mp hxy⟩, ?_, ?_⟩
  · intro ha
    have he := C.axis.axial_square ha
    rw [C.base_height, hxy] at he
    have hb : v.b ^ 2 = 1 := by
      apply mul_left_cancel₀ (sq_pos_of_pos M.positive).ne'
      rw [mul_one]
      exact he.symm
    linarith only [C.other_unit, hb, sq_pos_of_pos v.hr]
  · rw [C.axis.scaled x, C.base_height, abs_mul, abs_mul, C.axis.abs_sign,
      abs_of_pos M.positive, one_mul, abs_of_pos (R.ha.trans_le v.hb)]

/-- C3 supplies both the one-ring and the two-ring inputs to the cycle
argument. The chart and longitude data still have to be realized. -/
theorem column_chart_obstruction {sites : Fin 5 → E} {views : Fin 5 → View R}
    (h : M.BothRays) (hx : x ∈ M.X) {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p)
    (ha : |p 2| = M.d * R.a)
    (C : ∀ i, Chart M (views i) x (sites i))
    (hr : ∀ i, (C i).rightPoint = sites (Cycle.next i))
    (hl : ∀ i, (C i).leftPoint = sites (Cycle.prev i))
    (hu : R.U = longitude R.a)
    (hv : ∀ i, (views i).V = longitude (views i).b) : False := by
  apply both_rays_cycle_impossible h hx C hr hl hu hv
  by_cases he : ∀ i, (views i).b = R.a
  · exact Or.inl he
  push Not at he
  obtain ⟨i,hi⟩ := he
  obtain ⟨hq,aq,hb⟩ := (C i).reverse_site hx
  have hd : (C i).axis.F x ∉ Model.pentagon p := by
    rintro ⟨j,hj⟩
    change (turn^[j.val]) p = (C i).axis.F x at hj
    rw [← hj, turn_iterate_third, ha] at hb
    exact hi (mul_left_cancel₀ M.positive.ne' hb.symm)
  have ht := (M.column_distinct_rings h hp hq ap aq hd).2.1
  rw [ha] at ht
  right
  refine ⟨?_, M.two_ring_gap_physical h hp hq ap aq (M.column_unpaired h ap)
    (M.column_unpaired h aq) hd⟩
  apply lt_of_mul_lt_mul_left _ M.positive.le
  linarith [M.positive]

end Fivefold.Coordinates
