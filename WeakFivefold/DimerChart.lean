module

public import WeakFivefold.DimerProjection
public import WeakFivefold.ColumnRings

@[expose] public section

/-! Realization of the positive-height G2–G5 obstruction using linked
charts. The endpoint with zero reverse excess is allowed. -/
noncomputable section
namespace Fivefold.Coordinates
open Real Fivefold.Cycle
variable {M : Model} {R : Cycle.Ring} {v : View R} {x y : E}

namespace Chart
variable (C : Chart M v x y)

private theorem base_sine (h : R.U = longitude R.a) (hr : R.P ^ 2 = 1 - R.U ^ 2) :
    R.P ^ 2 * sin R.θ ^ 2 = (1 + cos72) * (1 - R.U) := by
  have h₁ : 1 - R.U = (1 - cos72) * R.r ^ 2 := by
    rw [h,longitude]
    linarith only [R.unit,congrArg (fun t => cos72*t) R.unit]
  have h₂ : R.U - cos72 = (1 - cos72) * R.a ^ 2 := by rw [h,longitude]; ring
  have h₃ : R.P ^ 2 * cos R.θ ^ 2 = (R.U - cos72) * (1 - R.U) := by
    apply mul_left_cancel₀ (sq_pos_of_pos (R.ha.trans R.har)).ne'
    calc
      _ = (R.r * R.P * cos R.θ) ^ 2 := by ring
      _ = R.a ^ 2 * (1 - R.U) * ((1 - cos72) * R.r ^ 2) := by
        rw [R.latitude,← h₁]; ring
      _ = _ := by rw [h₂]; ring
  linarith only [hr,h₃,congrArg (fun t => R.P ^ 2 * t) (sin_sq_add_cos_sq R.θ)]

/-- The two ordered neighbor sites in the chart are separated by the
diagonal of the original pentagon. -/
theorem base_diagonal (hu : R.U = longitude R.a) :
    dist C.zm C.zp ^ 2 = 2 * (1 + cos72) * dist C.zp y ^ 2 := by
  rw [← C.edge.F.dist_eq C.zm C.zp,dist_sq_xyz,C.baseNeg_polar.first,
    C.baseNeg_polar.second,C.baseNeg_polar.third,C.basePos_polar.first,
    C.basePos_polar.second,C.basePos_polar.third,cos_neg,sin_neg,C.basePos.side,Ring.k]
  linarith only [congrArg (fun t => 4 * M.d ^ 2 * t) (base_sine hu C.baseRadius)]

theorem base_chord {r : E} (hr : M.UnitSite r) (ha : |r 2| = M.d * R.a)
    (hu : R.U = longitude R.a) : dist C.zp y = dist (turn r) r := by
  have h₁ := congrArg (fun t : ℝ => t ^ 2) ha
  dsimp only at h₁
  rw [sq_abs,mul_pow] at h₁
  have h₂ := M.unit_radius_identity hr
  rw [h₁] at h₂
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [C.basePos.side,Ring.k,hu,longitude,dist_turn_sq,← ringRadius_sq]
  linarith only [congrArg (fun t => 2*(1-cos72)*t) h₂]

theorem dimer_separation (h : M.Dimer) (hx : x ∈ M.X)
    {r : E} (hr : M.UnitSite r) (ar : ¬ Axial r) (ha : |r 2| = M.d * R.a)
    (least : ∀ w, M.UnitSite w → ¬ Axial w → |r 2| ≤ |w 2|)
    (right : C.rightPoint ∈ M.X) (left : C.leftPoint ∈ M.X)
    (hu : R.U = longitude R.a) {a : E} (hs : M.Short a)
    (active : 1 ≤ (dist a 0 / M.d + 2 * v.b) ^ 2 + 382 / 1000) : v.Separation := by
  have hp := C.reverse_site hx
  have hz := C.positive_mem right left
  have hw := C.negative_mem right left
  have side := C.base_chord hr ha hu
  have hvis := side.trans_le (M.dimer_ring_visible h hr.1 hr.2)
  have hsame : dist C.zm y = dist C.zp y :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (C.baseNeg.side.trans C.basePos.side.symm)
  have hz' : C.axis.F C.zp ∈ M.K := by
    rw [← C.axis.cluster_eq]; exact ⟨C.zp,⟨hz,hvis⟩,rfl⟩
  have hw' : C.axis.F C.zm ∈ M.K := by
    rw [← C.axis.cluster_eq]; exact ⟨C.zm,⟨hw,hsame.trans_le hvis⟩,rfl⟩
  have hd : M.d < dist C.zp y := by
    apply (sq_lt_sq₀ M.positive.le dist_nonneg).mp
    rw [C.basePos.side]
    linarith only [mul_pos (sq_pos_of_pos M.positive) R.k_pos]
  have ed (w : E) : dist (C.axis.F w) 0 = dist w y := by
    simpa only [C.axis.origin] using C.axis.F.dist_eq w y
  have proj := M.dimer_projection_bounds h hr ar least hp.1 hp.2.1 hz' hw'
    ((ed C.zp).trans side) (hd.trans_eq (ed C.zp).symm)
    (by rw [C.axis.F.dist_eq,C.basePos.unit]) (by rw [ed,ed,hsame])
    (by rw [C.axis.F.dist_eq,ed,C.base_diagonal hu]) hs C.axis.sign_sq
    (T := v.plus) (U := v.minus) (k := R.k)
    (by rw [C.axis.scaled,C.plus_projection]) (by rw [C.axis.scaled,C.minus_projection])
    (by rw [ed,C.basePos.side])
  obtain ⟨hg,hg',hb,cap,partner⟩ := proj
  exact Or.inr ⟨_,_,hg,hg',hb,by rw [Ring.k] at cap; linarith only [cap],partner,active⟩

end Chart

theorem dimer_chart_obstruction {sites : Fin 5 → E} {views : Fin 5 → View R}
    (h : M.Dimer) (hx : x ∈ M.X) {r : E} (hr : M.UnitSite r) (ar : ¬ Axial r)
    (ha : |r 2| = M.d * R.a) (least : ∀ w, M.UnitSite w → ¬ Axial w → |r 2| ≤ |w 2|)
    (C : ∀ i, Chart M (views i) x (sites i))
    (right : ∀ i, (C i).rightPoint = sites (Cycle.next i))
    (left : ∀ i, (C i).leftPoint = sites (Cycle.prev i))
    (hu : R.U = longitude R.a) (hv : ∀ i, (views i).V = longitude (views i).b)
    {a : E} (hs : M.Short a)
    (active : ∀ b : ℝ, R.a ≤ b → 1 ≤ (dist a 0 / M.d + 2 * b) ^ 2 + 382 / 1000) : False := by
  apply regular_cycle_impossible C right left hu hv
  · intro i
    apply (C i).dimer_separation h hx hr ar ha least _ _ hu hs (active _ (views i).hb)
    · rw [right]; exact (C _).axis.center_mem
    · rw [left]; exact (C _).axis.center_mem
  by_cases he : ∀ i, (views i).b = R.a
  · exact Or.inl he
  push Not at he
  obtain ⟨i,hi⟩ := he
  obtain ⟨hq,aq,hb⟩ := (C i).reverse_site hx
  have hd : (C i).axis.F x ∉ Model.pentagon r := by
    rintro ⟨j,hj⟩
    change (turn^[j.val]) r = (C i).axis.F x at hj
    rw [← hj,turn_iterate_third,ha] at hb
    exact hi (mul_left_cancel₀ M.positive.ne' hb.symm)
  have ht := (M.dimer_distinct_rings h hr hq ar aq hd).2.1
  rw [ha] at ht
  right
  refine ⟨?_,M.dimer_gap_physical h hr hq ar aq hd⟩
  apply lt_of_mul_lt_mul_left _ M.positive.le
  linarith only [ht]

end Fivefold.Coordinates
