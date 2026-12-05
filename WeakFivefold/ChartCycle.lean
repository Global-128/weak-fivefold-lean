module

public import WeakFivefold.Coordinates
public import WeakFivefold.Columns

@[expose] public section

/-!
Realization of directed edges by pairs of points in the five charts.
Each minimum is attained by a marked point of the opposite ring. The
short-edge test and both witness equations use the chart at the target.
-/

noncomputable section
namespace Fivefold.Coordinates

open Real Fivefold.Cycle

variable {M : Model} {R : Cycle.Ring} {v v' : View R} {x y z : E}

namespace Chart

variable (C : Chart M v x y)

/-- A physical point of the opposite ring realizes this normalized square. -/
def Measured (_C : Chart M v x y) (p : E) (s : ℝ) : Prop :=
  ∃ w, w ∈ M.X ∧ dist y w = M.d ∧ dist x w ^ 2 = M.d ^ 2 * (1 + v.k) ∧
    dist w p ^ 2 = M.d ^ 2 * s

theorem measured_positive : C.Measured C.zp v.posSq := by
  rw [View.posSq, min_def]
  split
  · refine ⟨C.wp, C.otherPos.mem, C.otherPos.unit, C.otherPos.side, ?_⟩
    rw [C.edge.cross_distance (v := v) C.basePos_polar C.otherPos_polar,
      show v.ψ + v.β - R.θ = v.ψ - (R.θ - v.β) by ring]
  · refine ⟨C.wm, C.otherNeg.mem, C.otherNeg.unit, C.otherNeg.side, ?_⟩
    rw [C.edge.cross_distance (v := v) C.basePos_polar C.otherNeg_polar,
      show v.ψ + -v.β - R.θ = v.ψ - (R.θ + v.β) by ring]

theorem measured_negative : C.Measured C.zm v.negSq := by
  rw [View.negSq, min_def]
  split
  · refine ⟨C.wm, C.otherNeg.mem, C.otherNeg.unit, C.otherNeg.side, ?_⟩
    rw [C.edge.cross_distance (v := v) C.baseNeg_polar C.otherNeg_polar,
      show v.ψ + -v.β - -R.θ = v.ψ + (R.θ - v.β) by ring]
  · refine ⟨C.wp, C.otherPos.mem, C.otherPos.unit, C.otherPos.side, ?_⟩
    rw [C.edge.cross_distance (v := v) C.baseNeg_polar C.otherPos_polar,
      show v.ψ + v.β - -R.θ = v.ψ + (R.θ + v.β) by ring]

theorem measured_right : C.Measured C.rightPoint v.cwSq := by
  unfold rightPoint View.cwSq
  split
  · exact C.measured_positive
  · exact C.measured_negative

theorem measured_left : C.Measured C.leftPoint v.ccwSq := by
  unfold leftPoint View.ccwSq
  split
  · exact C.measured_negative
  · exact C.measured_positive

theorem witness_right (D : Chart M v' x z) (h : C.rightPoint = z) (g : D.leftPoint = y)
    (hs : v.cwSq < 1) : v.Witness v' v.cwSq v'.left := by
  obtain ⟨w, hw, hyw, hxw, hd⟩ := C.measured_right
  obtain ⟨hxz, hyz⟩ := C.right_distances
  rw [h] at hd hxz hyz
  exact D.axis.witness (v := v) (v' := v') hw hxz hyw hyz hxw hd hs D.base_height
    (by rw [← g]; exact D.left_projection)

theorem witness_left (D : Chart M v' x z) (h : C.leftPoint = z) (g : D.rightPoint = y)
    (hs : v.ccwSq < 1) : v.Witness v' v.ccwSq v'.right := by
  obtain ⟨w, hw, hyw, hxw, hd⟩ := C.measured_left
  obtain ⟨hxz, hyz⟩ := C.left_distances
  rw [h] at hd hxz hyz
  exact D.axis.witness (v := v) (v' := v') hw hxz hyw hyz hxw hd hs D.base_height
    (by rw [← g]; exact D.right_projection)

end Chart

theorem chart_cycle_impossible {sites : Fin 5 → E} {views : Fin 5 → View R}
    (C : ∀ i, Chart M (views i) x (sites i))
    (hr : ∀ i, (C i).rightPoint = sites (Cycle.next i))
    (hl : ∀ i, (C i).leftPoint = sites (Cycle.prev i))
    (cut : ∀ i, (views i).Cutoff)
    (hu : 309 / 1000 ≤ R.U)
    (loss : ∀ i, 1 - (views i).rb ≤ 285 / 1000 * (views i).b)
    (sep : ∀ i, (views i).Separation)
    (rings : (∀ i, (views i).SameRing) ∨ (∀ i, (views i).TwoRings)) : False := by
  have a : ∀ i, Cycle.next (Cycle.prev i) = i := by decide
  have b : ∀ i, Cycle.prev (Cycle.next i) = i := by decide
  refine scalar_cycle_impossible views cut hu (C 0).baseRadius loss sep rings ?_ ?_
  · intro i hs
    exact (C (Cycle.prev i)).witness_right (C i) (by rw [hr, a]) (hl i) hs
  · intro i hs
    exact (C (Cycle.next i)).witness_left (C i) (by rw [hl, b]) (hr i) hs

/-- The longitude of consecutive unit vectors on a pentagon of height t. -/
def longitude (t : ℝ) := cos72 + (1 - cos72) * t ^ 2

private theorem longitude_cos_lower : 309 / 1000 ≤ cos72 := by
  have h : (559 : ℝ) / 250 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold cos72
  linarith

theorem longitude_lower (t : ℝ) : 309 / 1000 ≤ longitude t := by
  have h : √5 < (3 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  exact longitude_cos_lower.trans (le_add_of_nonneg_right (mul_nonneg
    (by unfold cos72; linarith) (sq_nonneg _)))

private theorem ratio_bound {u p : ℝ} (hu : 309 / 1000 ≤ u) (hu' : u ≤ 1 / 2)
    (hp : 0 < p) (hs : p ^ 2 = 1 - u ^ 2) :
    (1 - u) / p ≤ 7266 / 10000 := by
  apply (div_le_iff₀ hp).2
  apply (sq_le_sq₀ (by linarith : 0 ≤ 1 - u) (by positivity)).1
  rw [mul_pow, hs]
  have h : 1 - u ≤ (7266 / 10000 : ℝ) ^ 2 * (1 + u) := by linarith only [hu]
  linarith only [mul_le_mul_of_nonneg_left h (by linarith only [hu'] : 0 ≤ 1 - u)]

namespace Chart

variable (C : Chart M v x y)

include C in
theorem cutoff_exists (hu : 309 / 1000 ≤ R.U) (hv : 309 / 1000 ≤ v.V) :
    Nonempty v.Cutoff := by
  let t := (1 - R.U) / R.P * ((1 - v.V) / v.Q)
  have ha := ratio_bound hu R.hU.le R.hP C.baseRadius
  have hb := ratio_bound hv v.hv v.hq C.otherRadius
  have h₁ : 0 ≤ (1 - R.U) / R.P := div_nonneg (by linarith [R.hU]) R.hP.le
  have h₂ : 0 ≤ (1 - v.V) / v.Q := div_nonneg (by linarith [v.hv]) v.hq.le
  have ht₀ : 0 ≤ t := mul_nonneg h₁ h₂
  have ht : t ≤ 528 / 1000 := (mul_le_mul ha hb h₂ (by norm_num)).trans (by norm_num)
  obtain ⟨δ, ⟨hδ, hδ'⟩, he⟩ := Real.surjOn_cos
    (show t ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  have hlo : π / 4 < δ := by
    by_contra! hn
    have h := cos_le_cos_of_nonneg_of_le_pi hδ (by linarith [pi_pos] : π / 4 ≤ π) hn
    rw [cos_pi_div_four, he] at h
    have hs : (7 : ℝ) / 5 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have hhi : δ ≤ π / 2 := by
    by_contra! hn
    have h := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π / 2) hδ' hn
    rw [cos_pi_div_two, he] at h
    exact h.not_ge ht₀
  refine ⟨⟨δ, ⟨hlo, hhi⟩, ?_, ?_⟩⟩
  · apply (sq_le_sq₀ (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hδ hδ')).1
    have h := sin_sq_add_cos_sq δ
    rw [he] at h
    linarith only [h, (sq_le_sq₀ ht₀ (by norm_num)).2 ht]
  · have ht' : t * (R.P * v.Q) = (1 - R.U) * (1 - v.V) := by
      dsimp [t]
      rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_pos R.hP v.hq).ne']
    rw [View.sqDist, C.baseRadius, C.otherRadius, he]
    linarith only [ht']

end Chart

theorem AxisFrame.center_mem (A : AxisFrame M y) : y ∈ M.X := by
  have h := M.origin
  rw [← A.cluster_eq] at h
  obtain ⟨z, hz, he⟩ := h
  have he' : z = y := A.F.injective (he.trans A.origin.symm)
  exact he' ▸ hz.1

namespace Chart

variable (C : Chart M v x y)

include C in
/-- Alignment identifies two representations of the same linear functional.
Comparing squared distances to their representing points fixes its norm. -/
theorem other_unit : v.b ^ 2 + v.rb ^ 2 = 1 := by
  let p := C.edge.F.symm (WithLp.toLp 2
    ![v.rb * cos v.ψ, v.rb * sin v.ψ, M.d - v.b])
  let n := C.axis.F.symm (WithLp.toLp 2 ![0, 0, C.axis.sign])
  have hp : C.edge.F p = WithLp.toLp 2
      ![v.rb * cos v.ψ, v.rb * sin v.ψ, M.d - v.b] := C.edge.F.apply_symm_apply _
  have hn : C.axis.F n = WithLp.toLp 2 ![0, 0, C.axis.sign] :=
    C.axis.F.apply_symm_apply _
  have de (q : E) : dist q p ^ 2 = dist q y ^ 2 + (v.b ^ 2 + v.rb ^ 2) -
      2 * C.edge.axisProjection v q := by
    rw [← C.edge.F.dist_eq q p, hp, dist_sq_xyz, C.edge.distanceY, EdgeFrame.axisProjection]
    change ((C.edge.F q) 0 - v.rb * cos v.ψ) ^ 2 +
      ((C.edge.F q) 1 - v.rb * sin v.ψ) ^ 2 + ((C.edge.F q) 2 - (M.d - v.b)) ^ 2 = _
    linarith only [congrArg (fun t : ℝ => v.rb ^ 2 * t) (sin_sq_add_cos_sq v.ψ)]
  have da (q : E) : dist q n ^ 2 = dist q y ^ 2 + 1 -
      2 * C.edge.axisProjection v q := by
    have ha : C.edge.axisProjection v q = C.axis.sign * (C.axis.F q) 2 := by
      rw [← C.aligned, AxisFrame.height, mul_div_cancel₀ _ M.positive.ne']
    rw [← C.axis.F.dist_eq q n, ← C.axis.F.dist_eq q y, hn, C.axis.origin, ha,
      dist_sq_xyz, dist_sq_xyz]
    simp only [PiLp.zero_apply, sub_zero]
    change ((C.axis.F q) 0 - 0) ^ 2 + ((C.axis.F q) 1 - 0) ^ 2 +
      ((C.axis.F q) 2 - C.axis.sign) ^ 2 = _
    linarith only [C.axis.sign_sq]
  have dh (q : E) : dist q p ^ 2 = dist q n ^ 2 + (v.b ^ 2 + v.rb ^ 2) - 1 := by
    linarith only [de q, da q]
  have h₁ := dh p
  have h₂ := dh n
  rw [dist_self] at h₁
  rw [dist_self, dist_comm n p] at h₂
  linarith only [h₁, h₂]

include C in
theorem same_ring (hu : R.U = longitude R.a) (hv : v.V = longitude v.b)
    (h : v.b = R.a) : v.SameRing := by
  have hunit := C.other_unit
  have hr : v.rb = R.r := by
    apply (sq_eq_sq₀ v.hr.le (R.ha.trans R.har).le).mp
    rw [h] at hunit
    linarith only [hunit, R.unit]
  have hV : v.V = R.U := by rw [hv, h, hu]
  have hQ : v.Q = R.P := by
    apply (sq_eq_sq₀ v.hq.le R.hP.le).mp
    rw [C.otherRadius, C.baseRadius, hV]
  refine ⟨h, hr, hV, hQ, ?_⟩
  apply Real.injOn_cos
  · exact ⟨by linarith [pi_pos, v.hβ.1], by linarith [pi_pos, v.hβ.2, R.ht.2]⟩
  · exact ⟨by linarith [pi_pos, R.ht.1], by linarith [pi_pos, R.ht.2]⟩
  · apply mul_left_cancel₀ (mul_pos (R.ha.trans R.har) R.hP).ne'
    have ha := C.otherLatitude
    rw [hr, hQ, hV, h] at ha
    exact ha.trans R.latitude.symm

include C in
theorem radius_loss (hv : v.V = longitude v.b) : 1 - v.rb ≤ 285 / 1000 * v.b := by
  have hunit := C.other_unit
  have hh := v.hv
  rw [hv, longitude] at hh
  have hcos := mul_le_mul_of_nonneg_right longitude_cos_lower
    (by linarith only [hunit, sq_nonneg v.rb] : 0 ≤ 1 - v.b ^ 2)
  have hb : v.b ≤ 526 / 1000 := by
    apply (sq_le_sq₀ (R.ha.le.trans v.hb) (by norm_num)).mp
    linarith only [hh, hcos]
  have hr : 85 / 100 ≤ v.rb := by
    apply (sq_le_sq₀ (by norm_num) v.hr.le).mp
    linarith only [hh, hcos, hunit]
  apply le_of_mul_le_mul_right _ (by linarith only [v.hr] : 0 < 1 + v.rb)
  have h : v.b ≤ 285 / 1000 * (1 + v.rb) := by linarith only [hb, hr]
  linarith only [hunit, mul_le_mul_of_nonneg_left h (R.ha.le.trans v.hb)]

end Chart

/-- C3 and G2 imply this physical lower bound on short distances in the
two-ring case. Only short distances need to be checked. -/
def ShortGap (M : Model) : Prop :=
  ∀ p ∈ M.X, ∀ q ∈ M.X, p ≠ q → dist p q < M.d → 58 / 100 * M.d < dist p q

namespace Chart

variable (C : Chart M v x y)

theorem measured_gap (gap : ShortGap M) {s : ℝ} (h : C.Measured z s) (hz : z ∈ M.X)
    (hyz : dist y z ^ 2 = M.d ^ 2 * (1 + R.k)) : (58 / 100 : ℝ) ^ 2 < s := by
  obtain ⟨w, hw, hyw, _, hd⟩ := h
  have hd2 := sq_pos_of_pos M.positive
  have hne : w ≠ z := by
    intro he
    rw [he] at hyw
    rw [hyw] at hyz
    linarith only [hyz, mul_pos hd2 R.k_pos]
  have hh : 58 / 100 * M.d < dist w z := by
    rcases lt_or_ge (dist w z) M.d with hl|hl
    · exact gap w hw z hz hne hl
    · linarith only [hl, M.positive]
  have hs := (sq_lt_sq₀ (mul_nonneg (by norm_num) M.positive.le) dist_nonneg).mpr hh
  rw [mul_pow, hd, mul_comm] at hs
  exact lt_of_mul_lt_mul_left hs hd2.le

theorem two_rings (hv : v.V = longitude v.b) (hb : 29 / 100 < R.a)
    (gap : ShortGap M) (hr : C.rightPoint ∈ M.X) (hl : C.leftPoint ∈ M.X) : v.TwoRings := by
  refine ⟨hb.trans_le v.hb, ?_, C.measured_gap gap C.measured_right hr C.right_distances.2,
    C.measured_gap gap C.measured_left hl C.left_distances.2⟩
  rw [View.k, hv]
  linarith only [longitude_lower v.b]

end Chart

/-- The positive-height cycle with the standard pentagon longitudes.
There are no witness, angle-cutoff, loss or normalized distance assumptions. -/
theorem regular_cycle_impossible {sites : Fin 5 → E} {views : Fin 5 → View R}
    (C : ∀ i, Chart M (views i) x (sites i))
    (hr : ∀ i, (C i).rightPoint = sites (Cycle.next i))
    (hl : ∀ i, (C i).leftPoint = sites (Cycle.prev i))
    (hu : R.U = longitude R.a)
    (hv : ∀ i, (views i).V = longitude (views i).b)
    (sep : ∀ i, (views i).Separation)
    (rings : (∀ i, (views i).b = R.a) ∨ (29 / 100 < R.a ∧ ShortGap M)) : False := by
  have hua : 309 / 1000 ≤ R.U := by rw [hu]; exact longitude_lower _
  have hvb (i) : 309 / 1000 ≤ (views i).V := by rw [hv]; exact longitude_lower _
  refine chart_cycle_impossible C hr hl
    (fun i => Classical.choice ((C i).cutoff_exists hua (hvb i))) hua
    (fun i => (C i).radius_loss (hv i)) sep ?_
  rcases rings with hs | ⟨hb, gap⟩
  · exact Or.inl (fun i => (C i).same_ring hu (hv i) (hs i))
  · right
    intro i
    apply (C i).two_rings (hv i) hb gap
    · rw [hr]
      exact (C _).axis.center_mem
    · rw [hl]
      exact (C _).axis.center_mem

namespace Chart

variable (C : Chart M v x y)

theorem positive_mem (hr : C.rightPoint ∈ M.X) (hl : C.leftPoint ∈ M.X) :
    C.zp ∈ M.X := by
  by_cases h : v.forward = true
  · simpa only [rightPoint, h, ↓reduceIte] using hr
  · simpa only [leftPoint, ite_eq_right h] using hl

theorem negative_mem (hr : C.rightPoint ∈ M.X) (hl : C.leftPoint ∈ M.X) :
    C.zm ∈ M.X := by
  by_cases h : v.forward = true
  · simpa only [leftPoint, h, ↓reduceIte] using hl
  · simpa only [rightPoint, ite_eq_right h] using hr

/-- C10. The perpendicular bisector condition on an axial neighbor would
force its signed height to equal twice the height of x, hence at most 1. -/
theorem base_nonaxial (hb : v.b ≤ 1 / 2) (hxz : dist z x = M.d)
    (hyz : dist z y ^ 2 = M.d ^ 2 * (1 + R.k)) : ¬ Axial (C.axis.F z) := by
  intro haz
  have hd := sq_pos_of_pos M.positive
  have hs : C.axis.height z ^ 2 = 1 + R.k :=
    mul_left_cancel₀ hd.ne' ((C.axis.axial_square haz).symm.trans hyz)
  have hf := C.axis.axial_expansion haz x
  have hxy := C.edge.distanceX y
  rw [C.edge.edgeX, C.edge.edgeY, C.edge.edgeZ, dist_comm] at hxy
  rw [dist_comm x z, hxz, hxy, C.base_height] at hf
  have he : C.axis.height z * (C.axis.height z - 2 * v.b) = 0 := by
    apply mul_left_cancel₀ hd.ne'
    linarith only [hf]
  rcases mul_eq_zero.mp he with he|he
  · rw [he] at hs
    linarith only [hs, R.k_pos]
  · have hle : C.axis.height z ≤ 1 := by linarith only [he, hb]
    have hlo : 0 ≤ C.axis.height z := by linarith only [he, R.ha, v.hb]
    linarith only [hs, R.k_pos, (sq_le_sq₀ hlo zero_le_one).mpr hle]

/-- A single axial point near the orthogonal projection suffices in C10. -/
theorem column_estimate {p : E} (ha : Axial (C.axis.F p))
    (hnear : |C.axis.height p - C.axis.height C.zp| ≤ 1 / 2)
    (hfar : M.d ≤ dist C.zp p) : v.plus ^ 2 ≤ R.k + 1 / 4 := by
  have hd := sq_pos_of_pos M.positive
  have he := C.axis.axial_expansion ha C.zp
  rw [C.basePos.side, C.plus_projection] at he
  have hdist := (sq_le_sq₀ M.positive.le dist_nonneg).mpr hfar
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hnear
  rw [sq_abs, C.plus_projection] at hsq
  apply le_of_mul_le_mul_left _ hd
  linarith only [he, hdist, mul_le_mul_of_nonneg_left hsq hd.le]

end Chart

theorem AxisFrame.abs_sign (A : AxisFrame M y) : |A.sign| = 1 := by
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, A.sign_sq, one_pow]

/-- Transfer a physical distance on the marked axis to the scaled signed
height, with either choice of sign for the frame. -/
theorem AxisFrame.near_height (A : AxisFrame M y) {p q : E}
    (hp : |(A.F p) 2 - (A.F q) 2| < M.d / 2) :
    |A.height p - A.height q| ≤ 1 / 2 := by
  rw [A.scaled p, A.scaled q, ← mul_sub, abs_mul, abs_mul, A.abs_sign,
    abs_of_pos M.positive, one_mul] at hp
  apply le_of_mul_le_mul_left _ M.positive
  linarith only [hp]

/-- The positive-height column case, conditional only on ring charts and
the physical coverage and separation statements of C2. -/
theorem column_cycle_impossible {sites : Fin 5 → E} {views : Fin 5 → View R}
    (C : ∀ i, Chart M (views i) x (sites i))
    (hr : ∀ i, (C i).rightPoint = sites (Cycle.next i))
    (hl : ∀ i, (C i).leftPoint = sites (Cycle.prev i))
    (hu : R.U = longitude R.a)
    (hv : ∀ i, (views i).V = longitude (views i).b)
    (hb : ∀ i, (views i).b ≤ 1 / 2)
    (rings : (∀ i, (views i).b = R.a) ∨ (29 / 100 < R.a ∧ ShortGap M))
    (cover : ∀ {z : E} (A : AxisFrame M z) (t : ℝ),
      ∃ p ∈ M.X, Axial (A.F p) ∧ |(A.F p) 2 - t| < M.d / 2)
    (away : ∀ {z : E} (A : AxisFrame M z) {p q : E}, p ∈ M.X → Axial (A.F p) →
      q ∈ M.X → ¬ Axial (A.F q) → M.d ≤ dist q p) : False := by
  refine regular_cycle_impossible C hr hl hu hv ?_ rings
  intro i
  have hz : (C i).zp ∈ M.X := by
    apply (C i).positive_mem
    · rw [hr]
      exact (C _).axis.center_mem
    · rw [hl]
      exact (C _).axis.center_mem
  have hn := (C i).base_nonaxial (hb i) (C i).basePos.unit (C i).basePos.side
  obtain ⟨p, hp, ha, he⟩ := cover (C i).axis (((C i).axis.F (C i).zp) 2)
  exact Or.inl ((C i).column_estimate ha ((C i).axis.near_height he)
    (away (C i).axis hp ha hz hn))

/-- The physical height estimate of C2 in the signed, normalized chart. -/
theorem Chart.column_height (C : Chart M v x y) (h : M.BothRays) (hx : x ∈ M.X) :
    v.b ≤ 1 / 2 := by
  have hd := sq_pos_of_pos M.positive
  have hxy : dist x y ^ 2 = M.d ^ 2 := by
    rw [dist_comm, C.edge.distanceX, C.edge.edgeX, C.edge.edgeY, C.edge.edgeZ]
    ring
  have hn : ¬ Axial (C.axis.F x) := by
    intro ha
    have he := C.axis.axial_square ha
    rw [C.base_height, hxy] at he
    have hb : v.b ^ 2 = 1 := by
      apply mul_left_cancel₀ hd.ne'
      rw [mul_one]
      exact he.symm
    linarith only [C.other_unit, hb, sq_pos_of_pos v.hr]
  have hh := M.column_height h C.axis.center_mem C.axis.origin C.axis.cluster_eq hx hn
    ((sq_eq_sq₀ dist_nonneg M.positive.le).mp hxy)
  rw [C.axis.scaled x, C.base_height, abs_mul, abs_mul, C.axis.abs_sign,
    abs_of_pos M.positive, one_mul, abs_of_pos (R.ha.trans_le v.hb)] at hh
  apply le_of_mul_le_mul_left _ M.positive
  linarith only [hh]

/-- C2 and C4–C10 in the branch with two short rays and positive least
absolute height. The ring classification and construction of compatible
charts are the remaining geometric inputs. -/
theorem both_rays_cycle_impossible {sites : Fin 5 → E} {views : Fin 5 → View R}
    (h : M.BothRays) (hx : x ∈ M.X)
    (C : ∀ i, Chart M (views i) x (sites i))
    (hr : ∀ i, (C i).rightPoint = sites (Cycle.next i))
    (hl : ∀ i, (C i).leftPoint = sites (Cycle.prev i))
    (hu : R.U = longitude R.a)
    (hv : ∀ i, (views i).V = longitude (views i).b)
    (rings : (∀ i, (views i).b = R.a) ∨ (29 / 100 < R.a ∧ ShortGap M)) : False :=
  column_cycle_impossible C hr hl hu hv (fun i => (C i).column_height h hx) rings
    (fun {_} A t => M.column_cover h A.center_mem A.origin A.cluster_eq t)
    (fun {_} A {_ _} hp ha hz hn =>
      M.column_separation h A.center_mem A.origin A.cluster_eq hp ha hz hn)

end Fivefold.Coordinates
