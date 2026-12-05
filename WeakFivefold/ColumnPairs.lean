module

public import WeakFivefold.Columns
public import WeakFivefold.Azimuth

@[expose] public section

/-! The matched-pair obstruction in C3, in the original physical scale. -/

noncomputable section
namespace Fivefold

private theorem axial_of_line (G : E ≃ᵢ E) {p q w : E} (hp : Axial (G p))
    (hq : Axial (G q)) (t : ℝ)
    (h₀ : w 0 = p 0 + t * (q 0 - p 0))
    (h₁ : w 1 = p 1 + t * (q 1 - p 1))
    (h₂ : w 2 = p 2 + t * (q 2 - p 2)) : Axial (G w) := by
  have he : (1 - t) * dist w p ^ 2 + t * dist w q ^ 2 =
      t * (1 - t) * dist p q ^ 2 := by
    rw [dist_sq_xyz, dist_sq_xyz, dist_sq_xyz, h₀, h₁, h₂]
    ring
  rw [← G.dist_eq w p, ← G.dist_eq w q, ← G.dist_eq p q, dist_sq_xyz, dist_sq_xyz,
    dist_sq_xyz, hp.1, hp.2, hq.1, hq.2] at he
  have hz := sq_nonneg (G w 2 - G p 2 - t * (G q 2 - G p 2))
  exact ⟨by nlinarith only [he, hz, sq_nonneg (G w 1)],
    by nlinarith only [he, hz, sq_nonneg (G w 0)]⟩

private theorem line_parameters {a b c d : ℝ} (hne : a * d - b * c ≠ 0) (u v : ℝ) :
    ∃ t s : ℝ, t * a = u + s * c ∧ t * b = v + s * d := by
  let t := (u * d - v * c) / (a * d - b * c)
  let s := (u * b - v * a) / (a * d - b * c)
  have ht : t * (a * d - b * c) = u * d - v * c := div_mul_cancel₀ _ hne
  have hs : s * (a * d - b * c) = u * b - v * a := div_mul_cancel₀ _ hne
  refine ⟨t, s, ?_, ?_⟩
  · apply mul_right_cancel₀ hne
    linarith only [congrArg (fun r => r * a) ht, congrArg (fun r => r * c) hs]
  · apply mul_right_cancel₀ hne
    linarith only [congrArg (fun r => r * b) ht, congrArg (fun r => r * d) hs]

/-- Two lines related by a 72-degree rotation intersect in the horizontal
plane of the matched pair. Their descriptions use arbitrary marked frames. -/
theorem rotated_lines_meet (G H : E ≃ᵢ E) {p q : E} (hne : p ≠ q) (he : p 2 = q 2)
    (hp : Axial (G p)) (hq : Axial (G q))
    (hr : Axial (H (turn p))) (hs : Axial (H (turn q))) :
    ∃ w, Axial (G w) ∧ Axial (H w) := by
  have hd : (q 0 - p 0) * (turn q 1 - turn p 1) -
      (q 1 - p 1) * (turn q 0 - turn p 0) ≠ 0 := by
    have h := mul_pos sin72_pos (sq_pos_of_pos (dist_pos.mpr hne))
    rw [dist_sq_xyz, he] at h
    rw [turn_apply_zero, turn_apply_zero, turn_apply_one, turn_apply_one]
    intro hh
    linarith only [h, hh]
  obtain ⟨t, s, h₀, h₁⟩ := line_parameters hd (turn p 0 - p 0) (turn p 1 - p 1)
  let w : E := WithLp.toLp 2 ![p 0 + t * (q 0 - p 0), p 1 + t * (q 1 - p 1), p 2]
  refine ⟨w, axial_of_line G hp hq t rfl rfl ?_, axial_of_line H hr hs s ?_ ?_ ?_⟩
  · change p 2 = _
    rw [he]; ring
  · change p 0 + t * (q 0 - p 0) = _
    linarith only [h₀]
  · change p 1 + t * (q 1 - p 1) = _
    linarith only [h₁]
  · change p 2 = _
    rw [turn_apply_two, turn_apply_two, he]; ring

theorem rotated_lines_distinct (G : E ≃ᵢ E) {p q : E} (hne : p ≠ q) (he : p 2 = q 2)
    (hp : Axial (G p)) (hq : Axial (G q))
    (hr : Axial (G (turn p))) (hs : Axial (G (turn q))) : False := by
  have ha : dist p (turn q) ^ 2 + dist q (turn p) ^ 2 -
      dist p (turn p) ^ 2 - dist q (turn q) ^ 2 = 2 * cos72 * dist p q ^ 2 := by
    simp only [dist_sq_xyz, turn_apply_zero, turn_apply_one, turn_apply_two, he]
    ring
  have hd := sq_pos_of_pos (dist_pos.mpr hne)
  have h₁ := mul_pos cos72_pos hd
  have h₂ := mul_lt_mul_of_pos_right cos72_lt_one hd
  have ht := turn_isometry.dist_eq p q
  rw [← G.dist_eq p (turn q), ← G.dist_eq q (turn p), ← G.dist_eq p (turn p),
    ← G.dist_eq q (turn q), axial_distance hp hs, axial_distance hq hr,
    axial_distance hp hr, axial_distance hq hs, sq_abs, sq_abs, sq_abs, sq_abs] at ha
  rw [← G.dist_eq (turn p) (turn q), ← G.dist_eq p q, axial_distance hr hs,
    axial_distance hp hq] at ht
  have heq : dist p q ^ 2 = (G p 2 - G q 2) ^ 2 := by
    rw [← G.dist_eq p q, axial_distance hp hq, sq_abs]
  rcases abs_eq_abs.mp ht with h|h <;>
    linarith only [ha, heq, h₁, h₂, congrArg (fun t => t * (G p 2 - G q 2)) h]

namespace Model

variable (M : Model)

/-- A short matched pair in the common model cannot have equal signed heights. -/
theorem matched_height_ne (h : M.BothRays) {p q : E}
    (hp : p ∈ M.K) (hq : q ∈ M.K) (hne : p ≠ q) (hd : dist p q < M.d) : p 2 ≠ q 2 := by
  intro he
  obtain ⟨x, hx⟩ := M.delone.nonempty
  obtain ⟨F, _, hk⟩ := M.frames x hx
  have mem (a : E) (ha : a ∈ M.K) : F.symm a ∈ M.X := by
    rw [← hk] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    rw [F.symm_apply_apply]
    exact hb.1
  obtain ⟨G, hg, hgk⟩ := M.frames _ (mem p hp)
  obtain ⟨H, hh, hhk⟩ := M.frames _ (mem (turn p) (M.rotate hp))
  have a := M.column_start (mem p hp) hg hgk
  have b := M.column_start (mem (turn p) (M.rotate hp)) hh hhk
  have c := M.column_step a (mem q hq) (by rw [F.symm.dist_eq, dist_comm]; exact hd)
  have d := M.column_step b (mem (turn q) (M.rotate hq))
    (by rw [F.symm.dist_eq, turn_isometry.dist_eq, dist_comm]; exact hd)
  have aa := M.column_axis a
  have ab := M.column_axis b
  have ac := M.column_axis c
  have ad := M.column_axis d
  obtain ⟨w, hw, hw'⟩ := rotated_lines_meet (F.symm.trans G) (F.symm.trans H) hne he
    aa ac ab ad
  have same := M.columns_intersect h a b (z := F.symm w) hw hw'
  exact rotated_lines_distinct (F.symm.trans G) hne he aa ac
    ((same _).mpr (M.column_axis b)) ((same _).mpr (M.column_axis d))

end Model

/-- Changing to a frame on a vertical pair preserves the transverse
distance from that line, including the case of a reflected frame. -/
theorem vertical_radius (G : E ≃ᵢ E) {p q : E} (hp : G p = 0) (hq : Axial (G q))
    (hne : p ≠ q) (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) (w : E) :
    ringRadius (G w) ^ 2 = (w 0 - p 0) ^ 2 + (w 1 - p 1) ^ 2 := by
  have hd := G.dist_eq q p
  have hw := G.dist_eq w p
  have hv := G.dist_eq w q
  have hn : G q 2 ≠ 0 := by
    have h := dist_pos.mpr (Ne.symm hne)
    rw [← G.dist_eq q p, hp, axial_norm hq] at h
    exact abs_pos.mp h
  rw [hp, axial_norm hq] at hd
  have hd2 := congrArg (fun x : ℝ => x ^ 2) hd
  change |G q 2| ^ 2 = dist q p ^ 2 at hd2
  rw [sq_abs, dist_sq_xyz, ← h₀, ← h₁] at hd2
  have hw2 : dist (G w) (G p) ^ 2 = dist w p ^ 2 := by rw [hw]
  have hv2 : dist (G w) (G q) ^ 2 = dist w q ^ 2 := by rw [hv]
  rw [hp, dist_sq_xyz, dist_sq_xyz] at hw2
  simp only [PiLp.zero_apply, sub_zero] at hw2
  rw [dist_sq_xyz, dist_sq_xyz, hq.1, hq.2, ← h₀, ← h₁] at hv2
  have ha : G q 2 * G w 2 = (q 2 - p 2) * (w 2 - p 2) := by
    linarith only [hd2, hw2, hv2]
  have hb : G w 2 ^ 2 = (w 2 - p 2) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [← mul_pow, ha, mul_pow]
    have hh : G q 2 ^ 2 = (q 2 - p 2) ^ 2 := by linarith only [hd2]
    rw [hh]
  rw [ringRadius_sq, ringRadiusSq]
  linarith only [hw2, hb]

private theorem orbit_near_horizontal {a b : E} (hb : b 2 = 0)
    (hr : 0 < ringRadius a) (he : ringRadius b = ringChord * ringRadius a) :
    ∃ j : Fin 5, dist ((turn^[j.val]) a) b < dist a 0 := by
  obtain ⟨j, hj⟩ := exists_turn_horizontal_dot_ge a b
  refine ⟨j, ?_⟩
  have hc : ringChord < 2 * cos36 := by
    have ht : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    unfold cos36
    linarith only [ht, ringChord_bounds.2]
  have hb' : 0 < ringRadius b := he.symm ▸ mul_pos ringChord_pos hr
  have hlt : ringRadius b ^ 2 < 2 * horizontalDot ((turn^[j.val]) a) b := by
    have h₁ : ringRadius b < 2 * cos36 * ringRadius a := by
      rw [he]; exact mul_lt_mul_of_pos_right hc hr
    linarith only [hj, mul_lt_mul_of_pos_right h₁ hb']
  have hz : (turn^[j.val]) (0 : E) = 0 := Function.iterate_fixed turn_zero j.val
  have hw := (turn_iterate_isometry j.val).dist_eq a 0
  rw [hz] at hw
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  rw [← hw, dist_sq_xyz, dist_sq_xyz, hb]
  rw [ringRadius_sq] at hlt
  unfold horizontalDot ringRadiusSq at hlt
  simp only [PiLp.zero_apply]
  linarith only [hlt]

/-- Rotate the original center around the vertical line through p. A closest
azimuthal match is short to turn p but lies off its parallel line. -/
theorem vertical_orbit_obstruction (G H : E ≃ᵢ E) {p q : E}
    (hp : G p = 0) (hq : Axial (G q)) (hu : H (turn p) = 0) (hv : Axial (H (turn q)))
    (hna : ¬ Axial p) (hne : p ≠ q) (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) :
    ∃ j : Fin 5, ∃ w : E, G w = (turn^[j.val]) (G 0) ∧
      dist w (turn p) < dist p 0 ∧ ¬ Axial (H w) := by
  have hn (a : E) : 0 ≤ ringRadius a := Real.sqrt_nonneg _
  have ha := vertical_radius G hp hq hne h₀ h₁
  have hb := vertical_radius H hu hv (turn_isometry.injective.ne hne)
    (by rw [turn_apply_zero, turn_apply_zero, h₀, h₁])
    (by rw [turn_apply_one, turn_apply_one, h₀, h₁])
  have hr : ringRadius (G 0) = ringRadius p := by
    apply (sq_eq_sq₀ (hn _) (hn _)).mp
    rw [ha, ringRadius_sq, ringRadiusSq]
    simp
  have hpos : 0 < ringRadius p := by
    apply Real.sqrt_pos.mpr
    unfold ringRadiusSq
    by_contra! h
    exact hna ⟨by nlinarith [sq_nonneg (p 1)], by nlinarith [sq_nonneg (p 0)]⟩
  have ht : ringRadius (G (turn p)) = dist (turn p) p := by
    apply (sq_eq_sq₀ (hn _) dist_nonneg).mp
    rw [ha, dist_sq_xyz, turn_apply_two]
    ring
  have hzero : G (turn p) 2 = 0 := by
    have h := congrArg (fun t : ℝ => t ^ 2) ht
    change ringRadius (G (turn p)) ^ 2 = dist (turn p) p ^ 2 at h
    rw [ringRadius_sq, ringRadiusSq, ← G.dist_eq (turn p) p, hp, dist_sq_xyz] at h
    simp only [PiLp.zero_apply, sub_zero] at h
    nlinarith only [h]
  obtain ⟨j, hj⟩ := orbit_near_horizontal (a := G 0) hzero
    (by rw [hr]; exact hpos) (by rw [hr, ht, dist_turn_eq_chord_mul_radius])
  let w := G.symm ((turn^[j.val]) (G 0))
  have hw : G w = (turn^[j.val]) (G 0) := G.apply_symm_apply _
  refine ⟨j, w, hw, ?_, ?_⟩
  · have hdist := G.dist_eq 0 p
    rw [hp, dist_comm (0 : E) p] at hdist
    rw [← hw, G.dist_eq, hdist] at hj
    exact hj
  · intro hh
    have hh' := hb w
    rw [ringRadius_sq, ringRadiusSq, hh.1, hh.2] at hh'
    have hw₀ : w 0 = turn p 0 := by nlinarith only [hh', sq_nonneg (w 1 - turn p 1)]
    have hw₁ : w 1 = turn p 1 := by nlinarith only [hh', sq_nonneg (w 0 - turn p 0)]
    have he : ringRadius (G w) = ringRadius (G (turn p)) := by
      apply (sq_eq_sq₀ (hn _) (hn _)).mp
      rw [ha, ha, hw₀, hw₁]
    rw [hw, ringRadius_iterate_turn, hr, ht, dist_turn_eq_chord_mul_radius] at he
    exact (lt_mul_of_one_lt_left hpos (by linarith [ringChord_bounds.1] : 1 < ringChord)).ne he

namespace Model

variable (M : Model)

/-- The second rotation rules out a vertical short pair through an off-axis
unit site. This obstruction also applies to an isolated short edge. -/
theorem vertical_pair_impossible {p q : E} (hp : p ∈ M.K) (hq : q ∈ M.K)
    (hna : ¬ Axial p) (hu : dist p 0 = M.d) (hne : p ≠ q) (hd : dist p q < M.d)
    (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : False := by
  obtain ⟨x, hx⟩ := M.delone.nonempty
  obtain ⟨F, _, hk⟩ := M.frames x hx
  have mem (a : E) (ha : a ∈ M.K) : F.symm a ∈ M.X := by
    rw [← hk] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    rw [F.symm_apply_apply]
    exact hb.1
  obtain ⟨G, hg, hgk⟩ := M.frames _ (mem p hp)
  obtain ⟨H, hh, hhk⟩ := M.frames _ (mem (turn p) (M.rotate hp))
  have a := M.column_start (mem p hp) hg hgk
  have b := M.column_start (mem (turn p) (M.rotate hp)) hh hhk
  have c := M.column_step a (mem q hq) (by rw [F.symm.dist_eq, dist_comm]; exact hd)
  have d := M.column_step b (mem (turn q) (M.rotate hq))
    (by rw [F.symm.dist_eq, turn_isometry.dist_eq, dist_comm]; exact hd)
  have ac := M.column_axis c
  have ad := M.column_axis d
  obtain ⟨j, w, hw, hwlt, hwoff⟩ := vertical_orbit_obstruction
    (F.symm.trans G) (F.symm.trans H) hg ac hh ad hna hne h₀ h₁
  have hx' : (F.symm.trans G) 0 ∈ M.K := by
    rw [IsometryEquiv.trans_apply, ← hgk]
    refine ⟨F.symm 0, ⟨mem 0 M.origin, ?_⟩, rfl⟩
    rw [F.symm.dist_eq, dist_comm, hu]
    exact M.visible
  have hw' := M.iterate_turn_mem hx' j.val
  rw [← hw, IsometryEquiv.trans_apply, ← hgk] at hw'
  obtain ⟨w', hw', hw'e⟩ := hw'
  have hxw : F.symm w ∈ M.X := (G.injective hw'e) ▸ hw'.1
  have hwc := M.column_step b hxw (by rw [F.symm.dist_eq]; exact hwlt.trans_eq hu)
  have hwax := M.column_axis hwc
  exact hwoff hwax

/-- C3. A matched pair cannot have both absolute heights equal to half
its length. Equal signs force intersecting axes. Opposite signs force a
vertical pair. The second endpoint need not be assumed to be a unit site. -/
theorem matched_half_heights_impossible (h : M.BothRays) {p q : E}
    (hp : p ∈ M.K) (hq : q ∈ M.K) (hna : ¬ Axial p) (hu : dist p 0 = M.d)
    (hne : p ≠ q) (hd : dist p q < M.d)
    (ha : |p 2| = dist p q / 2) (hb : |q 2| = dist p q / 2) : False := by
  rcases abs_eq_abs.mp (ha.trans hb.symm) with he|he
  · exact M.matched_height_ne h hp hq hne hd he
  · have hs : dist p q ^ 2 = 4 * p 2 ^ 2 := by
      have hh := congrArg (fun t : ℝ => t ^ 2) ha
      change |p 2| ^ 2 = (dist p q / 2) ^ 2 at hh
      rw [sq_abs] at hh
      linarith only [hh]
    rw [dist_sq_xyz, he] at hs
    apply M.vertical_pair_impossible hp hq hna hu hne hd
    · nlinarith only [hs, sq_nonneg (p 1 - q 1)]
    · nlinarith only [hs, sq_nonneg (p 0 - q 0)]

end Model
end Fivefold
