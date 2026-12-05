module

public import WeakFivefold.DimerRings

@[expose] public section

/-! The exceptional axial side in the isolated dimer case. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

private theorem axis_swap_dist {a p : E} (ha : Axial a)
    (he : p 2 = a 2 / 2) : dist p a = dist p 0 := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_xyz,dist_sq_xyz,ha.1,ha.2,he]
  simp only [PiLp.zero_apply]
  ring

private theorem single_return {p z : E} (hp : M.UnitSite p) (ap : ¬ Axial p) (ha : Axial z)
    (one : ∀ r, M.UnitSite r → ¬ Axial r → r 2 = z 2 / 2)
    {y v : E} {G H : E ≃ᵢ E} (hg : G y = 0) (hg' : G v = z)
    (kg : G '' cluster M.X (coveringRadius M.X) y = M.K)
    (hh : H v = 0) (kh : H '' cluster M.X (coveringRadius M.X) v = M.K) :
    Axial (H y) := by
  let b (i : Fin 5) := (turn^[i.val]) p
  let w (i : Fin 5) := G.symm (b i)
  have gw (i : Fin 5) : G (w i) = b i := G.apply_symm_apply _
  have ux (i : Fin 5) : w i ∈ M.X ∧ dist (w i) y = M.d :=
    (M.realizes_unit hg kg _).mp (by rw [gw]; exact M.unit_rotate hp i.val)
  have dv (i : Fin 5) : dist (w i) v = M.d := by
    rw [← G.dist_eq,gw,hg',axis_swap_dist ha (show b i 2 = z 2 / 2 from
      (turn_iterate_third p i.val).trans (one p hp ap))]
    exact (M.unit_rotate hp i.val).2
  by_contra hy
  have hi : Function.Injective (fun i => H (w i)) :=
    H.injective.comp (G.symm.injective.comp (turn_orbit_injective ap))
  have hu (i) := (M.realizes_unit hh kh (w i)).mpr ⟨(ux i).1,dv i⟩
  obtain ⟨i,j,ai,aj,he⟩ := M.five_force_two_rings hy _ hu hi
    (fun i j => by rw [H.dist_eq,H.dist_eq,(ux i).2,(ux j).2])
  exact he ((one _ (hu i) ai).trans (one _ (hu j) aj).symm)

private theorem single_swap (h : M.Dimer) {p z : E} (hp : M.UnitSite p) (ap : ¬ Axial p)
    (hz : z ∈ M.K) (ha : Axial z) (hd : M.d < dist z 0) (hu : dist z 0 < 2 * M.d)
    (one : ∀ r, M.UnitSite r → ¬ Axial r → r 2 = z 2 / 2)
    {x y v : E} (hx : x ∈ M.X) (hy : y ∈ M.X)
    {F G H : E ≃ᵢ E} (hf : F x = 0) (kf : F '' cluster M.X (coveringRadius M.X) x = M.K)
    (hg : G y = 0) (kg : G '' cluster M.X (coveringRadius M.X) y = M.K)
    (hh : H v = 0) (kh : H '' cluster M.X (coveringRadius M.X) v = M.K)
    (hxy : dist y x = M.d) (axy : ¬ Axial (F y)) (hg' : G v = z) :
    M.UnitSite (F v) ∧ ¬ Axial (F v) ∧ H y = z := by
  have hv : v ∈ M.X := by
    have hm : G v ∈ M.K := hg'.symm ▸ hz
    rw [← kg] at hm
    obtain ⟨u,hu',e⟩ := hm
    exact (G.injective e) ▸ hu'.1
  have hgy := (M.realizes_unit hg kg x).mpr ⟨hx,by rw [dist_comm,hxy]⟩
  have ag := M.dimer_reciprocity h hx hy hf kf hg kg hxy axy
  have dx : dist x v = M.d := by
    rw [← G.dist_eq x v,hg',axis_swap_dist ha (one _ hgy ag),hgy.2]
  have dxy : dist (H y) 0 = dist z 0 := by
    have e : dist y v = dist z 0 := by rw [dist_comm,← G.dist_eq v y,hg',hg]
    simpa only [hh,e] using H.dist_eq y v
  have hhy := M.single_return hp ap ha one hg hg' kg hh kh
  have hhx := (M.realizes_unit hh kh x).mpr ⟨hx,dx⟩
  have ah : ¬ Axial (H x) := by
    intro a
    have e := three_on_line (H y 2) (H x 2)
    rw [← axial_distance hhy a,← axial_norm hhy,← axial_norm a,H.dist_eq,
      hxy,dxy,hhx.2] at e
    rcases e with e|e|e <;> linarith only [e,hd,hu,M.positive]
  refine ⟨(M.realizes_unit hf kf v).mpr ⟨hv, (dist_comm v x).trans dx⟩,
    M.dimer_reciprocity h hv hx hh kh hf kf dx ah,?_⟩
  have eq := axial_bisector hhy (dist_pos.mp (dxy.symm ▸ (M.positive.trans hd)))
    (p := H x) (by rw [hhx.2, H.dist_eq, dist_comm,hxy])
  apply dist_eq_zero.mp
  rw [axial_distance hhy ha,show (H y) 2 = z 2 by linarith only [eq,one _ hhx ah],
    sub_self,abs_zero]

private theorem no_pentagon_matching (f : Fin 5 → Fin 5) (h : ∀ i, f i ≠ i)
    (sym : ∀ i j, f i = j → f j = i) : False := by
  have n0 := h 0
  have s01 := sym 0 1
  have s02 := sym 0 2
  have s03 := sym 0 3
  have s04 := sym 0 4
  have n1 := h 1
  have s10 := sym 1 0
  have s12 := sym 1 2
  have s13 := sym 1 3
  have s14 := sym 1 4
  have n2 := h 2
  have s20 := sym 2 0
  have s21 := sym 2 1
  have s23 := sym 2 3
  have s24 := sym 2 4
  have n3 := h 3
  have s30 := sym 3 0
  have s31 := sym 3 1
  have s32 := sym 3 2
  have s34 := sym 3 4
  have n4 := h 4
  have s40 := sym 4 0
  have s41 := sym 4 1
  have s42 := sym 4 2
  have s43 := sym 4 3
  omega

theorem dimer_single_axial_impossible (h : M.Dimer) {p z : E}
    (hp : M.UnitSite p) (ap : ¬ Axial p) (hz : z ∈ M.K) (ha : Axial z)
    (hd : M.d < dist z 0) (hu : dist z 0 < 2 * M.d)
    (one : ∀ r, M.UnitSite r → ¬ Axial r → r 2 = z 2 / 2) : False := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,kf⟩ := M.frames x hx
  let y (i : Fin 5) := F.symm ((turn^[i.val]) p)
  have fy (i : Fin 5) : F (y i) = (turn^[i.val]) p := F.apply_symm_apply _
  have hy (i) := (M.realizes_unit hf kf (y i)).mp
    (by rw [fy]; exact M.unit_rotate hp i.val)
  have ay (i) : ¬ Axial (F (y i)) := by
    have hr := M.radius_floor_085 hp.1 ap
    have hh := ringRadius_iterate_turn p i.val
    rw [fy]
    intro e
    have zero : ringRadius ((turn^[i.val]) p) = 0 := by simp [ringRadius,ringRadiusSq,e.1,e.2]
    linarith only [zero,hh,hr,M.positive]
  choose G hg kg using fun i => M.frames (y i) (hy i).1
  have exists_mate (i) : ∃ j, G i (y j) = z := by
    let v := (G i).symm z
    have gv : G i v = z := (G i).apply_symm_apply _
    have hv : v ∈ M.X := by
      have hz' := hz
      rw [← kg i] at hz'
      obtain ⟨u,hu',e⟩ := hz'
      exact ((G i).injective (e.trans gv.symm)) ▸ hu'.1
    obtain ⟨H,hh,kh⟩ := M.frames v hv
    obtain ⟨hv',av,_⟩ := M.single_swap h hp ap hz ha hd hu one hx (hy i).1 hf kf
      (hg i) (kg i) hh kh (hy i).2 (ay i) gv
    have he : F v ∈ pentagon p := by
      by_contra ne
      have hs := M.dimer_distinct_opposite h hp hv' ap av ne
      rw [one p hp ap,one _ hv' av] at hs
      exact hs.not_ge (mul_self_nonneg _)
    obtain ⟨j,hj⟩ := he
    have eq : y j = v := F.injective ((fy j).trans hj)
    exact ⟨j,by rw [eq,gv]⟩
  choose f hfi using exists_mate
  apply no_pentagon_matching f
  · intro i e
    have w := hfi i
    rw [e,hg i] at w
    exact (M.positive.trans hd).ne' (dist_eq_zero.mpr w.symm)
  · intro i j eq
    have hg' := hfi i
    rw [eq] at hg'
    have he := (M.single_swap h hp ap hz ha hd hu one hx (hy i).1 hf kf
      (hg i) (kg i) (hg j) (kg j) (hy i).2 (ay i) hg').2.2
    have hi : Function.Injective y := F.symm.injective.comp (turn_orbit_injective ap)
    exact hi ((G j).injective ((hfi j).trans he.symm))

private theorem axis_long_side {r p z : E} (hr : M.UnitSite r)
    (hp : M.UnitSite p) (ap : ¬ Axial p)
    (hs : dist z 0 = dist (turn r) r) (ha : Axial z) (e : p 2 = z 2 / 2) :
    dist z 0 ≤ 1054 / 1000 * M.d ∧ 43 / 100 * M.d < |r 2| := by
  have hd := M.positive
  have bound := M.dimer_height_limit hp ap
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at bound
  have hl : dist z 0 ≤ 1054 / 1000 * M.d := by rw [axial_norm ha]; linarith
  refine ⟨hl,?_⟩
  have hh : ringRadius r < 9 / 10 * M.d := by
    rw [hs,dist_turn_eq_chord_mul_radius] at hl
    apply lt_of_mul_lt_mul_left _ ringChord_pos.le
    linarith only [hl,mul_lt_mul_of_pos_right ringChord_bounds.1 hd,hd]
  have hs' := radial_pythagoras r
  rw [hr.2] at hs'
  apply (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mp
  rw [sq_abs]
  linarith only [hs', (sq_lt_sq₀ (show 0 ≤ ringRadius r from Real.sqrt_nonneg _)
    (by positivity)).mpr hh, sq_pos_of_pos hd]

private theorem axis_angle {z v : E} (ha : Axial z) (hd : M.d < dist z 0)
    (hw : dist v 0 = dist z 0) (hc : dist v z ^ 2 = 2 * (1 + cos72) * dist z 0 ^ 2) :
    v 2 = -cos72 * z 2 ∧ ¬ Axial v := by
  have hz := M.positive.trans hd
  rw [axial_norm ha] at hz
  have he : dist v z ^ 2 = dist v 0 ^ 2 + dist z 0 ^ 2 - 2 * v 2 * z 2 := by
    rw [dist_sq_xyz,dist_sq_xyz,dist_sq_xyz,ha.1,ha.2]
    simp only [PiLp.zero_apply]
    ring
  rw [hc,hw,axial_norm ha,sq_abs] at he
  have eq : v 2 = -cos72 * z 2 := by
    apply mul_right_cancel₀ (abs_pos.mp hz)
    linarith only [he]
  refine ⟨eq,fun av => ?_⟩
  rw [axial_norm av,axial_norm ha,eq,abs_mul,abs_neg,abs_of_pos cos72_pos] at hw
  exact (mul_lt_of_lt_one_left hz cos72_lt_one).ne hw

private theorem axis_nearby {z v q : E} (ha : Axial z) (hd : M.d < dist z 0)
    (hw : dist v 0 = dist z 0) (hc : dist v z ^ 2 = 2 * (1 + cos72) * dist z 0 ^ 2)
    (hl : dist z 0 ≤ 1054 / 1000 * M.d) (hv : v ∈ M.K)
    (hq : M.UnitSite q) (aq : ¬ Axial q)
    (ht : 43 / 100 * M.d < |q 2|) (hs : q 2 * z 2 < 0) :
    ∃ i : Fin 5, dist ((turn^[i.val]) q) v < 86 / 100 * M.d := by
  have d := M.positive
  have hu : 3 / 10 ≤ cos72 := by
    have ht' := (sq_lt_sq₀ ringChord_pos.le
      (by norm_num : (0:ℝ) ≤ 1176 / 1000)).mpr ringChord_bounds.2
    rw [ringChord_sq] at ht'
    linarith only [ht']
  have hz := M.axis_angle ha hd hw hc
  have hz' : 3 / 10 * (43 / 100 * M.d * M.d) ≤ q 2 * v 2 := by
    rw [hz.1,show q 2 * (-cos72 * z 2) = cos72 * -(q 2 * z 2) by ring,
      ← abs_of_neg hs,abs_mul,← axial_norm ha]
    exact mul_le_mul hu (mul_le_mul ht.le hd.le d.le (abs_nonneg _))
      (by positivity) cos72_pos.le
  obtain ⟨i,hi⟩ := exists_turn_horizontal_dot_ge q v
  let w := (turn^[i.val]) q
  have hdot : 809 / 1000 * (85 / 100 * M.d) * (85 / 100 * M.d) ≤
      w 0 * v 0 + w 1 * v 1 :=
    (mul_le_mul (mul_le_mul cos36_lower (M.radius_floor_085 hq.1 aq).le
      (by positivity) cos36_pos.le) (M.radius_floor_085 hv hz.2).le (by positivity)
      (mul_nonneg cos36_pos.le (Real.sqrt_nonneg _))).trans hi
  have he : w 2 = q 2 := turn_iterate_third q i.val
  have hh := dist_sq_xyz w 0
  have ht' := dist_sq_xyz v 0
  rw [(M.unit_rotate hq i.val).2] at hh
  rw [hw] at ht'
  simp only [PiLp.zero_apply,sub_zero,he] at hh ht'
  refine ⟨i,(sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ 86 / 100 * M.d)).mp ?_⟩
  change dist w v ^ 2 < _
  rw [dist_sq_xyz,he]
  linarith only [hh,ht',hdot,hz',pow_le_pow_left₀ dist_nonneg hl 2,sq_pos_of_pos d]

theorem dimer_axial_exclusion (h : M.Dimer) {r p z v : E} (hr : M.UnitSite r)
    (_ar : ¬ Axial r) (least : ∀ w, M.UnitSite w → ¬ Axial w → |r 2| ≤ |w 2|)
    (hp : M.UnitSite p) (ap : ¬ Axial p) (hz : z ∈ M.K) (hv : v ∈ M.K)
    (hs : dist z 0 = dist (turn r) r) (hd : M.d < dist z 0) (hu : dist z p = M.d)
    (hw : dist v 0 = dist z 0) (hc : dist v z ^ 2 = 2 * (1 + cos72) * dist z 0 ^ 2) :
    ¬ Axial z := by
  intro ha
  have e := axial_bisector ha (dist_pos.mp (M.positive.trans hd))
    (p := p) (by rw [dist_comm p z,hu,hp.2])
  obtain ⟨hl,ht⟩ := M.axis_long_side hr hp ap hs ha e
  by_cases one : ∀ w, M.UnitSite w → ¬ Axial w → w 2 = z 2 / 2
  · exact M.dimer_single_axial_impossible h hp ap hz ha hd
      (by linarith only [hl,M.positive]) one
  push Not at one
  obtain ⟨q,hq,aq,hne⟩ := one
  have he : q ∉ pentagon p := by
    rintro ⟨j,rfl⟩
    exact hne ((turn_iterate_third p j.val).trans e)
  have opp := M.dimer_distinct_opposite h hp hq ap aq he
  have tall := ht.trans_le (least q hq aq)
  have hs' : q 2 * z 2 < 0 := by rw [e] at opp; linarith only [opp]
  obtain ⟨i,hi⟩ := M.axis_nearby ha hd hw hc hl hv hq aq tall hs'
  obtain ⟨a,hshort⟩ := h.exists
  have hgap : 86 / 100 * M.d < dist a 0 := by
    rcases dimer_positive_ring (a := a) opp with hpos|hpos
    · have hb := ht.trans_le (least p hp ap)
      rw [← M.signedHeight_abs hshort p,abs_of_nonneg hpos] at hb
      linarith only [hb,M.dimer_height_strict h hshort hp]
    · rw [← M.signedHeight_abs hshort q,abs_of_nonneg hpos] at tall
      linarith only [tall,M.dimer_height_strict h hshort hq]
  have hunit := M.unit_rotate hq i.val
  have hn : (turn^[i.val]) q ≠ v := by
    intro eq
    have hh := hunit.2
    rw [eq,hw] at hh
    exact hd.ne hh.symm
  exact (hi.trans hgap).ne (M.linked_length h hshort
    ⟨hunit.1,hv,hn,hi.trans (hgap.trans hshort.2.2)⟩)

end Fivefold.Model
