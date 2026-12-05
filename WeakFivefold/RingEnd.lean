module

public import WeakFivefold.MaxRing

@[expose] public section

/-! A direct maximum-side argument. The two incident edges do not need
to be assigned to different rings. Their sum selects a hemisphere,
and the nearest azimuth bound forces a forbidden small side. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

private theorem choose_corner {r v u w : E} (hr : M.MaxUnit r) (hv : M.UnitSite v)
    (hu : dist u 0 = dist (turn r) r) (hw : dist w 0 = dist (turn r) r)
    (h₁ : dist u v = M.d) (h₂ : dist w v = M.d)
    (h₃ : dist u w ^ 2 = (4 - ringChord ^ 2) * dist (turn r) r ^ 2) :
    0 ≤ v 2 * u 2 ∨ 0 ≤ v 2 * w 2 := by
  by_contra! hn
  let a := dist (turn r) r
  have pu := dist_sq_xyz u 0
  have pw := dist_sq_xyz w 0
  have pv := dist_sq_xyz v 0
  have du := dist_sq_xyz u v
  have dw := dist_sq_xyz w v
  rw [hu] at pu
  rw [hw] at pw
  rw [hv.2] at pv
  rw [h₁] at du
  rw [h₂] at dw
  rw [dist_sq_xyz] at h₃
  simp only [PiLp.zero_apply,sub_zero] at pu pw pv
  have gt : a ^ 2 < v 0 * (u 0 + w 0) + v 1 * (u 1 + w 1) := by
    unfold a
    linarith only [pu,pw,pv,du,dw,hn.1,hn.2]
  have le : (u 0 + w 0)^2 + (u 1 + w 1)^2 ≤ ringChord^2 * a^2 := by
    unfold a
    linarith only [pu,pw,h₃,sq_nonneg (u 2 + w 2)]
  have hr' : ringRadius v ^ 2 * ringChord ^ 2 ≤ a ^ 2 := by
    rw [← mul_pow,mul_comm (ringRadius v)]
    apply pow_le_pow_left₀ (mul_nonneg ringChord_pos.le (show 0 ≤ ringRadius v from Real.sqrt_nonneg _))
    unfold a
    rw [dist_turn_eq_chord_mul_radius]
    exact mul_le_mul_of_nonneg_left (hr.2.2 v hv) ringChord_pos.le
  have bound := mul_le_mul_of_nonneg_left le (sq_nonneg (ringRadius v))
  have bound' := mul_le_mul_of_nonneg_right hr' (sq_nonneg a)
  rw [ringRadius_sq,ringRadiusSq] at bound bound'
  have sq := (sq_lt_sq₀ (sq_nonneg a) ((sq_nonneg a).trans gt.le)).mpr gt
  linarith only [bound,bound',sq,sq_nonneg (v 0 * (u 1 + w 1) - v 1 * (u 0 + w 0))]

private theorem sharp_corner_bounds {d a r t s z : ℝ} (hd : 0 < d)
    (ha : a^2 ≤ 1384/1000*d^2)
    (hr : 85/100*d ≤ r) (hs : 85/100*d ≤ s)
    (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hu : r^2 + t^2 = d^2) (hv : s^2 + z^2 = a^2)
    (h : 809/1000*r*s+t*z ≤ a^2/2) :
    t ≤ 1/10*d ∧ 994/1000*d ≤ r ∧ s ≤ 865/1000*d := by
  have hd2 := sq_pos_of_pos hd
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have tz := mul_nonneg ht hz
  have prod {b : ℝ} (hb : 0 ≤ b) (lower : b*d ≤ r) :
      809/1000*(b*d)*(85/100*d)+t*z ≤ a^2/2 := by
    have he := mul_le_mul lower hs (by positivity) ((by positivity : 0 ≤ b*d).trans lower)
    linarith only [he,h]
  have bound {b : ℝ} (lower : b*d ≤ r) :
      809/1000*(b*d)*s ≤ 692/1000*d^2 := by
    linarith only [h,mul_le_mul_of_nonneg_right lower hs0.le,ha,tz]
  have low := prod (by norm_num) hr
  have up : s ≤ 1007/1000*d := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [bound hr,hd2]
  have zlo : 38/100*d ≤ z := by
    apply (sq_le_sq₀ (by positivity) hz).mp
    linarith only [low,tz,hv,pow_le_pow_left₀ hs0.le up 2,hd2]
  have t1 : t ≤ 29/100*d := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [low,ha,hd2,mul_le_mul_of_nonneg_left zlo ht]
  have r1 : 955/1000*d ≤ r := by
    apply (sq_le_sq₀ (by positivity) (le_trans (by positivity) hr)).mp
    linarith only [hu,pow_le_pow_left₀ ht t1 2,hd2]
  have t2 : t ≤ 1/10*d := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [prod (by norm_num) r1,ha,hd2,mul_le_mul_of_nonneg_left zlo ht]
  have r2 : 994/1000*d ≤ r := by
    apply (sq_le_sq₀ (by positivity) (le_trans (by positivity) hr)).mp
    linarith only [hu,pow_le_pow_left₀ ht t2 2,hd2]
  refine ⟨t2,r2,?_⟩
  apply le_of_mul_le_mul_right _ hd
  linarith only [bound r2,hd2]

theorem maximal_low_corner (h : M.NoShort) {r : E} (hr : M.MaxUnit r)
    (hl : M.d < dist (turn r) r) :
    ∃ v u, M.UnitSite v ∧ ¬ Axial v ∧ |v 2| ≤ 1/10 * M.d ∧
      994/1000 * M.d ≤ ringRadius v ∧ u ∈ M.K ∧ ¬ Axial u ∧
      ringRadius u ≤ 865/1000 * M.d := by
  obtain ⟨v,u,w,hv,av,hu,hw,au,aw,du,dw,eu,ew,diag⟩ := M.maximal_corner h hr hl
  have aux (q : E) (hq : q ∈ M.K) (aq : ¬ Axial q) (dq : dist q 0 = dist (turn r) r)
      (hs : 0 ≤ v 2*q 2) :
      |v 2| ≤ 1/10 * M.d ∧ 994/1000 * M.d ≤ ringRadius v ∧
        ringRadius q ≤ 865/1000 * M.d := by
    have ha : dist q 0 ^ 2 ≤ 1384/1000*M.d^2 := by
      have hh := ringRadius_le_distance r
      rw [hr.1.2] at hh
      have he : dist q 0 ≤ 1176/1000 * M.d := by
        rw [dq,dist_turn_eq_chord_mul_radius]
        exact mul_le_mul ringChord_bounds.2.le hh (Real.sqrt_nonneg _) (by norm_num)
      linarith only [pow_le_pow_left₀ dist_nonneg he 2,sq_nonneg M.d]
    apply sharp_corner_bounds M.positive ha (M.radius_floor_085 hv.1 av).le
      (M.radius_floor_085 hq aq).le (abs_nonneg _) (abs_nonneg _)
    · rw [sq_abs,← radial_pythagoras,hv.2]
    · rw [sq_abs,← radial_pythagoras]
    · rw [← abs_mul,abs_of_nonneg hs]
      have hn := M.noShort_azimuth h hv hq (dq.trans_gt hl).ne'
      exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right cos36_lower (show 0 ≤ ringRadius v from Real.sqrt_nonneg _))
        (show 0 ≤ ringRadius q from Real.sqrt_nonneg _)) _) hn
  rcases M.choose_corner hr hv du dw eu ew diag with hu'|hw'
  · obtain ⟨a,b,c⟩ := aux u hu au du hu'
    exact ⟨v,u,hv,av,a,b,hu,au,c⟩
  · obtain ⟨a,b,c⟩ := aux w hw aw dw hw'
    exact ⟨v,w,hv,av,a,b,hw,aw,c⟩

theorem low_shell_orbit (h : M.NoShort) {v q : E} (hv : M.UnitSite v)
    (ht : |v 2| ≤ 1/10*M.d) (hr : 994/1000*M.d ≤ ringRadius v)
    (hq : q ∈ M.K) (aq : ¬ Axial q) (hd : dist q 0 ≤ 102/100*M.d) :
    q ∈ pentagon v := by
  by_contra he
  have hp := M.positive
  obtain ⟨i,hg⟩ := exists_turn_horizontal_dot_ge v q
  let z := (turn^[i.val]) v
  have hz : M.UnitSite z := M.unit_rotate hv i.val
  have hne : z ≠ q := fun e => he ⟨i,e⟩
  have hs := pow_le_pow_left₀ hp.le (M.noShort_model_sep h hz.1 hq hne) 2
  have ht' : z 2 = v 2 := turn_iterate_third _ _
  have hdot : cos36 * ringRadius v * ringRadius q ≤ z 0 * q 0 + z 1 * q 1 := hg
  have hu := dist_sq_xyz z 0
  have hq' := dist_sq_xyz q 0
  rw [hz.2] at hu
  rw [dist_sq_xyz] at hs
  simp only [PiLp.zero_apply, sub_zero] at hu hq'
  rw [ht'] at hs hu
  have hqz : |q 2| ≤ 102/100*M.d := by
    apply le_trans _ hd
    apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [sq_abs, radial_pythagoras]
    linarith only [sq_nonneg (ringRadius q)]
  have hzz := mul_le_mul ht hqz (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hzz
  have hρ := M.radius_floor_085 hq aq
  have hrq := mul_le_mul (mul_le_mul cos36_lower hr (by positivity) cos36_pos.le)
    hρ.le (by positivity) (mul_nonneg cos36_pos.le (Real.sqrt_nonneg _))
  linarith only [hs,hu,hq',hdot,(abs_le.mp hzz).1,hrq,
    pow_le_pow_left₀ dist_nonneg hd 2,sq_pos_of_pos hp]

theorem pentagon_chords {p q : E} (hq : q ∈ pentagon p) :
    q = p ∨ dist q p = dist (turn p) p ∨ dist q p = dist (turn (turn p)) p := by
  obtain ⟨i,rfl⟩ := hq
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · right; right
    change dist ((turn^[3]) p) p = _
    rw [← (turn_iterate_isometry 2).dist_eq ((turn^[3]) p) p]
    change dist ((turn^[5]) p) (turn (turn p)) = _
    rw [turn_iterate_five_apply,dist_comm]
  · right; left
    change dist ((turn^[4]) p) p = _
    rw [← turn_isometry.dist_eq ((turn^[4]) p) p]
    change dist ((turn^[5]) p) (turn p) = _
    rw [turn_iterate_five_apply,dist_comm]

private theorem unit_pole_dot_end {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (ap : Axial p) : dist q p ^ 2 = 2 * M.d^2 - 2 * (p 2 * q 2) := by
  have a := dist_sq_xyz p 0
  have b := dist_sq_xyz q 0
  rw [hp.2,ap.1,ap.2] at a
  rw [hq.2] at b
  rw [dist_sq_xyz,ap.1,ap.2]
  simp only [PiLp.zero_apply,sub_zero] at a b
  linarith

private theorem pole_chord {u w : E} (hu : M.UnitSite u) (hw : M.UnitSite w)
    (au : Axial u) (hh : |w 2| ≤ 1/10*M.d) :
    dist u w ^ 2 < (4-ringChord^2)*M.d^2 := by
  have hp := M.positive
  have low : -(M.d * (1/10*M.d)) ≤ u 2 * w 2 := by
    have hb : |u 2 * w 2| ≤ M.d * (1/10*M.d) := by
      rw [abs_mul,← axial_norm au,hu.2]
      exact mul_le_mul_of_nonneg_left hh hp.le
    exact (abs_le.mp hb).1
  have hc := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ringChord_pos.le ringChord_bounds.2.le 2) (sq_nonneg M.d)
  rw [dist_comm,M.unit_pole_dot_end hu hw au]
  linarith only [low,hc,sq_pos_of_pos hp]

private theorem orbit_chord {v u w : E} (hv : M.UnitSite v)
    (hr : 994/1000*M.d ≤ ringRadius v)
    (hu : u ∈ pentagon v) (hw : w ∈ pentagon v) :
    dist u w ^ 2 ≠ (4-ringChord^2)*M.d^2 := by
  have hp := M.positive
  have hc := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ringChord_pos.le ringChord_bounds.2.le 2) (sq_nonneg M.d)
  have huw : u ∈ pentagon w := by
    obtain ⟨i,hi⟩ := hu
    obtain ⟨j,hj⟩ := pentagon_symm hw
    change (turn^[i.val]) v = u at hi
    change (turn^[j.val]) w = v at hj
    rw [← hi,← hj,← Function.iterate_add_apply]
    by_cases h : i.val+j.val < 5
    · exact ⟨⟨_,h⟩,rfl⟩
    refine ⟨⟨i.val+j.val-5,by omega⟩,?_⟩
    change (turn^[i.val+j.val-5]) w = (turn^[i.val+j.val]) w
    conv => rhs; rw [show i.val+j.val = (i.val+j.val-5)+5 by omega,
      Function.iterate_add_apply,turn_iterate_five_apply]
  have hw' : dist w 0 = M.d ∧ ringRadius w = ringRadius v := by
    obtain ⟨i,rfl⟩ := hw
    exact ⟨(M.unit_rotate hv i.val).2,ringRadius_iterate_turn _ _⟩
  intro he
  rcases pentagon_chords huw with hi|hi|hi
  · rw [hi,dist_self] at he
    linarith only [hc,he,sq_pos_of_pos hp]
  · have hupp : dist (turn w) w ≤ 1176/1000*M.d := by
      rw [dist_turn_eq_chord_mul_radius]
      exact mul_le_mul ringChord_bounds.2.le ((ringRadius_le_distance w).trans hw'.1.le)
        (Real.sqrt_nonneg _) (by norm_num)
    rw [hi] at he
    linarith only [he,pow_le_pow_left₀ dist_nonneg hupp 2,hc,sq_pos_of_pos hp]
  · have hlg : M.d < dist (turn w) w := by
      rw [dist_turn_eq_chord_mul_radius,hw'.2]
      have lo := mul_le_mul ringChord_bounds.1.le hr (by positivity) ringChord_pos.le
      linarith only [lo,hp]
    have hk : 0 < 4-ringChord^2 := by
      linarith only [pow_le_pow_left₀ ringChord_pos.le ringChord_bounds.2.le 2]
    rw [hi,pentagon_diagonal] at he
    exact (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hp.le dist_nonneg).mpr hlg) hk).ne he.symm

theorem small_ring_impossible (h : M.NoShort) {v u : E}
    (hv : M.UnitSite v) (ht : |v 2| ≤ 1/10*M.d) (hr : 994/1000*M.d ≤ ringRadius v)
    (hu : u ∈ M.K) (au : ¬ Axial u) (hs : ringRadius u ≤ 865/1000*M.d) : False := by
  let b := dist (turn u) u
  have hp := M.positive
  have hb : M.d ≤ b := M.ring_side_ge hu au
  have hbu : b ≤ 102/100*M.d := by
    dsimp [b]
    rw [dist_turn_eq_chord_mul_radius]
    linarith only [mul_le_mul ringChord_bounds.2.le hs (Real.sqrt_nonneg _) (by norm_num),hp]
  have hbv : b ≤ 2*coveringRadius M.X := by
    apply le_trans hbu
    apply le_trans _ (M.noShort_chord_visible h)
    exact mul_le_mul_of_nonneg_right (by linarith only [ringChord_bounds.1]) hp.le
  let u' := (turn^[4]) u
  have htu : turn u' = u := turn_iterate_five_apply u
  have he : dist u' u = b := by rw [← turn_isometry.dist_eq u' u,htu,dist_comm]
  obtain ⟨T,h0,hm⟩ := M.recenter hu
  let p := T (turn u)
  let q := T u'
  have hem : p ∈ M.K := hm _ (M.rotate hu) hbv
  have hqm : q ∈ M.K := hm _ (M.iterate_turn_mem hu 4) (he.le.trans hbv)
  have pd : dist p 0 = b := by rw [← h0]; exact T.dist_eq _ _
  have qd : dist q 0 = b := by rw [← h0]; exact (T.dist_eq _ _).trans he
  have diag : dist p q ^ 2 = (4-ringChord^2)*b^2 := by
    dsimp [p,q]
    rw [T.dist_eq,← turn_isometry.dist_eq (turn u) u',htu,pentagon_diagonal]
  have hpq := no_axial_corner (hp.trans_le hb) pd qd diag
  have orbit (z : E) (hz : z ∈ M.K) (dz : dist z 0 = b) (az : ¬ Axial z) :
      z ∈ pentagon v := M.low_shell_orbit h hv ht hr hz az (dz.le.trans hbu)
  have data (z : E) (hz : z ∈ pentagon v) :
      M.UnitSite z ∧ |z 2| ≤ 1/10*M.d := by
    obtain ⟨i,rfl⟩ := hz
    refine ⟨M.unit_rotate hv i.val,?_⟩
    change |(turn^[i.val]) v 2| ≤ _
    rwa [turn_iterate_third]
  by_cases ap : Axial p
  · have hq := data q (orbit q hqm qd (fun a => hpq ⟨ap,a⟩))
    have eq := qd.symm.trans hq.1.2
    rw [eq] at diag
    exact (M.pole_chord ⟨hem,pd.trans eq⟩ hq.1 ap hq.2).ne diag
  have op := orbit p hem pd ap
  have p' := data p op
  have eq := pd.symm.trans p'.1.2
  rw [eq] at diag
  by_cases aq : Axial q
  · rw [dist_comm] at diag
    exact (M.pole_chord ⟨hqm,qd.trans eq⟩ p'.1 aq p'.2).ne diag
  exact M.orbit_chord hv hr op (orbit q hqm qd aq) diag

theorem noShort_unit_side (h : M.NoShort) {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p) :
    dist (turn p) p = M.d := by
  apply le_antisymm _ (M.ring_side_ge hp.1 ap)
  by_contra! hl
  obtain ⟨r,hr⟩ := M.maxUnit_exists
  have hle := mul_le_mul_of_nonneg_left (hr.2.2 _ hp) ringChord_pos.le
  rw [← dist_turn_eq_chord_mul_radius,← dist_turn_eq_chord_mul_radius] at hle
  obtain ⟨v,u,hv,_,ht,hr',hu,au,hs⟩ := M.maximal_low_corner h hr (hl.trans_le hle)
  exact M.small_ring_impossible h hv ht hr' hu au hs

end Fivefold.Model
