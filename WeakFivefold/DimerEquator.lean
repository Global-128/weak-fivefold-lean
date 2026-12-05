module

public import WeakFivefold.DimerProjection
public import WeakFivefold.ColumnHeight

@[expose] public section

/-! Equatorial dimer geometry. Both directions of a pentagonal side
would require the partner length to be shorter than the active-ring bound. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

theorem dimer_eq_all (h : M.Dimer) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) (he : p 2 = 0) {q : E} (hq : M.UnitSite q)
    (aq : ¬ Axial q) : q 2 = 0 := by
  by_cases hd : q ∈ pentagon p
  · obtain ⟨i,rfl⟩ := hd
    exact (turn_iterate_third p i.val).trans he
  · have t := M.dimer_distinct_opposite h hp hq ap aq hd
    rw [he,mul_zero] at t
    exact (lt_irrefl _ t).elim

private theorem dimer_eq_radius {p : E} (hp : M.UnitSite p) (he : p 2 = 0) :
    ringRadius p = M.d := by
  apply (sq_eq_sq₀ (show 0 ≤ ringRadius p from Real.sqrt_nonneg _) M.positive.le).mp
  simpa [he] using M.unit_radius_identity hp

private theorem dimer_eq_chord {p : E} (hp : M.UnitSite p) (he : p 2 = 0)
    (j : Fin 5) (hlo : M.d ^ 2 ≤ dist ((turn^[j.val]) p) p ^ 2)
    (hhi : dist ((turn^[j.val]) p) p ^ 2 < 2 * M.d ^ 2) :
    dist ((turn^[j.val]) p) p ^ 2 = (ringChord * M.d) ^ 2 := by
  have one : dist (turn p) p ^ 2 = (ringChord * M.d) ^ 2 := by
    rw [dist_turn_eq_chord_mul_radius,M.dimer_eq_radius hp he]
  have two : 2 * M.d ^ 2 ≤ dist (turn (turn p)) p ^ 2 := by
    rw [dist_turn_twice_sq, ← ringRadius_sq, M.dimer_eq_radius hp he,turnCosTwice_eq]
    linarith only [mul_nonneg cos72_pos.le (sq_nonneg M.d),sq_nonneg M.d]
  have three : 2 * M.d ^ 2 ≤ dist ((turn^[3]) p) p ^ 2 := by
    rw [← (turn_iterate_isometry 2).dist_eq]
    rw [← Function.iterate_add_apply,show 2+3 = 5 by rfl,turn_iterate_five_apply,dist_comm]
    exact two
  have four : dist ((turn^[4]) p) p ^ 2 = (ringChord * M.d) ^ 2 := by
    rw [← turn_isometry.dist_eq]
    change dist ((turn^[5]) p) (turn p) ^ 2 = _
    rw [turn_iterate_five_apply,dist_comm]
    exact one
  fin_cases j
  · change M.d ^ 2 ≤ dist p p ^ 2 at hlo
    rw [dist_self] at hlo
    linarith only [hlo,sq_pos_of_pos M.positive]
  · exact one
  · exact (not_lt_of_ge two hhi).elim
  · exact (not_lt_of_ge three hhi).elim
  · exact four


private theorem dimer_eq_close {a b : E} (ha : M.UnitSite a) (he : a 2 = 0)
    (hb : dist b 0 ^ 2 = (ringChord * M.d) ^ 2)
    (hr : 866 / 1000 * M.d ≤ ringRadius b) :
    ∃ j : Fin 5, dist ((turn^[j.val]) a) b < M.d := by
  obtain ⟨j,hj⟩ := exists_turn_horizontal_dot_ge a b
  rw [M.dimer_eq_radius ha he] at hj
  have hd := M.positive
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_right cos36_lower hd.le)
    hr (by positivity) (mul_nonneg cos36_pos.le hd.le)
  have hdot := hprod.trans hj
  have hch := pow_le_pow_left₀ (mul_nonneg ringChord_pos.le hd.le)
    (mul_le_mul_of_nonneg_right ringChord_bounds.2.le hd.le) 2
  let c := (turn^[j.val]) a
  have hc : dist c 0 ^ 2 = M.d ^ 2 := by rw [(M.unit_rotate ha j.val).2]
  have hcz : c 2 = 0 := (turn_iterate_third a j.val).trans he
  have hdot' : 809 / 1000 * M.d * (866 / 1000 * M.d) ≤ c 0 * b 0 + c 1 * b 1 := hdot
  rw [dist_sq_xyz,hcz] at hc
  rw [dist_sq_xyz] at hb
  simp only [PiLp.zero_apply] at hc hb
  refine ⟨j,(sq_lt_sq₀ dist_nonneg hd.le).mp ?_⟩
  change dist c b ^ 2 < _
  rw [dist_sq_xyz,hcz]
  linarith only [hc,hb,hch,hdot',sq_pos_of_pos hd]


private theorem active_partner_sq {a : E} (active : 1 ≤ (dist a 0 / M.d) ^ 2 + 382 / 1000) :
    618 / 1000 * M.d ^ 2 ≤ dist a 0 ^ 2 := by
  have hh : 618 / 1000 ≤ (dist a 0 / M.d) ^ 2 := by linarith only [active]
  rw [div_pow] at hh
  exact (le_div_iff₀ (sq_pos_of_pos M.positive)).mp hh

theorem equatorial_pair_projections {p z v : E} (hp : M.UnitSite p) (he : p 2 = 0)
    (hz : dist z p = M.d) (hv : dist v p = M.d)
    (dz : dist z 0 ^ 2 = (ringChord * M.d) ^ 2)
    (dv : dist v 0 ^ 2 = (ringChord * M.d) ^ 2)
    (hc : dist z v ^ 2 = 2 * (1 + cos72) * (ringChord * M.d) ^ 2) :
    z 2 + v 2 = 0 := by
  have h₁ := dist_sq_xyz p 0
  rw [hp.2,he] at h₁
  have h₂ := dist_sq_xyz z p
  have h₃ := dist_sq_xyz v p
  rw [hz,he] at h₂
  rw [hv,he] at h₃
  rw [dist_sq_xyz,mul_pow,ringChord_sq] at dz dv hc
  simp only [PiLp.zero_apply] at dz dv h₁
  let t := 2 * (1 - cos72)
  have h₄ : (z 0 + v 0 - t * p 0)^2 + (z 1 + v 1 - t * p 1)^2 + (z 2 + v 2)^2 = 0 := by
    unfold t
    linarith only [dz,dv,hc,h₁,h₂,h₃,congrArg (fun u => cos72*u) dz,
      congrArg (fun u => cos72*u) dv,congrArg (fun u => cos72*u) h₁,
      congrArg (fun u => cos72^2*u) h₁,congrArg (fun u => cos72*u) h₂,
      congrArg (fun u => cos72*u) h₃]
  apply sq_eq_zero_iff.mp
  linarith only [h₄,sq_nonneg (z 0 + v 0 - t * p 0),sq_nonneg (z 1 + v 1 - t * p 1),
    sq_nonneg (z 2 + v 2)]

theorem equatorial_radius_floor (h : M.Dimer) {a z v : E} (ha : M.Short a)
    (active : 1 ≤ (dist a 0 / M.d) ^ 2 + 382 / 1000)
    (hz : z ∈ M.K) (hv : v ∈ M.K) (he : z 2 + v 2 = 0)
    (dz : dist z 0 ^ 2 = (ringChord * M.d) ^ 2)
    (dv : dist v 0 ^ 2 = (ringChord * M.d) ^ 2) :
    866 / 1000 * M.d ≤ ringRadius z := by
  have hd := M.positive
  have hl : M.d ^ 2 < (ringChord * M.d) ^ 2 := by
    apply (sq_lt_sq₀ hd.le (mul_nonneg ringChord_pos.le hd.le)).mpr
    exact lt_mul_of_one_lt_left hd (by linarith [ringChord_bounds.1])
  have aux (w : E) (hw : w ∈ M.K) (dw : dist w 0 ^ 2 = (ringChord * M.d) ^ 2) :
      2 * (w 2 * a 2) ≤ (ringChord * M.d) ^ 2 - M.d ^ 2 + dist a 0 ^ 2 := by
    have lo := (sq_lt_sq₀ hd.le dist_nonneg).mp (hl.trans_eq dw.symm)
    have hs := pow_le_pow_left₀ hd.le (M.axial_partner_side h ha hw lo) 2
    have ax := M.short_axis _ ha.1 ha.2.2
    have hh : dist w a ^ 2 = dist w 0 ^ 2 + dist a 0 ^ 2 - 2 * (w 2 * a 2) := by
      rw [dist_sq_xyz,dist_sq_xyz,dist_sq_xyz,ax.1,ax.2]
      simp only [PiLp.zero_apply]
      ring
    linarith only [hh,dw,hs]
  have hb : 2 * (|z 2| * dist a 0) ≤ (ringChord * M.d) ^ 2 - M.d ^ 2 + dist a 0 ^ 2 := by
    have e : |z 2| * dist a 0 = |z 2 * a 2| := by
      rw [abs_mul,axial_norm (M.short_axis _ ha.1 ha.2.2)]
    rw [e,abs_eq_max_neg,max_def]
    split
    · have hs := aux v hv dv
      rw [show v 2 = -z 2 by linarith only [he]] at hs
      linarith only [hs]
    · exact aux z hz dz
  have hd' := dist_pos.mpr ha.2.1
  have hlarge := M.active_partner_sq active
  have hc₁ := (sq_lt_sq₀ (by norm_num) ringChord_pos.le).mpr ringChord_bounds.1
  have hc₂ := (sq_lt_sq₀ ringChord_pos.le (by norm_num)).mpr ringChord_bounds.2
  have hsize : 78 / 100 * M.d < dist a 0 := by
    apply (sq_lt_sq₀ (by positivity) dist_nonneg).mp
    linarith only [hlarge,sq_pos_of_pos hd]
  have axis : |z 2| ≤ 7 / 10 * M.d := by
    apply le_of_mul_le_mul_right _ hd'
    rw [mul_pow] at hb
    have hsec := mul_nonneg (sub_nonneg.mpr hsize.le) (sub_nonneg.mpr ha.2.2.le)
    linarith only [hb,hsec,mul_le_mul_of_nonneg_right hc₂.le (sq_nonneg M.d),
      mul_le_mul_of_nonneg_left ha.2.2.le hd.le,sq_nonneg M.d]
  have hb' := pow_le_pow_left₀ (abs_nonneg _) axis 2
  rw [sq_abs] at hb'
  rw [radial_pythagoras,mul_pow] at dz
  apply (sq_le_sq₀ (by positivity) (show 0 ≤ ringRadius z from Real.sqrt_nonneg _)).mp
  linarith only [dz,hb',mul_le_mul_of_nonneg_right hc₁.le (sq_nonneg M.d),sq_nonneg M.d]

private theorem equatorial_match_contradiction (h : M.Dimer) {a : E} (ha : M.Short a)
    (active : 1 ≤ (dist a 0 / M.d) ^ 2 + 382 / 1000)
    {x y z : E} (hz : z ∈ M.X) {Y Z : E ≃ᵢ E} (oy : Y y = 0) (oz : Z z = 0)
    (ky : Y '' cluster M.X (coveringRadius M.X) y = M.K)
    (kz : Z '' cluster M.X (coveringRadius M.X) z = M.K)
    (uy : M.UnitSite (Y x)) (ey : Y x 2 = 0) (ez : Z x 2 = 0)
    (dx : dist x z = M.d) (dyz : dist z y ^ 2 = (ringChord * M.d) ^ 2)
    (floor : 866 / 1000 * M.d ≤ ringRadius (Y z)) : False := by
  have dy : dist (Y z) 0 ^ 2 = (ringChord * M.d) ^ 2 := by
    rw [← oy,Y.dist_eq,dyz]
  obtain ⟨j,hj⟩ := M.dimer_eq_close uy ey dy floor
  let w := Y.symm ((turn^[j.val]) (Y x))
  have hw : Y w = (turn^[j.val]) (Y x) := Y.apply_symm_apply _
  have hw' := (M.realizes_unit oy ky w).mp (by rw [hw]; exact M.unit_rotate uy j.val)
  have hshort : dist w z < M.d := by rwa [← Y.dist_eq w z,hw]
  have hn : w ≠ z := by
    intro e
    rw [← e, hw'.2] at dyz
    have ht := mul_lt_mul_of_pos_right ringChord_bounds.1 M.positive
    apply (ne_of_lt ((sq_lt_sq₀ M.positive.le (mul_nonneg ringChord_pos.le M.positive.le)).mpr
      (by linarith only [ht,M.positive]))) dyz
  have hs := (M.realizes_short hz oz kz w).mpr ⟨hw'.1,hn,hshort⟩
  have aw := M.short_axis _ hs.1 hs.2.2
  have pyth : dist w x ^ 2 = dist w z ^ 2 + M.d ^ 2 := by
    have a := dist_sq_xyz (Z w) (Z x)
    have b := dist_sq_xyz (Z w) (Z z)
    have c := dist_sq_xyz (Z x) (Z z)
    rw [Z.dist_eq,aw.1,aw.2,ez] at a
    rw [Z.dist_eq,oz,aw.1,aw.2] at b
    rw [Z.dist_eq,oz,ez,dx] at c
    simp only [PiLp.zero_apply] at b c
    linarith only [a,b,c]
  have hch : dist w x ^ 2 = (ringChord * M.d) ^ 2 := by
    rw [← Y.dist_eq w x,hw]
    apply M.dimer_eq_chord uy ey j
    · rw [← hw,Y.dist_eq,pyth]; linarith only [sq_nonneg (dist w z)]
    · rw [← hw,Y.dist_eq,pyth]
      linarith only [(sq_lt_sq₀ dist_nonneg M.positive.le).mpr hshort]
  have hlen : dist w z = dist a 0 := by
    rw [← Z.dist_eq w z,oz,h.unique hs ha]
  rw [hlen,hch,mul_pow] at pyth
  have hbound := (sq_lt_sq₀ ringChord_pos.le (by norm_num)).mpr ringChord_bounds.2
  linarith only [pyth,mul_le_mul_of_nonneg_right hbound.le (sq_nonneg M.d),
    M.active_partner_sq active,sq_pos_of_pos M.positive]

theorem dimer_equator_impossible (h : M.Dimer) {a p : E} (hs : M.Short a)
    (hp : M.UnitSite p) (ap : ¬ Axial p) (he : p 2 = 0)
    (active : 1 ≤ (dist a 0 / M.d) ^ 2 + 382 / 1000) : False := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,ofx,kx⟩ := M.frames x hx
  let y := F.symm p
  let z := F.symm (turn p)
  have fy : F y = p := F.apply_symm_apply _
  have fz : F z = turn p := F.apply_symm_apply _
  have hy := (M.realizes_unit ofx kx y).mp (by rwa [fy])
  have hz := (M.realizes_unit ofx kx z).mp (by rw [fz]; exact M.unit_rotate hp 1)
  obtain ⟨Y,oy,ky⟩ := M.frames y hy.1
  obtain ⟨Z,oz,kz⟩ := M.frames z hz.1
  have ux : M.UnitSite (Y x) := (M.realizes_unit oy ky x).mpr ⟨hx,by rw [dist_comm,hy.2]⟩
  have vx : M.UnitSite (Z x) := (M.realizes_unit oz kz x).mpr ⟨hx,by rw [dist_comm,hz.2]⟩
  have ax : ¬ Axial (F z) := by
    rw [fz]
    intro ha
    have hr := ringRadius_turn p
    rw [M.dimer_eq_radius hp he] at hr
    have hs := ringRadius_sq (turn p)
    rw [hr,ringRadiusSq,ha.1,ha.2] at hs
    linarith only [hs,sq_pos_of_pos M.positive]
  have ey := M.dimer_eq_all h hp ap he ux
    (M.dimer_reciprocity h hx hy.1 ofx kx oy ky hy.2 (by rwa [fy]))
  have ez := M.dimer_eq_all h hp ap he vx
    (M.dimer_reciprocity h hx hz.1 ofx kx oz kz hz.2 ax)
  have dyz : dist z y ^ 2 = (ringChord * M.d) ^ 2 := by
    rw [← F.dist_eq z y,fz,fy,dist_turn_eq_chord_mul_radius,M.dimer_eq_radius hp he]
  have dx : dist x z = M.d := by rw [dist_comm,hz.2]
  let v := F.symm ((turn^[4]) p)
  have fv : F v = (turn^[4]) p := F.apply_symm_apply _
  have hv := (M.realizes_unit ofx kx v).mp (by rw [fv]; exact M.unit_rotate hp 4)
  have tf : turn ((turn^[4]) p) = p := turn_iterate_five_apply p
  have dev : dist v y = dist z y := by
    rw [← F.dist_eq v y,← F.dist_eq z y,fv,fy,fz,← turn_isometry.dist_eq ((turn^[4]) p) p,
      tf,dist_comm]
  have diag : dist (Y z) (Y v) ^ 2 = 2 * (1 + cos72) * (ringChord * M.d) ^ 2 := by
    rw [Y.dist_eq,← F.dist_eq z v,fz,fv,← turn_isometry.dist_eq,tf,dist_turn_twice_sq,
      ← ringRadius_sq,M.dimer_eq_radius hp he,turnCosTwice,mul_pow,ringChord_sq]
    ring
  have dz : dist (Y z) 0 ^ 2 = (ringChord * M.d) ^ 2 := by rw [← oy,Y.dist_eq,dyz]
  have dv : dist (Y v) 0 ^ 2 = (ringChord * M.d) ^ 2 := by rw [← oy,Y.dist_eq,dev,dyz]
  have sum := M.equatorial_pair_projections ux ey
    (by rw [Y.dist_eq,hz.2] : dist (Y z) (Y x) = M.d)
    (by rw [Y.dist_eq,hv.2] : dist (Y v) (Y x) = M.d) dz dv diag
  have visible : dist z y ≤ 2 * coveringRadius M.X := by
    rw [← F.dist_eq z y,fz,fy]
    exact M.dimer_ring_visible h hp.1 hp.2
  have vz : Y z ∈ M.K := by rw [← ky]; exact ⟨z,⟨hz.1,visible⟩,rfl⟩
  have vv : Y v ∈ M.K := by rw [← ky]; exact ⟨v,⟨hv.1,dev.trans_le visible⟩,rfl⟩
  exact M.equatorial_match_contradiction h hs active hz.1 oy oz ky kz ux ey ez dx dyz
    (M.equatorial_radius_floor h hs active vz vv sum dz dv)

end Fivefold.Model
