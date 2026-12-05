module

public import WeakFivefold.ColumnRings

@[expose] public section

/-! In the equatorial case both endpoints of a ring side produce a short
match on the other endpoint's column. Their axial distances agree. This
forces two distinct horizontal projections to coincide. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

/-- One equatorial unit site leaves no room for a second off-axis unit ring. -/
theorem equator_all (h : M.BothRays) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) (he : p 2 = 0) {q : E} (hq : M.UnitSite q)
    (aq : ¬ Axial q) : q 2 = 0 := by
  by_cases hd : q ∈ pentagon p
  · obtain ⟨i,rfl⟩ := hd
    exact (turn_iterate_third p i.val).trans he
  · have t := (M.column_distinct_rings h hp hq ap aq hd).1
    rw [he,mul_zero] at t
    exact (lt_irrefl _ t).elim

private theorem equator_radius {p : E} (hp : M.UnitSite p) (he : p 2 = 0) :
    ringRadius p = M.d := by
  apply (sq_eq_sq₀ (show 0 ≤ ringRadius p from Real.sqrt_nonneg _) M.positive.le).mp
  simpa [he] using M.unit_radius_identity hp

private theorem equator_chord {p : E} (hp : M.UnitSite p) (he : p 2 = 0)
    (j : Fin 5) (hlo : M.d ^ 2 ≤ dist ((turn^[j.val]) p) p ^ 2)
    (hhi : dist ((turn^[j.val]) p) p ^ 2 < 2 * M.d ^ 2) :
    dist ((turn^[j.val]) p) p ^ 2 = (ringChord * M.d) ^ 2 := by
  have one : dist (turn p) p ^ 2 = (ringChord * M.d) ^ 2 := by
    rw [dist_turn_eq_chord_mul_radius,M.equator_radius hp he]
  have two : 2 * M.d ^ 2 ≤ dist (turn (turn p)) p ^ 2 := by
    rw [dist_turn_twice_sq, ← ringRadius_sq, M.equator_radius hp he,turnCosTwice_eq]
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

/-- Every transverse radius of a site off a two-sided supporting line
exceeds the distance scale times √3/2. The rational lower bound suffices. -/
theorem column_radius_floor (h : M.BothRays) {y z : E}
    (hy : y ∈ M.X) (hz : z ∈ M.X) {Y : E ≃ᵢ E} (oy : Y y = 0)
    (ky : Y '' cluster M.X (coveringRadius M.X) y = M.K) (az : ¬ Axial (Y z)) :
    866 / 1000 * M.d ≤ ringRadius (Y z) := by
  obtain ⟨a,ha,aa,hd⟩ := M.column_cover h hy oy ky (Y z 2)
  have hs := pow_le_pow_left₀ M.positive.le (M.column_separation h hy oy ky ha aa hz az) 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hd.le 2
  rw [sq_abs] at hb
  rw [← Y.dist_eq z a,dist_sq_xyz,aa.1,aa.2] at hs
  have hpos := M.positive
  apply (sq_le_sq₀ (by positivity) (show 0 ≤ ringRadius (Y z) from Real.sqrt_nonneg _)).mp
  rw [ringRadius_sq, ringRadiusSq]
  linarith only [hb,hs,sq_nonneg M.d]

private theorem equator_close {a b : E} (ha : M.UnitSite a) (he : a 2 = 0)
    (hb : dist b 0 ^ 2 = (ringChord * M.d) ^ 2)
    (hr : 866 / 1000 * M.d ≤ ringRadius b) :
    ∃ j : Fin 5, dist ((turn^[j.val]) a) b < M.d := by
  obtain ⟨j,hj⟩ := exists_turn_horizontal_dot_ge a b
  rw [M.equator_radius ha he] at hj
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

/-- Both orientations of a side yield a witness. The equatorial condition
turns the short link into the leg of a right triangle at the target. -/
theorem equator_step (h : M.BothRays) {x y z : E} (hy : y ∈ M.X) (hz : z ∈ M.X)
    {Y Z : E ≃ᵢ E} (oy : Y y = 0) (oz : Z z = 0)
    (ky : Y '' cluster M.X (coveringRadius M.X) y = M.K)
    (kz : Z '' cluster M.X (coveringRadius M.X) z = M.K)
    (uy : M.UnitSite (Y x)) (ey : Y x 2 = 0) (ez : Z x 2 = 0)
    (dx : dist x z = M.d) (dyz : dist z y ^ 2 = (ringChord * M.d) ^ 2) :
    ∃ w : E, Y w 2 = 0 ∧ Axial (Z w) ∧ dist w y = M.d ∧
      dist w z ^ 2 + M.d ^ 2 = (ringChord * M.d) ^ 2 ∧
      dist w x ^ 2 = (ringChord * M.d) ^ 2 := by
  have dy : dist (Y z) 0 ^ 2 = (ringChord * M.d) ^ 2 := by
    rw [← oy,Y.dist_eq,dyz]
  have ax : ¬ Axial (Y z) := by
    intro e
    have a := dist_sq_xyz (Y x) (Y z)
    have b := dist_sq_xyz (Y x) 0
    have c := dist_sq_xyz (Y z) 0
    rw [Y.dist_eq,dx,e.1,e.2,ey] at a
    rw [uy.2,ey] at b
    rw [dy,e.1,e.2] at c
    simp only [PiLp.zero_apply] at b c
    linarith only [a,b,c,sq_pos_of_pos (mul_pos ringChord_pos M.positive)]
  obtain ⟨j,hj⟩ := M.equator_close uy ey dy (M.column_radius_floor h hy hz oy ky ax)
  let w := Y.symm ((turn^[j.val]) (Y x))
  have hw : Y w = (turn^[j.val]) (Y x) := Y.apply_symm_apply _
  have hw' := (M.realizes_unit oy ky w).mp (by rw [hw]; exact M.unit_rotate uy j.val)
  have hshort : dist w z < M.d := by rwa [← Y.dist_eq w z,hw]
  have aw := M.column_axis (M.column_step (M.column_start hz oz kz) hw'.1 hshort)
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
    apply M.equator_chord uy ey j
    · rw [← hw,Y.dist_eq,pyth]; linarith only [sq_nonneg (dist w z)]
    · rw [← hw,Y.dist_eq,pyth]
      linarith only [(sq_lt_sq₀ dist_nonneg M.positive.le).mpr hshort]
  exact ⟨w,by rw [hw,turn_iterate_third,ey],aw,hw'.2,pyth.symm.trans hch,hch⟩

private theorem equator_collision {x y z w v : E} {Y : E ≃ᵢ E}
    (oy : Y y = 0) (ey : Y x 2 = 0) (ew : Y w 2 = 0) (av : Axial (Y v))
    (dx : dist x z = M.d) (dz : dist z y ^ 2 = (ringChord * M.d) ^ 2)
    (dw : dist w z ^ 2 + M.d ^ 2 = (ringChord * M.d) ^ 2)
    (dc : dist w x ^ 2 = (ringChord * M.d) ^ 2)
    (dv : dist v z = M.d) (db : dist v y ^ 2 + M.d ^ 2 = (ringChord * M.d) ^ 2) : False := by
  have hpos : M.d ^ 2 < (ringChord * M.d) ^ 2 := by
    apply (sq_lt_sq₀ M.positive.le (mul_nonneg ringChord_pos.le M.positive.le)).mpr
    exact lt_mul_of_one_lt_left M.positive (by linarith [ringChord_bounds.1])
  have ea := dist_sq_xyz (Y v) (Y y)
  have eb := dist_sq_xyz (Y z) (Y y)
  have ec := dist_sq_xyz (Y v) (Y z)
  rw [Y.dist_eq,oy,av.1,av.2] at ea
  rw [Y.dist_eq,oy] at eb
  rw [Y.dist_eq,dv,av.1,av.2] at ec
  simp only [PiLp.zero_apply] at ea eb
  have hn : Y v 2 ≠ 0 := by
    intro e
    rw [e] at ea
    linarith only [ea,hpos,db]
  have hz : Y z 2 = Y v 2 := by
    apply mul_right_cancel₀ hn
    linarith only [ea,eb,ec,dz,db]
  have ed := dist_sq_xyz (Y w) (Y z)
  rw [Y.dist_eq,ew,hz] at ed
  have h₀ : Y w 0 = Y z 0 := by
    nlinarith only [ed,ea,dw,db,sq_nonneg (Y w 1 - Y z 1)]
  have h₁ : Y w 1 = Y z 1 := by
    nlinarith only [ed,ea,dw,db,sq_nonneg (Y w 0 - Y z 0)]
  have ee := dist_sq_xyz (Y x) (Y z)
  have ef := dist_sq_xyz (Y x) (Y w)
  rw [Y.dist_eq,dx,ey] at ee
  rw [Y.dist_eq,dist_comm x w,dc,ey,ew,h₀,h₁] at ef
  linarith only [ee,ef,hpos,sq_nonneg (Y z 2)]

theorem equator_impossible (h : M.BothRays) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) (he : p 2 = 0) : False := by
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
    rw [M.equator_radius hp he] at hr
    have hs := ringRadius_sq (turn p)
    rw [hr,ringRadiusSq,ha.1,ha.2] at hs
    linarith only [hs,sq_pos_of_pos M.positive]
  have ey := M.equator_all h hp ap he ux
    (M.column_reciprocal h (M.column_start hx ofx kx) (M.column_start hy.1 oy ky) (by rwa [fy]))
  have ez := M.equator_all h hp ap he vx
    (M.column_reciprocal h (M.column_start hx ofx kx) (M.column_start hz.1 oz kz) ax)
  have dyz : dist z y ^ 2 = (ringChord * M.d) ^ 2 := by
    rw [← F.dist_eq z y,fz,fy,dist_turn_eq_chord_mul_radius,M.equator_radius hp he]
  have dx : dist x z = M.d := by rw [dist_comm,hz.2]
  obtain ⟨w,ew,_,_,dw,dc⟩ := M.equator_step h hy.1 hz.1 oy oz ky kz ux ey ez dx dyz
  obtain ⟨v,_,av,dv,db,_⟩ := M.equator_step h hz.1 hy.1 oz oy kz ky vx ez ey
    (by rw [dist_comm,hy.2]) (by rw [dist_comm,dyz])
  exact M.equator_collision oy ey ew av dx dyz dw dc dv db

/-- The positive-height reduction may use an actual minimizing unit site. -/
theorem column_min_height (h : M.BothRays) :
    ∃ p, M.UnitSite p ∧ ¬ Axial p ∧ 0 < |p 2| ∧ |p 2| < M.d / 2 ∧
      ∀ q, M.UnitSite q → ¬ Axial q → |p 2| ≤ |q 2| := by
  let S := {q | M.UnitSite q ∧ ¬ Axial q}
  have sf : S.Finite := M.finite.subset fun _ a => a.1.1
  obtain ⟨w,hw,aw,dw⟩ := M.witness
  obtain ⟨p,⟨hp,ap⟩,hm⟩ := Set.exists_min_image S (fun q => |q 2|) sf ⟨w,⟨hw,dw⟩,aw⟩
  exact ⟨p,hp,ap,abs_pos.mpr (fun e => M.equator_impossible h hp ap e),
    M.shell_height h hp ap,fun q hq aq => hm q ⟨hq,aq⟩⟩

theorem least_column_site (h : M.BothRays) :
    ∃ p, M.UnitSite p ∧ ¬ Axial p ∧ 0 < |p 2| ∧
      ∀ q, M.UnitSite q → ¬ Axial q → |p 2| ≤ |q 2| := by
  obtain ⟨p,hp,ap,hpos,_,hm⟩ := M.column_min_height h
  exact ⟨p,hp,ap,hpos,hm⟩

end Fivefold.Model
