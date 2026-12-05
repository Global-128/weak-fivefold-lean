module

public import WeakFivefold.Hub

@[expose] public section

/-! B4. A reciprocal radial step at each vertex produces a pair of nearby
centers. All distances retain the off-axis scale. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

def RadialSteps (s : ℝ) : Prop :=
  ∀ x c, M.Hub x c → ∃ y a, M.Hub y a ∧ dist a c = s ∧
    dist a x = s - Icosa.circumradius*M.d ∧ dist c y = s - Icosa.circumradius*M.d

private def Along (r s : ℝ) (c x a : E) : Prop :=
  ∀ i, r*(a i - c i) = s*(x i - c i)

private theorem along_of_dist {c x a : E} {r s : ℝ} (hx : dist x c = r)
    (ha : dist a c = s) (hd : dist a x = s-r) : Along r s c x a := by
  have he (u v : E) {d : ℝ} (e : dist u v = d) :
      (u 0-v 0)^2+(u 1-v 1)^2+(u 2-v 2)^2 = d^2 := by rw [← e,dist_sq_xyz]
  have hh : (r*(a 0-c 0)-s*(x 0-c 0))^2 + (r*(a 1-c 1)-s*(x 1-c 1))^2 +
      (r*(a 2-c 2)-s*(x 2-c 2))^2 = 0 := by
    linarith only [congrArg (fun t => (s^2-r*s)*t) (he _ _ hx),
      congrArg (fun t => (r^2-r*s)*t) (he _ _ ha),congrArg (fun t => (r*s)*t) (he _ _ hd)]
  have h0 := sq_nonneg (r*(a 0-c 0)-s*(x 0-c 0))
  have h1 := sq_nonneg (r*(a 1-c 1)-s*(x 1-c 1))
  have h2 := sq_nonneg (r*(a 2-c 2)-s*(x 2-c 2))
  intro i
  fin_cases i
  · change r*(a 0-c 0) = s*(x 0-c 0)
    apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; linarith only [hh,h0,h1,h2]
  · change r*(a 1-c 1) = s*(x 1-c 1)
    apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; linarith only [hh,h0,h1,h2]
  · change r*(a 2-c 2) = s*(x 2-c 2)
    apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; linarith only [hh,h0,h1,h2]

private theorem near_scale {x z c a b : E} {s : ℝ} (hx : M.Hub x c) (hz : M.Hub z c)
    (hs : M.UnitSides) (dx : dist z x = M.d)
    (ha : dist a c = s) (ax : dist a x = s-Icosa.circumradius*M.d)
    (hb : dist b c = s) (bz : dist b z = s-Icosa.circumradius*M.d) :
    Icosa.circumradius^2 * dist b a ^ 2 = s^2 := by
  let r := Icosa.circumradius*M.d
  have u := along_of_dist (M.hub_radius hs hx) ha ax
  have v := along_of_dist (M.hub_radius hs hz) hb bz
  have h (i) : r^2 * (b i-a i)^2 = s^2 * (z i-x i)^2 := by
    have eq : r*(b i-a i) = s*(z i-x i) := by
      unfold r; linarith only [u i,v i]
    rw [← mul_pow,eq,mul_pow]
  apply mul_right_cancel₀ (sq_pos_of_pos M.positive).ne'
  have he : r^2 * dist b a ^ 2 = s^2 * dist z x ^ 2 := by
    rw [dist_sq_xyz,dist_sq_xyz]; linarith only [h 0,h 1,h 2]
  rw [dx] at he
  unfold r at he
  rw [mul_pow] at he
  linarith only [he]

private theorem step_band {a b c : E} (aa : Axial a) (ab : Axial b) {s : ℝ} (_hs : 0 < s)
    (dab : dist b a = s) (dca : dist c a = s)
    (dcb : Icosa.circumradius ^ 2 * dist c b ^ 2 = s ^ 2) :
    4469/10000*s^2 ≤ (c 2-a 2)*(b 2-a 2) ∧ (c 2-a 2)*(b 2-a 2) ≤ 4476/10000*s^2 := by
  have lo : 904/1000 < Icosa.circumradius ^ 2 := by
    rw [Icosa.circumradius_sq]
    have h5 : (2236:ℝ)/1000 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have low := mul_le_mul_of_nonneg_right lo.le (sq_nonneg (dist c b))
  have hi := mul_le_mul_of_nonneg_right Icosa.circumradius_sq_upper.le (sq_nonneg (dist c b))
  have e : dist c b ^ 2 = 2*s^2 - 2*(c 2-a 2)*(b 2-a 2) := by
    have h1 := dist_sq_xyz b a
    have h2 := dist_sq_xyz c a
    rw [dab,aa.1,aa.2,ab.1,ab.2] at h1
    rw [dca,aa.1,aa.2] at h2
    rw [dist_sq_xyz,ab.1,ab.2]
    linarith only [h1,h2]
  constructor <;> linarith only [low,hi,dcb,e]

private theorem step_estimate {a b c d : E} (aa : Axial a) (ab : Axial b) {s : ℝ}
    (hs : 0 < s) (dab : dist b a = s) (dca : dist c a = s) (ddb : dist d b = s)
    (dcb : Icosa.circumradius ^ 2 * dist c b ^ 2 = s ^ 2)
    (dda : Icosa.circumradius ^ 2 * dist d a ^ 2 = s ^ 2)
    (dot : cos36 * ringRadius c * ringRadius d ≤ horizontalDot c d) :
    c ≠ d ∧ dist c d < 57/100*s := by
  have hc := step_band aa ab hs dab dca dcb
  have hd := step_band ab aa hs ((dist_comm _ _).trans dab) ddb dda
  have he : (b 2-a 2)^2 = s^2 := by rw [← dab,axial_distance ab aa,sq_abs]
  have pos := sq_pos_of_pos hs
  have h₁ : 1/10*s^2 ≤ (d 2-c 2)*(b 2-a 2) := by
    linarith only [he,hc.2,hd.2,pos]
  have h₂ : (d 2-c 2)*(b 2-a 2) ≤ 1062/10000*s^2 := by
    linarith only [he,hc.1,hd.1]
  have lo : (d 2-c 2)^2 ≤ (1062/10000*s)^2 := by
    apply le_of_mul_le_mul_right _ pos
    have hu := pow_le_pow_left₀ (by linarith only [h₁,pos]) h₂ 2
    rw [mul_pow,he] at hu
    linarith only [hu]
  have near {z p q : E} (ap : Axial p) (di : dist z p = s) (eq : (q 2-p 2)^2=s^2)
      (e : 4469/10000*s^2 ≤ (z 2-p 2)*(q 2-p 2) ∧ (z 2-p 2)*(q 2-p 2) ≤ 4476/10000*s^2) :
      894/1000*s ≤ ringRadius z ∧ ringRadius z ≤ 895/1000*s := by
    have dl := pow_le_pow_left₀ (by positivity) e.1 2
    have du := pow_le_pow_left₀ (by linarith only [e.1,pos]) e.2 2
    rw [mul_pow (z 2 - p 2),eq] at dl du
    have heq : ringRadius z ^ 2 + (z 2-p 2)^2 = s^2 := by
      rw [← di,dist_sq_xyz,ap.1,ap.2,ringRadius_sq,ringRadiusSq,sub_zero,sub_zero]
    have h₃ := congrArg (fun t => t*s^2) heq
    have hr : 0 ≤ ringRadius z := Real.sqrt_nonneg _
    constructor
    · apply (sq_le_sq₀ (by positivity) hr).mp
      apply le_of_mul_le_mul_right _ pos
      linarith only [du,h₃,sq_nonneg (s^2)]
    · apply (sq_le_sq₀ hr (by positivity)).mp
      apply le_of_mul_le_mul_right _ pos
      linarith only [dl,h₃,sq_nonneg (s^2)]
  have nc := near aa dca he hc
  have nd := near ab ddb (by rw [sub_sq_comm]; exact he) hd
  have dprod := mul_le_mul (mul_le_mul cos36_lower nc.1 (by positivity) cos36_pos.le)
    nd.1 (by positivity) (mul_nonneg cos36_pos.le (Real.sqrt_nonneg _))
  have uc := pow_le_pow_left₀ (show 0 ≤ ringRadius c from Real.sqrt_nonneg _) nc.2 2
  have ud := pow_le_pow_left₀ (show 0 ≤ ringRadius d from Real.sqrt_nonneg _) nd.2 2
  rw [ringRadius_sq,ringRadiusSq] at uc ud
  have dd := dprod.trans dot
  unfold horizontalDot at dd
  constructor
  · rintro rfl
    rw [sub_self,zero_mul] at h₁
    linarith only [h₁,pos]
  · apply (sq_lt_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_sq_xyz]
    linarith only [uc,ud,dd,lo,pos]

private theorem scaled_dot {p q z : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h0 : r * z 0 = s * p 0) (h1 : r * z 1 = s * p 1)
    (hd : cos36 * ringRadius p * ringRadius q ≤ horizontalDot p q) :
    cos36 * ringRadius z * ringRadius q ≤ horizontalDot z q := by
  have hu : r * ringRadius z = s * ringRadius p := by
    apply (sq_eq_sq₀ (mul_nonneg hr.le (show 0 ≤ ringRadius z from Real.sqrt_nonneg _))
      (mul_nonneg hs.le (show 0 ≤ ringRadius p from Real.sqrt_nonneg _))).mp
    rw [mul_pow,mul_pow,ringRadius_sq,ringRadius_sq,ringRadiusSq,ringRadiusSq]
    linarith only [congrArg (fun t : ℝ => t^2) h0,congrArg (fun t : ℝ => t^2) h1]
  unfold horizontalDot at hd ⊢
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_left hd hs.le,congrArg (fun t => t * q 0) h0,
    congrArg (fun t => t * q 1) h1,congrArg (fun t => cos36 * t * ringRadius q) hu]

private theorem hub_neighbor (hs : M.UnitSides) {x c : E} (hc : M.Hub x c) :
    ∃ z, M.Hub z c ∧ dist z x = M.d := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  obtain ⟨p,hp,ap,eq⟩ := M.hub_frame hs hc hf hk
  have e : icoCenter F p = c := by rw [icoCenter,← eq,F.symm_apply_apply]
  have hz := M.hub_all hs hk hp ap (F.symm p) ⟨p,Or.inl (Or.inr ⟨0,rfl⟩),rfl⟩
  rw [e] at hz
  exact ⟨_,hz,by rw [← F.dist_eq (F.symm p) x,F.apply_symm_apply,hf,hp.2]⟩

theorem radial_near (hs : M.UnitSides) {s : ℝ} (sp : 0 < s) (step : M.RadialSteps s) :
    ∃ x y c d, M.Hub x c ∧ M.Hub y d ∧ c ≠ d ∧ dist c d < 57/100 * s := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  obtain ⟨p,hm,ap,dp⟩ := M.witness
  have hp : M.UnitSite p := ⟨hm,dp⟩
  let c := icoCenter F p
  have hc : M.Hub x c := M.hub_at hs hf hk hp ap
  have ac : Axial (F c) := by
    rw [show F c = pairCenter 0 (icoPole p) from F.apply_symm_apply _]
    simp [Axial,pairCenter,icoPole]
  obtain ⟨y,d,hd,dcd,dx,cy⟩ := step _ _ hc
  obtain ⟨w,hw,wy⟩ := M.hub_neighbor hs hd
  obtain ⟨v,b,hb,dbd,dw,_⟩ := step _ _ hw
  have db := M.near_scale hd hw hs wy ((dist_comm _ _).trans dcd) cy dbd dw
  let r := Icosa.circumradius * M.d
  have rp : 0 < r := mul_pos Icosa.circumradius_pos M.positive
  have aux (z a : E) (hz : M.Hub z c) (da : dist a c = s) (dz : dist a z = s-r)
      (i : Fin 3) (he : F c i = 0) : r * F a i = s * F z i := by
    have hh := along_of_dist ((F.dist_eq z c).trans (M.hub_radius hs hz))
      ((F.dist_eq a c).trans da) ((F.dist_eq a z).trans dz) i
    rwa [he,sub_zero,sub_zero] at hh
  have ad : Axial (F d) := by
    have h0 := aux _ _ hc dcd dx 0 ac.1
    have h1 := aux _ _ hc dcd dx 1 ac.2
    rw [hf,PiLp.zero_apply,mul_zero] at h0 h1
    exact ⟨(mul_eq_zero.mp h0).resolve_left rp.ne',(mul_eq_zero.mp h1).resolve_left rp.ne'⟩
  obtain ⟨i,hi⟩ := exists_turn_horizontal_dot_ge p (F b)
  let q := (turn^[i.val]) p
  let z := F.symm q
  have hq := M.unit_rotate hp i.val
  have hz : M.Hub z c := M.hub_all hs hk hp ap _ ⟨q,Or.inl (Or.inr ⟨i,rfl⟩),rfl⟩
  have zx : dist z x = M.d := by rw [← F.dist_eq z x,hf,F.apply_symm_apply];exact hq.2
  obtain ⟨u,a,ha,dac,dz,_⟩ := step _ _ hz
  have da := M.near_scale hc hz hs zx dcd dx dac dz
  have he : cos36 * ringRadius (F z) * ringRadius (F b) ≤ horizontalDot (F z) (F b) := by
    rw [show F z = q from F.apply_symm_apply _]
    dsimp only [q]
    rw [ringRadius_iterate_turn]
    exact hi
  have dot := scaled_dot rp sp (aux _ _ hz dac dz 0 ac.1) (aux _ _ hz dac dz 1 ac.2) he
  obtain ⟨hne,dlt⟩ := step_estimate ac ad sp ((F.dist_eq _ _).trans dcd)
    ((F.dist_eq _ _).trans dac) ((F.dist_eq _ _).trans dbd)
    (by rw [F.dist_eq]; exact da) (by rw [F.dist_eq]; exact db) dot
  rw [F.dist_eq] at dlt
  exact ⟨u,v,a,b,ha,hb,fun e => hne (congrArg F e),dlt⟩

theorem reciprocal_radial_distance {x y c e : E} {b R : ℝ} (hb : 0 < b) (hr : 0 < R)
    (hc : dist x c = R) (he : dist y e = R) (dxy : dist x y = b)
    (dcy : dist c y = R+b) (dxe : dist x e = R+b) : dist e c = 2*R+b := by
  have a := along_of_dist dxy dcy
    (show dist c x = R+b-b by rw [dist_comm,hc]; ring)
  have g := along_of_dist ((dist_comm y x).trans dxy) ((dist_comm e x).trans dxe)
    (show dist e y = R+b-b by rw [dist_comm,he]; ring)
  have eq (i) : b^2*(e i-c i)^2 = (2*R+b)^2*(x i-y i)^2 := by
    have w : b*(e i-c i) = -(2*R+b)*(x i-y i) := by linarith only [a i,g i]
    rw [← mul_pow,w,mul_pow,neg_sq]
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  apply mul_left_cancel₀ (sq_pos_of_pos hb).ne'
  have hh : b^2*dist e c^2 = (2*R+b)^2*dist x y^2 := by
    rw [dist_sq_xyz,dist_sq_xyz]
    linarith only [eq 0,eq 1,eq 2]
  rw [hh,dxy,mul_comm]

end Fivefold.Model
