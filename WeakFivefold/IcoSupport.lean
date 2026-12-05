module

public import WeakFivefold.ColumnShell
public import WeakFivefold.Contact
public import WeakFivefold.Cone

@[expose] public section

/-! Exact directional support of the twelve-point configuration. The proof
uses the two opposite horizontal pentagons and the two poles. -/
noncomputable section
namespace Fivefold.Model

private def J : ℝ := Real.sqrt 5 / 5
private def T : ℝ := 1 - 2 * J

private theorem j_sq : J^2 = 1 / 5 := by
  unfold J
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem c_eq : cos36 = (1 + 5 * J) / 4 := by
  unfold J cos36
  ring

private theorem T_pos : 0 < T := by
  unfold T J
  linarith only [Pairs.sqrt_five_enclosure.2]

private theorem c_bounds : 0 < cos36 ∧ cos36 < 1 := by
  exact ⟨cos36_pos,by unfold cos36; linarith only [Pairs.sqrt_five_enclosure.2]⟩

private theorem support_constants :
    (1 + 4 * cos36^2) * (T + J) = 2 ∧
    (1 + 4 * cos36^2) * (T * J) = 1 - cos36^2 * (12 * T) ∧
    2 * (1 + cos36) + 4 * (1 - cos36^2) = 5 ∧
    2 * (1 - cos36) + 5 * T^2 = (1 - cos36^2) * (12 * T) := by
  have h₃ : J^3 = J / 5 := by rw [pow_succ,j_sq]; ring
  have h₄ : J^4 = 1 / 25 := by rw [show 4 = 2 * 2 by rfl,pow_mul,j_sq]; norm_num
  rw [c_eq]
  unfold T
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [j_sq,h₃,h₄]

private theorem support_high {r z s : ℝ} (hr : 0 ≤ r)
    (hmax : cos36 * r + |z| ≤ s) (hp : |z| ≤ J * s) (ht : T * s ≤ |z|) :
    r^2 + 4*z^2 ≤ 12 * T * s^2 := by
  obtain ⟨h₁,h₂,_⟩ := support_constants
  have hq := pow_le_pow_left₀ (mul_nonneg cos36_pos.le hr) (show cos36 * r ≤ s - |z| by linarith) 2
  have hk : 0 ≤ 1 + 4 * cos36^2 := by positivity
  have hneg := mul_nonpos_of_nonneg_of_nonpos hk
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (sub_nonpos.mpr hp))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos cos36_pos)
  linarith only [hq,hneg,congrArg (fun a : ℝ => a * (s*|z|)) h₁,
    congrArg (fun a : ℝ => a * s^2) h₂,congrArg (fun a : ℝ => 4 * cos36^2 * a) (sq_abs z)]

private theorem support_low {r z s a : ℝ} (hr : 0 ≤ r)
    (ha : cos36 * r ≤ a) (hu : a ≤ s + z)
    (hopp : (1 - cos36^2) * (r^2 - a^2) ≤ (s - z - cos36*a)^2)
    (ht : |z| ≤ T * s) : r^2 + 4*z^2 ≤ 12 * T * s^2 := by
  have hk : 0 < 1 - cos36 ^ 2 := by
    have h := mul_self_lt_mul_self cos36_pos.le c_bounds.2
    linarith
  have bound : (1 - cos36^2) * r^2 ≤
      (s+z)^2 + (s-z)^2 - 2*cos36*(s+z)*(s-z) := by
    by_cases h : a ≤ cos36*(s-z)
    · have h₁ := le_of_mul_le_mul_left (ha.trans h) cos36_pos
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h₁ 2) hk.le
      linarith only [h₂, sq_nonneg (s+z-cos36*(s-z))]
    · have hh := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (lt_of_not_ge h).le)
      linarith only [hopp,hh,sq_nonneg (s+z-a)]
  have hz := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hz
  obtain ⟨_,_,h₃,h₄⟩ := support_constants
  apply le_of_mul_le_mul_left _ hk
  linarith only [hz,bound,congrArg (fun t : ℝ => t * z^2) h₃,
    congrArg (fun t : ℝ => t * s^2) h₄]

private theorem c_twice : turnCosTwice = -cos36 := by
  rw [turnCosTwice_eq]
  unfold cos36 cos72
  ring

private theorem s_twice : turnSinTwice ^ 2 = 1 - cos36 ^ 2 := by
  rw [show cos36 = -turnCosTwice by rw [c_twice, neg_neg],neg_sq]
  unfold turnCosTwice turnSinTwice
  linarith only [congrArg (fun t : ℝ => 4 * cos72^2 * t) turn_cos_sq_add_sin_sq]

private theorem dot_two (q w : E) :
    horizontalDot (turn (turn q)) w =
      -cos36 * horizontalDot q w + turnSinTwice * horizontalDet q w := by
  unfold horizontalDot horizontalDet
  rw [turn_twice_apply_zero,turn_twice_apply_one,c_twice]
  ring

private theorem dot_three (q w : E) :
    horizontalDot ((turn^[3]) q) w =
      -cos36 * horizontalDot q w - turnSinTwice * horizontalDet q w := by
  have h : (turn^[3]) q = (turn^[4]) ((turn^[4]) q) := by
    rw [← Function.iterate_add_apply,show 4+4 = 3+5 by rfl, Function.iterate_add_apply,
      turn_iterate_five_apply]
  have hd : horizontalDet ((turn^[4]) q) w = cos72 * horizontalDet q w + sin72 * horizontalDot q w := by
    change horizontalDet (turn (turn (turn (turn q)))) w = _
    unfold horizontalDet horizontalDot
    rw [turn_four_apply_zero,turn_four_apply_one]
    ring
  rw [h,horizontal_dot_turn_inverse,hd,horizontal_dot_turn_inverse,← c_twice]
  unfold turnCosTwice turnSinTwice
  linarith only [congrArg (fun t : ℝ => t * horizontalDot q w) turn_cos_sq_add_sin_sq]

private def zproj (p w : E) : ℝ := (1 + 2 * cos72) / 2 * p 2 * w 2

open scoped RealInnerProductSpace

private theorem cap_bound {p w : E} {s : ℝ}
    (hm : ∀ v ∈ icoVertices p, ⟪v - pairCenter 0 (icoPole p), w⟫ ≤ s)
    {q : E} (hq : q ∈ pentagon p) :
    horizontalDot q w - zproj p w ≤ s ∧ zproj p w - horizontalDot q w ≤ s := by
  have h₁ := hm q (Or.inl (Or.inr hq))
  have h₂ := hm (icoPole p - q) (Or.inr ⟨q,Or.inr hq,rfl⟩)
  have hz : q 2 = p 2 := by
    obtain ⟨i,rfl⟩ := hq
    exact turn_iterate_third p i.val
  have e₀ : icoPole p 0 = 0 := rfl
  have e₁ : icoPole p 1 = 0 := rfl
  have e₂ : icoPole p 2 = (3 + 2 * cos72) * p 2 := rfl
  simp only [Cone.inner_xyz,horizontalDot,pairCenter,PiLp.sub_apply,PiLp.add_apply,
    PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul,e₀,e₁,e₂,hz] at h₁ h₂
  unfold zproj horizontalDot
  constructor <;> linarith only [h₁,h₂]

private theorem pole_bound {p w : E} {s : ℝ}
    (hm : ∀ v ∈ icoVertices p, ⟪v - pairCenter 0 (icoPole p), w⟫ ≤ s) :
    |zproj p w| ≤ J * s := by
  have h₁ := hm 0 (Or.inl (Or.inl rfl))
  have h₂ := hm (icoPole p) (Or.inr ⟨0,Or.inl rfl,sub_zero _⟩)
  have e₀ : icoPole p 0 = 0 := rfl
  have e₁ : icoPole p 1 = 0 := rfl
  have e₂ : icoPole p 2 = (3 + 2 * cos72) * p 2 := rfl
  simp only [Cone.inner_xyz,horizontalDot,pairCenter,PiLp.sub_apply,PiLp.add_apply,
    PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul,e₀,e₁,e₂] at h₁ h₂
  have ej : 1 + 2 * cos72 = J * (3 + 2 * cos72) := by
    unfold cos72 J
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hj : 0 ≤ J := by unfold J; positivity
  rw [zproj,ej,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hj,mul_le_mul_of_nonneg_left h₂ hj]

private theorem support_raw {p w : E} {s : ℝ}
    (hm : ∀ v ∈ icoVertices p, ⟪v - pairCenter 0 (icoPole p), w⟫ ≤ s) :
    (ringRadius p * ringRadius w)^2 + 4 * zproj p w ^ 2 ≤ 12 * T * s^2 := by
  obtain ⟨i,hi⟩ := exists_turn_horizontal_dot_ge p w
  let q := (turn^[i.val]) p
  have hq : q ∈ pentagon p := ⟨i,rfl⟩
  have ha : cos36 * (ringRadius p * ringRadius w) ≤ horizontalDot q w := by
    rw [← mul_assoc]; exact hi
  have hu := (cap_bound hm hq).1
  have hr : 0 ≤ ringRadius p * ringRadius w := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases le_total |zproj p w| (T*s) with ht|ht
  · apply support_low hr ha (by linarith only [hu]) _ ht
    have h₂ : turn (turn q) ∈ pentagon p := pentagon_transitive (show turn (turn q) ∈ pentagon q from
      ⟨(2:Fin 5),rfl⟩) hq
    have h₃ : (turn^[3]) q ∈ pentagon p := pentagon_transitive (show (turn^[3]) q ∈ pentagon q from
      ⟨(3:Fin 5),rfl⟩) hq
    have hb := (cap_bound hm h₂).2
    have hc := (cap_bound hm h₃).2
    rw [dot_two] at hb
    rw [dot_three] at hc
    have hd : |turnSinTwice * horizontalDet q w| ≤ s - zproj p w - cos36 * horizontalDot q w := by
      rw [abs_le]; constructor <;> linarith only [hb,hc]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs,mul_pow,s_twice] at hs
    have hl := horizontal_lagrange q w
    rw [show ringRadius q = ringRadius p from ringRadius_iterate_turn p i.val] at hl
    rwa [← hl,add_sub_cancel_left]
  · apply support_high hr _ (pole_bound hm) ht
    obtain ⟨j,hj⟩ := exists_turn_horizontal_dot_ge p (-w)
    have hv := (cap_bound hm (show (turn^[j.val]) p ∈ pentagon p from ⟨j,rfl⟩)).2
    have he : ringRadius (-w) = ringRadius w := by
      simp [ringRadius,ringRadiusSq]
    have hd (a : E) : horizontalDot a (-w) = -horizontalDot a w := by
      simp [horizontalDot]; ring
    rw [he,hd,mul_assoc] at hj
    rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith only [ha,hu,hj,hv]

private theorem B_inradius : Cone.B^2 = (12*T)*Icosa.inradius^2 := by
  have hi : Icosa.inradius ^ 2 = (5 + Real.sqrt 5)/8 - 1/3 := by
    linarith only [Icosa.circumradius_sq, Icosa.radius_identity]
  rw [hi,Cone.Bsq]
  unfold T J
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

variable (M : Model)

private theorem support_projection (hs : M.UnitSides) {p : E}
    (hp : M.UnitSite p) (ap : ¬ Axial p) (w : E) :
    (ringRadius p * ringRadius w)^2 + 4 * zproj p w ^ 2 =
      (12 * T) * (Icosa.inradius * M.d * ‖w‖)^2 := by
  have hr : ringRadius p = Cone.B * M.d := by
    have e := hs hp ap
    rw [dist_turn_eq_chord_mul_radius] at e
    rw [Cone.B_eq,← e,← mul_assoc,one_div,inv_mul_cancel₀ ringChord_pos.ne',one_mul]
  have eq : (1+2*cos72)^2 = 2 + 2*cos72 := by
    unfold cos72
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hh : (1+2*cos72)^2 * p 2^2 = ringRadius p^2 := by
    rw [eq]
    linarith only [M.unit_radius_identity hp,M.contact_height_sq hs hp ap]
  have hv : ringRadius w ^ 2 + w 2^2 = ‖w‖^2 := by
    rw [ringRadius_sq,← dist_zero_right,dist_sq_xyz]
    simp [ringRadiusSq]
  calc
    _ = ringRadius p ^ 2 * (ringRadius w ^ 2 + w 2 ^ 2) := by
      unfold zproj
      linarith only [congrArg (fun t : ℝ => t * w 2^2) hh]
    _ = _ := by rw [hv,hr,mul_pow,B_inradius]; ring

/-- Every direction has a supporting vertex with the exact icosahedral
inradius bound. No classification of the faces is needed. -/
theorem ico_support (hs : M.UnitSides) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) (w : E) : ∃ v ∈ icoVertices p,
      Icosa.inradius * M.d * ‖w‖ ≤ ⟪v - pairCenter 0 (icoPole p), w⟫ := by
  have hf : (icoVertices p).Finite := Set.finite_of_ncard_ne_zero
    (by rw [M.icoVertices_card hs hp ap]; decide)
  obtain ⟨v,hv,hm⟩ := Set.exists_max_image (icoVertices p)
    (fun a => ⟪a - pairCenter 0 (icoPole p),w⟫) hf ⟨0, Or.inl (Or.inl rfl)⟩
  have hvp : 0 ≤ ⟪v - pairCenter 0 (icoPole p),w⟫ := by
    have hj : 0 < J := by unfold J; positivity
    exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (pole_bound hm)) hj
  have aux := support_raw hm
  rw [M.support_projection hs hp ap] at aux
  have hi : 0 < Icosa.inradius := lt_trans (by norm_num) Icosa.inradius_bounds.1
  have hd := M.positive
  have ht := T_pos
  exact ⟨v,hv,(sq_le_sq₀ (by positivity) hvp).mp (le_of_mul_le_mul_left aux (by positivity))⟩

theorem ico_vertex_bound (hs : M.UnitSides) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) (F : E ≃ᵢ E) (x : E) :
    ∃ v ∈ icoSet F p, dist v x ^ 2 ≤
      (dist (icoCenter F p) x - Icosa.inradius * M.d) ^ 2 + M.d ^ 2 / 3 := by
  let c := pairCenter 0 (icoPole p)
  obtain ⟨v,hv,he⟩ := M.ico_support hs hp ap (F x - c)
  refine ⟨F.symm v,⟨v,hv,rfl⟩,?_⟩
  unfold icoCenter
  rw [← F.dist_eq _ x, ← F.dist_eq (F.symm (pairCenter 0 (icoPole p))) x,
    F.apply_symm_apply,F.apply_symm_apply]
  change dist v (F x) ^ 2 ≤ (dist c (F x) - _) ^ 2 + _
  have hsub : v - F x = (v - c) - (F x - c) := by abel
  have hr : ‖v - c‖ = Icosa.circumradius * M.d := by
    rw [← dist_eq_norm]; exact M.icoVertices_radius hs hp ap hv
  rw [dist_comm c,dist_eq_norm,dist_eq_norm,hsub,norm_sub_sq_real,hr]
  change Icosa.inradius * M.d * ‖F x - c‖ ≤ ⟪v - c,F x - c⟫ at he
  linarith only [he,congrArg (fun a : ℝ => a * M.d ^ 2) Icosa.radius_identity]

private theorem scale_support {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t)
    (h : (s*M.d)^2 ≤ (t - Icosa.inradius*M.d)^2 + M.d^2 / 3) :
    Icosa.F s * M.d ≤ t := by
  rw [← le_div_iff₀ M.positive]
  apply Icosa.F_le_of_support_bound hs (div_nonneg ht M.positive.le)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos M.positive)
  have hd : (t / M.d - Icosa.inradius) * M.d = t - Icosa.inradius * M.d := by
    rw [sub_mul,div_mul_cancel₀ _ M.positive.ne']
  rw [add_mul,← mul_pow,← mul_pow,hd]
  linarith only [h]

theorem ico_separation_general (hs : M.UnitSides) {F G : E ≃ᵢ E} {p q : E}
    (hp : M.UnitSite p) (ap : ¬ Axial p) (hq : M.UnitSite q) (aq : ¬ Axial q)
    {s : ℝ} (hs₁ : 1 ≤ s)
    (hsep : ∀ v ∈ icoSet F p, ∀ w ∈ icoSet G q, s * M.d ≤ dist v w) :
    Icosa.centerSeparation s * M.d ≤ dist (icoCenter F p) (icoCenter G q) := by
  have hv (v : E) (hv : v ∈ icoSet F p) : Icosa.F s * M.d ≤ dist (icoCenter G q) v := by
    obtain ⟨w,hw,hb⟩ := M.ico_vertex_bound hs hq aq G v
    rw [dist_comm w v] at hb
    exact M.scale_support hs₁ dist_nonneg
      ((pow_le_pow_left₀ (mul_nonneg (by linarith) M.positive.le) (hsep v hv w hw) 2).trans hb)
  obtain ⟨v,hv',hb⟩ := M.ico_vertex_bound hs hp ap F (icoCenter G q)
  rw [dist_comm v] at hb
  have hf := hs₁.trans (Icosa.F_gt_self hs₁).le
  exact M.scale_support hf dist_nonneg
    ((pow_le_pow_left₀ (mul_nonneg (by linarith) M.positive.le) (hv v hv') 2).trans hb)

theorem ico_separation (hs : M.UnitSides) {F G : E ≃ᵢ E} {p q : E}
    (hp : M.UnitSite p) (ap : ¬ Axial p) (hq : M.UnitSite q) (aq : ¬ Axial q)
    (hsep : ∀ v ∈ icoSet F p, ∀ w ∈ icoSet G q, M.d ≤ dist v w) :
    Icosa.centerSeparation 1 * M.d ≤ dist (icoCenter F p) (icoCenter G q) :=
  M.ico_separation_general hs hp ap hq aq le_rfl (by simpa only [one_mul] using hsep)

theorem ico_separation_strict (hs : M.UnitSides) {F G : E ≃ᵢ E} {p q : E}
    (hp : M.UnitSite p) (ap : ¬ Axial p) (hq : M.UnitSite q) (aq : ¬ Axial q)
    (hsep : ∀ v ∈ icoSet F p, ∀ w ∈ icoSet G q, M.d ≤ dist v w) :
    2217 / 1000 * M.d < dist (icoCenter F p) (icoCenter G q) :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_right Icosa.centerSeparation_base M.positive)
    (M.ico_separation hs hp ap hq aq hsep)

end Fivefold.Model
