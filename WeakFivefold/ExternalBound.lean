module

public import WeakFivefold.Hub
public import WeakFivefold.Icosa
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! The five external directions in B8. After choosing the smallest
azimuth as origin, a separation strictly greater than one fifth of the
circle would put all five azimuths into four disjoint bins. -/
noncomputable section
namespace Fivefold.Model
open Real

private theorem direction_angle (p : E) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * π ∧
      p 0 = ringRadius p * cos θ ∧ p 1 = ringRadius p * sin θ := by
  have hs : p 0 ^ 2 + p 1 ^ 2 = ringRadius p ^ 2 := (ringRadius_sq p).symm
  rcases (show 0 ≤ ringRadius p from Real.sqrt_nonneg _).eq_or_lt with e|hr
  · rw [← e] at hs
    refine ⟨0,le_rfl,by positivity,?_,?_⟩ <;>
      rw [← e,zero_mul] <;> nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
  have he := abs_le.mp ((sq_le_sq₀ (abs_nonneg (p 0)) hr.le).mp (by
    rw [sq_abs]; linarith only [hs,sq_nonneg (p 1)]))
  have a : -1 ≤ p 0 / ringRadius p := (le_div_iff₀ hr).mpr (by linarith)
  have b : p 0 / ringRadius p ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
  let θ := arccos (p 0 / ringRadius p)
  have lo : 0 ≤ θ := arccos_nonneg _
  have hi : θ ≤ π := arccos_le_pi _
  have hc : p 0 = ringRadius p * cos θ := by
    unfold θ
    rw [cos_arccos a b,mul_div_cancel₀ _ hr.ne']
  rw [hc] at hs
  have heq : p 1 ^ 2 = (ringRadius p * sin θ) ^ 2 := by
    linarith only [hs,congrArg (fun t => t * ringRadius p ^ 2) (sin_sq_add_cos_sq θ)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with e|e
  · exact ⟨θ,lo,by linarith,hc,e⟩
  · exact ⟨2*π - θ,by linarith,by linarith,by rw [cos_two_pi_sub,hc],
      by rw [sin_two_pi_sub,mul_neg,e]⟩

private theorem fifth_angle : cos (2 * π / 5) = Icosa.cos72 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring,cos_two_mul,cos_pi_div_five,Icosa.cos72]
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

private def quarterBin (x : ℝ) : Fin 4 :=
  if x ≤ 2 * π / 5 then 0 else if x ≤ 4 * π / 5 then 1 else
    if x ≤ 6 * π / 5 then 2 else 3

private theorem equal_bin {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 8 * π / 5)
    (hy : 0 ≤ y) (hy' : y ≤ 8 * π / 5) (he : quarterBin x = quarterBin y) :
    |x - y| ≤ 2 * π / 5 := by
  rw [abs_le]
  unfold quarterBin at he
  split_ifs at he <;> first | contradiction | constructor <;> linarith

theorem five_azimuth_angles (f : Fin 5 → ℝ) (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 2*π) :
    ∃ i j, i ≠ j ∧ Icosa.cos72 ≤ cos (f i - f j) := by
  obtain ⟨k,_,hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hm (i) : f k ≤ f i := hmin i (Finset.mem_univ _)
  by_contra! hn
  have near {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 2*π/5) : Icosa.cos72 ≤ cos t := by
    rw [← fifth_angle]
    exact cos_le_cos_of_nonneg_of_le_pi h₀ (by linarith [pi_pos]) h₁
  have hb (i) : f i - f k ≤ 8 * π / 5 := by
    by_contra! h
    have hne : i ≠ k := by intro e; rw [e] at h; linarith [pi_pos]
    have hl := near (t := 2*π-(f i - f k)) (by linarith [hi i,lo k]) (by linarith)
    rw [cos_two_pi_sub] at hl
    exact (hn i k hne).not_ge hl
  have hinj : Function.Injective (fun i => quarterBin (f i - f k)) := by
    intro i j he
    by_contra hne
    have hu := equal_bin (sub_nonneg.mpr (hm i)) (hb i) (sub_nonneg.mpr (hm j)) (hb j) he
    rw [sub_sub_sub_cancel_right] at hu
    have ht := near (abs_nonneg _) hu
    rw [cos_abs] at ht
    exact (hn i j hne).not_ge ht
  have hc := Fintype.card_le_of_injective _ hinj
  simp at hc

theorem five_azimuth (P : Fin 5 → E) :
    ∃ i j, i ≠ j ∧ Icosa.cos72 * ringRadius (P i) * ringRadius (P j) ≤
      horizontalDot (P i) (P j) := by
  choose f lo hi h₀ h₁ using fun i => direction_angle (P i)
  obtain ⟨i,j,he,hc⟩ := five_azimuth_angles f lo hi
  refine ⟨i,j,he,?_⟩
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (show 0 ≤ ringRadius (P i) from Real.sqrt_nonneg _))
    (show 0 ≤ ringRadius (P j) from Real.sqrt_nonneg _)
  rw [horizontalDot,h₀,h₀,h₁,h₁]
  rw [cos_sub] at h
  linarith only [h]

variable (M : Model)

/-- Normalized lengths and horizontal and vertical direction cosines in a
frame where the marked point is zero and the hub is axial. -/
private theorem external_components {s : ℝ} (hs : 1 < s) {c p : E} (ha : Axial c)
    (hc : dist c 0 = Icosa.circumradius * M.d)
    (hw : dist p 0 ^ 2 ≤ (Icosa.externalRadius s * M.d) ^ 2)
    (hd : Icosa.centerSeparation s * M.d ≤ dist p c) :
    ∃ l v h : ℝ, dist p 0 = l * M.d ∧
      v * (l * M.d) * dist c 0 = -(p 2 * c 2) ∧ h * (l * M.d) = ringRadius p ∧
      0 ≤ l ∧ l ≤ Icosa.externalRadius s ∧ v ≤ 1 ∧ 0 ≤ h ∧ v^2 + h^2 = 1 ∧
      Icosa.centerSeparation s ^ 2 ≤ l^2 + Icosa.circumradius ^ 2 +
        2 * Icosa.circumradius * l * v := by
  have dp := M.positive
  have cpos := Icosa.circumradius_pos
  have sd := Icosa.centerSeparation_gt hs.le
  have sp : 0 ≤ Icosa.centerSeparation s := by linarith only [sd,hs]
  have hp : 0 < dist p 0 := by
    have hh := dist_triangle_right p c (0:E)
    rw [hc] at hh
    linarith only [hh,hd,mul_lt_mul_of_pos_right sd dp,
      mul_lt_mul_of_pos_right Icosa.circumradius_upper dp,mul_lt_mul_of_pos_right hs dp,dp]
  have hcp : 0 < dist c 0 := hc.symm ▸ mul_pos cpos dp
  let l := dist p 0 / M.d
  let v := -(p 2 * c 2) / (dist p 0 * dist c 0)
  let h := ringRadius p / dist p 0
  have hl : dist p 0 = l * M.d := (div_mul_cancel₀ _ dp.ne').symm
  have hv : v * (l * M.d) * dist c 0 = -(p 2 * c 2) := by
    rw [← hl,mul_assoc]
    exact div_mul_cancel₀ _ (mul_pos hp hcp).ne'
  have hh : h * (l * M.d) = ringRadius p := by
    rw [← hl]
    exact div_mul_cancel₀ _ hp.ne'
  have c2 : c 2 ^ 2 = dist c 0 ^ 2 := by rw [axial_norm ha,sq_abs]
  have vz : (v * (l * M.d)) ^ 2 = p 2 ^ 2 := by
    apply mul_right_cancel₀ (sq_pos_of_pos hcp).ne'
    rw [← mul_pow,hv,neg_sq,mul_pow,c2]
  have un : v^2 + h^2 = 1 := by
    apply mul_right_cancel₀ (sq_pos_of_pos hp).ne'
    rw [hl,add_mul,← mul_pow,← mul_pow,vz,hh,one_mul,← hl,radial_pythagoras p,add_comm]
  refine ⟨l,v,h,hl,hv,hh,(div_pos hp dp).le,?_,?_,div_nonneg (Real.sqrt_nonneg _) hp.le,un,?_⟩
  · apply (div_le_iff₀ dp).mpr
    exact (sq_le_sq₀ hp.le (mul_nonneg (Icosa.externalRadius_nonneg _) dp.le)).mp hw
  · nlinarith only [un,sq_nonneg h,sq_nonneg (v-1)]
  · have eq : dist p c ^ 2 = dist p 0 ^ 2 + dist c 0 ^ 2 - 2 * (p 2 * c 2) := by
      rw [dist_sq_xyz,dist_sq_xyz,dist_sq_xyz,ha.1,ha.2]
      simp only [PiLp.zero_apply]
      ring
    have sep := pow_le_pow_left₀ (mul_nonneg sp dp.le) hd 2
    rw [hl,hc] at eq
    rw [hc] at hv
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos dp)
    linarith only [sep,eq,hv]

theorem external_slice_impossible {s : ℝ} (hs : 1 < s) (hg : s ≤ Icosa.goldenRatio)
    {c : E} (ha : Axial c) (hc : dist c 0 = Icosa.circumradius * M.d)
    (P : Fin 5 → E)
    (hd : ∀ i, dist (P i) 0 ^ 2 ≤ (Icosa.externalRadius s * M.d)^2)
    (he : ∀ i, Icosa.centerSeparation s * M.d ≤ dist (P i) c)
    (hf : ∀ i j, i ≠ j → Icosa.centerSeparation s * M.d ≤ dist (P i) (P j)) : False := by
  obtain ⟨i,j,hne,hdot⟩ := five_azimuth P
  obtain ⟨l,v,a,dl,ev,ea,hl,hl',hv,ha',un,outer⟩ :=
    M.external_components hs ha hc (hd i) (he i)
  obtain ⟨m,w,b,dm,ew,eb,hm,hm',hw,hb,un',outer'⟩ :=
    M.external_components hs ha hc (hd j) (he j)
  apply Icosa.external_center_pair_conflict hs.le hg hl hl' hm hm' hv hw ha' hb un un'
    outer outer' (le_refl _)
  have hd' := M.positive
  have cp : 0 < dist c 0 := hc.symm ▸ mul_pos Icosa.circumradius_pos hd'
  have hz : v * (l*M.d) * (w * (m*M.d)) = P i 2 * P j 2 := by
    apply mul_right_cancel₀ (sq_pos_of_pos cp).ne'
    calc
      _ = (v * (l*M.d) * dist c 0) * (w * (m*M.d) * dist c 0) := by ring
      _ = _ := by rw [ev,ew,axial_norm ha,sq_abs]; ring
  have es : dist (P i) (P j) ^ 2 =
      dist (P i) 0 ^ 2 + dist (P j) 0 ^ 2 -
        2 * (horizontalDot (P i) (P j) + P i 2 * P j 2) := by
    rw [dist_sq_xyz,dist_sq_xyz,dist_sq_xyz,horizontalDot]
    simp only [PiLp.zero_apply]
    ring
  rw [dl,dm] at es
  rw [← ea,← eb] at hdot
  have sp : 0 ≤ Icosa.centerSeparation s := by linarith only [Icosa.centerSeparation_gt hs.le,hs]
  have sq := pow_le_pow_left₀ (mul_nonneg sp hd'.le) (hf i j hne) 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd')
  linarith only [sq,es,hz,hdot]

/-- B8. The five sites supplied by B7 would force a pair of external
centers below their required separation. -/
theorem external_five_impossible (hs : M.UnitSides) {s : ℝ}
    (hs₁ : 1 < s) (hs₂ : s ≤ Icosa.goldenRatio) {x c : E} (hc : M.Hub x c)
    (D : Fin 5 → E)
    (hd : ∀ i, dist (D i) x ^ 2 ≤ (Icosa.externalRadius s * M.d)^2)
    (he : ∀ i, Icosa.centerSeparation s * M.d ≤ dist (D i) c)
    (hf : ∀ i j, i ≠ j → Icosa.centerSeparation s * M.d ≤ dist (D i) (D j)) : False := by
  obtain ⟨F,ofx,kx⟩ := M.frames x hc.1
  obtain ⟨p,_,_,eq⟩ := M.hub_frame hs hc ofx kx
  have ha : Axial (F c) := by
    rw [eq]
    simp [Axial,pairCenter,icoPole,PiLp.smul_apply]
  have h₀ (z : E) : dist (F z) 0 = dist z x := by simpa only [ofx] using F.dist_eq z x
  have h₁ : dist (F c) 0 = Icosa.circumradius * M.d := by
    rw [h₀,dist_comm,M.hub_radius hs hc]
  apply M.external_slice_impossible hs₁ hs₂ ha h₁ (fun i => F (D i))
  · intro i
    rw [h₀]
    exact hd i
  · intro i
    rw [F.dist_eq]
    exact he i
  · intro i j hne
    rw [F.dist_eq]
    exact hf i j hne

end Fivefold.Model
