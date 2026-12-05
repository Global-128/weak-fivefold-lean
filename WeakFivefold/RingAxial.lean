module

public import WeakFivefold.Cover
public import WeakFivefold.Dimer

@[expose] public section

/-! Incidences of the unit shell with a second sphere in the case with no
short neighbors.  Two signs suffice to distinguish points without poles. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

def MaxUnit (p : E) : Prop := M.UnitSite p ∧ ¬ Axial p ∧
  ∀ q, M.UnitSite q → ringRadius q ≤ ringRadius p

theorem maxUnit_exists : ∃ p, M.MaxUnit p := by
  obtain ⟨p, hp, ap, dp⟩ := M.witness
  have hf : {q | M.UnitSite q ∧ ¬ Axial q}.Finite := M.finite.subset fun _ h => h.1.1
  obtain ⟨z,hz,hm⟩ := Set.exists_max_image _ ringRadius hf ⟨p,⟨hp,dp⟩,ap⟩
  refine ⟨z,hz.1,hz.2,fun q hq => ?_⟩
  by_cases ha : Axial q
  · have h : ringRadius q = 0 := by simp [ringRadius,ringRadiusSq,ha.1,ha.2]
    rw [h]; exact Real.sqrt_nonneg _
  · exact hm _ ⟨hq,ha⟩

theorem noShort_model_sep (h : M.NoShort) {p q : E} (hp : p ∈ M.K)
    (hq : q ∈ M.K) (hne : p ≠ q) : M.d ≤ dist p q := by
  by_contra! hd
  obtain ⟨T, ht, hm⟩ := M.recenter hq
  exact h (T p) ⟨hm _ hp (hd.le.trans M.visible),
    fun e => hne (T.injective (e.trans ht.symm)), by rw [← ht,T.dist_eq]; exact hd⟩

theorem noShort_azimuth (h : M.NoShort) {p q : E} (hp : M.UnitSite p)
    (hq : q ∈ M.K) (hne : dist q 0 ≠ M.d) :
    cos36 * ringRadius p * ringRadius q + p 2 * q 2 ≤ dist q 0 ^ 2 / 2 := by
  obtain ⟨i,hg⟩ := exists_turn_horizontal_dot_ge p q
  let z := (turn^[i.val]) p
  have hz : M.UnitSite z := M.unit_rotate hp i.val
  have he : z ≠ q := fun e => hne (e ▸ hz.2)
  have hs := pow_le_pow_left₀ M.positive.le (M.noShort_model_sep h hz.1 hq he) 2
  have ht : z 2 = p 2 := turn_iterate_third _ _
  have hdot : cos36 * ringRadius p * ringRadius q ≤ z 0 * q 0 + z 1 * q 1 := hg
  have hu := dist_sq_xyz z 0
  rw [hz.2] at hu
  rw [dist_sq_xyz] at hs ⊢
  simp only [PiLp.zero_apply, sub_zero] at hu ⊢
  rw [ht] at hs hu
  linarith only [hdot,hs,hu]

private def signBit (a : ℝ) : Bool := decide (0 ≤ a)

private theorem sameSign {a b : ℝ} (h : signBit a = signBit b) : 0 ≤ a*b := by
  have he : 0 ≤ a ↔ 0 ≤ b := by simpa [signBit] using h
  by_cases ha : 0 ≤ a
  · exact mul_nonneg ha (he.mp ha)
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) (le_of_not_ge (mt he.mpr ha))

private theorem signSq {a b : ℝ} (h : signBit a = signBit b) (he : a^2 = b^2) :
    a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
  · exact e
  · have hs := sameSign h
    rw [e] at hs ⊢
    nlinarith [sq_nonneg b]

private theorem equal_at_height {p x y : E} (hp : ¬ Axial p) (h₁ : dist x 0 = dist y 0)
    (h₂ : dist x p = dist y p) (h₃ : x 2 = y 2)
    (hs : signBit (horizontalDet p x) = signBit (horizontalDet p y)) : x = y := by
  have hh := congrArg (fun t : ℝ => t^2) h₁
  have hk := congrArg (fun t : ℝ => t^2) h₂
  rw [dist_sq_xyz,dist_sq_xyz,h₃] at hh hk
  simp only [PiLp.zero_apply,sub_zero] at hh
  have hd : horizontalDot p x = horizontalDot p y := by unfold horizontalDot; linarith
  have ha := horizontal_lagrange p x
  have hb := horizontal_lagrange p y
  rw [hd, mul_pow,ringRadius_sq x] at ha
  rw [mul_pow,ringRadius_sq y] at hb
  have he : ringRadiusSq x = ringRadiusSq y := by unfold ringRadiusSq; linarith
  rw [he] at ha
  have ht := signSq hs (by linarith only [ha,hb])
  have hn : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
    intro heq
    exact hp ⟨by nlinarith [sq_nonneg (p 1)], by nlinarith [sq_nonneg (p 0)]⟩
  unfold horizontalDot at hd
  unfold horizontalDet at ht
  ext i
  fin_cases i
  · change x 0 = y 0
    apply mul_left_cancel₀ hn
    linarith only [congrArg (fun t => p 0 * t) hd, congrArg (fun t => p 1 * t) ht]
  · change x 1 = y 1
    apply mul_left_cancel₀ hn
    linarith only [congrArg (fun t => p 1 * t) hd, congrArg (fun t => p 0 * t) ht]
  · exact h₃

private theorem not_four_codes (f : Fin 5 → Bool × Bool) : ¬ Function.Injective f := by
  intro hi
  have he := Fintype.card_le_of_injective f hi
  simp at he

theorem five_force_pole (h : M.NoShort) {p : E} (hp : ¬ Axial p)
    (z : Fin 5 → E) (hz : ∀ i, M.UnitSite (z i)) (hi : Function.Injective z)
    (he : ∀ i j, dist (z i) p = dist (z j) p) : ∃ i, Axial (z i) := by
  by_contra! hn
  apply not_four_codes (fun i => (signBit (z i 2),signBit (horizontalDet p (z i))))
  intro i j hij
  have h₁ : signBit (z i 2) = signBit (z j 2) := congrArg Prod.fst hij
  have h₂ : signBit (horizontalDet p (z i)) = signBit (horizontalDet p (z j)) :=
    congrArg Prod.snd hij
  obtain ⟨k,hk⟩ := M.same_hemisphere_same_orbit_of_noShort h
    (hz i).1 (hz j).1 (hn i) (hn j) (hz i).2 (hz j).2 (sameSign h₁)
  apply hi
  apply equal_at_height hp ((hz i).2.trans (hz j).2.symm) (he i j) _ h₂
  rw [← hk, turn_iterate_third]

theorem five_force_two_rings {p : E} (hp : ¬ Axial p)
    (z : Fin 5 → E) (hz : ∀ i, M.UnitSite (z i)) (hi : Function.Injective z)
    (he : ∀ i j, dist (z i) p = dist (z j) p) :
    ∃ i j, ¬ Axial (z i) ∧ ¬ Axial (z j) ∧ z i 2 ≠ z j 2 := by
  classical
  by_contra! hn
  let code : Fin 5 → Bool × Bool := fun i =>
    (decide (Axial (z i)), if Axial (z i) then signBit (z i 2) else signBit (horizontalDet p (z i)))
  apply not_four_codes code
  intro i j hij
  have h₁ : Axial (z i) ↔ Axial (z j) := by simpa [code] using congrArg Prod.fst hij
  have h₂ := congrArg Prod.snd hij
  apply hi
  by_cases a : Axial (z i)
  · have b := h₁.mp a
    have hs : signBit (z i 2) = signBit (z j 2) := by simpa [code,a,b] using h₂
    have ha := (hz i).2.trans (hz j).2.symm
    rw [axial_norm a,axial_norm b] at ha
    have hsq := congrArg (fun t : ℝ => t^2) ha
    dsimp only at hsq
    rw [sq_abs,sq_abs] at hsq
    apply dist_eq_zero.mp
    rw [axial_distance a b, signSq hs hsq, sub_self,abs_zero]
  · have b := mt h₁.mpr a
    apply equal_at_height hp ((hz i).2.trans (hz j).2.symm) (he i j) (hn i j a b)
    simpa [code,a,b] using h₂

/-- A change of centered charts in both directions on the overlap. -/
def Joint (p : E) (T : E ≃ᵢ E) : Prop :=
  T p = 0 ∧
  (∀ z ∈ M.K, dist z p ≤ 2 * coveringRadius M.X → T z ∈ M.K) ∧
  (∀ z ∈ M.K, dist z (T 0) ≤ 2 * coveringRadius M.X → T.symm z ∈ M.K)

theorem joint_exists {p : E} (hp : p ∈ M.K) : ∃ T, M.Joint p T := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  rw [← hk] at hp
  obtain ⟨y,hy,rfl⟩ := hp
  obtain ⟨G,hg,hl⟩ := M.frames y hy.1
  refine ⟨F.symm.trans G, by simp [hg], ?_, ?_⟩
  · intro z hz hd
    rw [← hk] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    rw [F.dist_eq] at hd
    rw [IsometryEquiv.trans_apply, F.symm_apply_apply,← hl]
    exact ⟨u,⟨hu.1,hd⟩,rfl⟩
  · intro z hz hd
    rw [← hl] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    have h0 : (F.symm.trans G) 0 = G x := by rw [← hf]; simp
    rw [h0,G.dist_eq] at hd
    change F (G.symm (G u)) ∈ M.K
    rw [G.symm_apply_apply,← hk]
    exact ⟨u,⟨hu.1,hd⟩,rfl⟩

private theorem not_collinear_shell {a b d : ℝ} (hd : 0 < d)
    (ha : d ≤ a) (ha' : a < 2*d) (hb : d ≤ b) (hb' : b < 2*d)
    {p q : E} (hp : Axial p) (hq : Axial q) (hu : dist p 0 = a)
    (hv : dist q 0 = b) (hw : dist p q = d) : False := by
  have hor := three_on_line (p 2) (q 2)
  rw [← axial_distance hp hq, ← axial_norm hp, ← axial_norm hq, hu,hv,hw] at hor
  rcases hor with he|he|he <;> linarith

theorem axial_image_orbit {p q : E} {T : E ≃ᵢ E}
    (ht : M.Joint p T) (ha : Axial (T 0)) (hq : M.UnitSite q)
    (hp : M.d ≤ dist p 0) (hp' : dist p 0 < 2 * M.d)
    (he : M.d ≤ dist q p) (he' : dist q p < 2 * M.d)
    (hv : dist q p ≤ 2 * coveringRadius M.X) :
    ∃ z : Fin 5 → E, (∀ i, M.UnitSite (z i)) ∧ Function.Injective z ∧
      (∀ i, dist (z i) p = dist q p) ∧
      (∀ i, T (z i) = (turn^[i.val]) (T q)) := by
  have tq := ht.2.1 q hq.1 hv
  have fn : turn (T 0) = T 0 := by
    ext i
    fin_cases i
    · simp [turn_apply_zero,ha.1,ha.2]
    · simp [turn_apply_one,ha.1,ha.2]
    · rfl
  have n : ¬ Axial (T q) := by
    intro ax
    apply not_collinear_shell M.positive hp hp' he he' ha ax
    · simpa only [ht.1,dist_comm (0:E) p] using T.dist_eq 0 p
    · simpa only [ht.1] using T.dist_eq q p
    · rw [T.dist_eq,dist_comm,hq.2]
  let z := fun i : Fin 5 => T.symm ((turn^[i.val]) (T q))
  have hz (i : Fin 5) : T (z i) = (turn^[i.val]) (T q) := T.apply_symm_apply _
  refine ⟨z,?_,?_,?_,hz⟩
  · intro i
    have h₁ : dist ((turn^[i.val]) (T q)) (T 0) = M.d := by
      have step := (turn_iterate_isometry i.val).dist_eq (T q) (T 0)
      rwa [Function.iterate_fixed fn i.val,T.dist_eq,hq.2] at step
    exact ⟨ht.2.2 _ (M.iterate_turn_mem tq _) (h₁.le.trans M.visible),
      by rw [← T.dist_eq (z i) 0,hz,h₁]⟩
  · intro i j hij
    apply turn_orbit_injective n
    exact (hz i).symm.trans ((congrArg T hij).trans (hz j))
  · intro i
    rw [← T.dist_eq (z i) p,← T.dist_eq q p,hz,ht.1]
    have step := (turn_iterate_isometry i.val).dist_eq (T q) 0
    rwa [Function.iterate_fixed turn_zero i.val] at step

theorem radius_floor_085 {q : E} (hq : q ∈ M.K) (ha : ¬ Axial q) :
    85 / 100 * M.d < ringRadius q := by
  apply lt_of_lt_of_le _ (M.ring_radius_ge hq ha)
  rw [lt_div_iff₀ ringChord_pos]
  linarith only [mul_lt_mul_of_pos_right ringChord_bounds.2 M.positive,M.positive]

private theorem pole_side_upper {p u : E} (hp : M.UnitSite p) (hu : M.UnitSite u)
    (ha : Axial u) (he : dist u p = dist (turn p) p)
    (hl : M.d ≤ dist (turn p) p) : dist (turn p) p ^ 2 < 112 / 100 * M.d ^ 2 := by
  let s := dist (turn p) p
  have hpu : 2 * (p 2 * u 2) = 2 * M.d ^ 2 - s ^ 2 := by
    have hi := dist_sq_xyz u p
    have hj := dist_sq_xyz p 0
    have hk := dist_sq_xyz u 0
    rw [he,ha.1,ha.2] at hi
    rw [hp.2] at hj
    rw [hu.2,ha.1,ha.2] at hk
    simp only [PiLp.zero_apply,sub_zero] at hk hj
    dsimp [s]; linarith
  have hs : s ^ 2 = ringChord ^ 2 * ringRadius p ^ 2 := by
    dsimp [s]; rw [dist_turn_eq_chord_mul_radius,mul_pow]
  have hv : u 2 ^ 2 = M.d ^ 2 := by rw [← hu.2, axial_norm ha,sq_abs]
  have hw : p 2 ^ 2 = M.d ^ 2 - ringRadius p ^ 2 := by
    rw [← hp.2,radial_pythagoras]; ring
  have heq : 4 * M.d ^ 2 * ringRadius p ^ 2 = 4*M.d^2*s^2 - s^4 := by
    have sq := congrArg (fun t : ℝ => t^2) hpu
    change (2 * (p 2 * u 2))^2 = (2*M.d^2 - s^2)^2 at sq
    rw [mul_pow,mul_pow,hv,hw] at sq
    linarith only [sq]
  have hsp : 0 < s := M.positive.trans_le hl
  have hid : s^2 * ringChord^2 = 4 * M.d^2 * (ringChord^2 - 1) := by
    apply mul_left_cancel₀ (sq_pos_of_pos hsp).ne'
    linarith only [congrArg (fun t => ringChord^2*t) heq,congrArg (fun t => 4*M.d^2*t) hs]
  have hc : ringChord ^ 2 < 1384 / 1000 := by
    linarith only [pow_le_pow_left₀ ringChord_pos.le ringChord_bounds.2.le 2]
  change s ^ 2 < _
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ringChord)
  linarith only [hid, mul_lt_mul_of_pos_right hc (sq_pos_of_pos M.positive),sq_pos_of_pos M.positive]

theorem noShort_reverse_off_axis (h : M.NoShort) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) {T : E ≃ᵢ E} (ht : M.Joint p T)
    (hl : M.d < dist (turn p) p) : ¬ Axial (T 0) := by
  intro ha
  have hq : M.UnitSite (turn p) := M.unit_rotate hp 1
  have hm := M.noShort_ring_visible h hp.2
  have hus : dist (turn p) p < 2*M.d := by
    rw [dist_turn_eq_chord_mul_radius]
    have hr := ringRadius_le_distance p
    rw [hp.2] at hr
    linarith only [mul_le_mul_of_nonneg_left hr ringChord_pos.le,
      mul_lt_mul_of_pos_right ringChord_bounds.2 M.positive,M.positive]
  have hb : dist p 0 < 2*M.d := by rw [hp.2]; linarith [M.positive]
  obtain ⟨z,hz,hi,he,_⟩ := M.axial_image_orbit ht ha hq hp.2.ge hb hl.le hus hm
  have he' (i j) : dist (z i) p = dist (z j) p := (he i).trans (he j).symm
  obtain ⟨i,ai⟩ := M.five_force_pole h ap z hz hi he'
  have hu := M.pole_side_upper hp (hz i) ai (he i) hl.le
  obtain ⟨j,k,aj,ak,hjk⟩ := M.five_force_two_rings ap z hz hi he'
  have hn : z j 2 * z k 2 < 0 := by
    by_contra! hpos
    obtain ⟨l,el⟩ := M.same_hemisphere_same_orbit_of_noShort h
      (hz j).1 (hz k).1 aj ak (hz j).2 (hz k).2 hpos
    apply hjk
    rw [← el, turn_iterate_third]
  let w := T (turn p)
  have hw : w ∈ M.K := ht.2.1 _ hq.1 hm
  have dw : dist w 0 = dist (turn p) p := by simpa only [ht.1] using T.dist_eq (turn p) p
  have aw : ¬ Axial w := by
    intro ax
    apply not_collinear_shell M.positive hp.2.ge hb hl.le hus ha ax
    · simpa only [ht.1,dist_comm (0:E) p] using T.dist_eq 0 p
    · exact dw
    · change dist (T 0) (T (turn p)) = _
      rw [T.dist_eq,dist_comm,hq.2]
  have same : ∃ r, M.UnitSite r ∧ ¬ Axial r ∧ 0 ≤ r 2 * w 2 := by
    rcases mul_neg_iff.mp hn with ⟨a,b⟩|⟨a,b⟩ <;> rcases le_total 0 (w 2) with c|c
    · exact ⟨z j,hz j,aj,mul_nonneg a.le c⟩
    · exact ⟨z k,hz k,ak,mul_nonneg_of_nonpos_of_nonpos b.le c⟩
    · exact ⟨z k,hz k,ak,mul_nonneg b.le c⟩
    · exact ⟨z j,hz j,aj,mul_nonneg_of_nonpos_of_nonpos a.le c⟩
  obtain ⟨r,hr,ar,hs⟩ := same
  have hdot := M.noShort_azimuth h hr hw (dw.trans_gt hl).ne'
  rw [dw] at hdot
  have hd := M.positive
  have h1 := M.radius_floor_085 hr.1 ar
  have h2 := M.radius_floor_085 hw aw
  have hm' := mul_le_mul (mul_le_mul cos36_lower h1.le (by positivity) cos36_pos.le)
    h2.le (by positivity) (mul_nonneg cos36_pos.le (Real.sqrt_nonneg _))
  linarith only [hm',hs,hdot,hu,sq_pos_of_pos hd]

end Fivefold.Model
