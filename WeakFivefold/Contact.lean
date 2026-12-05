module

public import WeakFivefold.Icosa
public import WeakFivefold.Star
public import WeakFivefold.ColumnHeight

@[expose] public section

/-! The contact graph of a unit-sided shell and the extension of a two-edge
path by the affine pentagon identity. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

/-- The common hypothesis of Chapter B in the original metric scale. -/
def UnitSides : Prop := ∀ {p : E}, M.UnitSite p → ¬ Axial p → dist (turn p) p = M.d

theorem contact_height (hs : M.UnitSides) {p : E} (hp : M.UnitSite p) :
    M.d / 2 < |p 2| := by
  by_cases ap : Axial p
  · rw [← axial_norm ap,hp.2]
    linarith [M.positive]
  have hd := hs hp ap
  rw [dist_turn_eq_chord_mul_radius] at hd
  have hr : 0 ≤ ringRadius p := Real.sqrt_nonneg _
  have hch := mul_le_mul_of_nonneg_right ringChord_bounds.1.le hr
  rw [hd] at hch
  have r₁ : ringRadius p ≤ 86 / 100 * M.d := by linarith [M.positive]
  have hpos := M.positive
  apply (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mp
  rw [sq_abs]
  linarith only [M.unit_radius_identity hp,pow_le_pow_left₀ hr r₁ 2,sq_pos_of_pos hpos]

theorem contact_nonaxial (hs : M.UnitSides) {p q : E} (hp : M.UnitSite p)
    (hq : M.UnitSite q) (he : dist p q = M.d) : ¬ Axial p := by
  intro ap
  have hn : p ≠ 0 := dist_pos.mp (hp.2.symm ▸ M.positive)
  have eq := axial_bisector ap hn (hq.2.trans ((dist_comm q p).trans he).symm)
  have ht := M.contact_height hs hq
  rw [eq,abs_div,← axial_norm ap,hp.2,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  exact (lt_irrefl _ ht)

theorem contact_iff (hs : M.UnitSides) {p q : E} (hp : M.UnitSite p)
    (hq : M.UnitSite q) :
    dist q p = M.d ↔ ¬ Axial p ∧ (q = turn p ∨ q = (turn^[4]) p) := by
  constructor
  · intro hd
    have ap := M.contact_nonaxial hs hp hq ((dist_comm p q).trans hd)
    have aq := M.contact_nonaxial hs hq hp hd
    have u := hs hp ap
    have v := hs hq aq
    rw [dist_turn_eq_chord_mul_radius] at u v
    have r := mul_left_cancel₀ ringChord_pos.ne' (v.trans u.symm)
    have he : q 2 ^ 2 = p 2 ^ 2 := by
      have b := M.unit_radius_identity hq
      rw [r] at b
      linarith only [b,M.unit_radius_identity hp]
    have hz : q 2 = p 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
      · exact e
      · have d := dist_sq_xyz q p
        rw [hd,e] at d
        have t := pow_lt_pow_left₀ (M.contact_height hs hp) (half_pos M.positive).le (by decide : 2 ≠ 0)
        rw [sq_abs] at t
        linarith only [d,t,sq_nonneg (q 0 - p 0),sq_nonneg (q 1 - p 1)]
    have hr : 0 < ringRadius p := pos_of_mul_pos_right (u.symm ▸ M.positive) ringChord_pos.le
    exact ⟨ap,adjacent_choice hr hz r (hd.trans u.symm)⟩
  · rintro ⟨ap,rfl|rfl⟩
    · exact hs hp ap
    · rw [← turn_isometry.dist_eq]
      change dist ((turn^[5]) p) (turn p) = _
      rw [turn_iterate_five_apply,dist_comm]
      exact hs hp ap

theorem unit_sides_unpaired (hs : M.UnitSides) (p : E) : ¬ M.PairedSite p := by
  rintro ⟨hp,q,hq,e⟩
  obtain ⟨T,ht,hm⟩ := M.recenter hp.1
  have hu : M.UnitSite (T 0) := by
    refine ⟨hm 0 M.origin (by rw [dist_comm,hp.2]; exact M.visible),?_⟩
    simpa only [ht,dist_comm (0:E) p,hp.2] using T.dist_eq 0 p
  have hshort : dist (T q) 0 < M.d := by
    rw [← ht,T.dist_eq,dist_comm]; exact e.2.2.2
  have hmem := hm q hq.1 (by rw [dist_comm]; exact e.2.2.2.le.trans M.visible)
  have ha := M.short_axis _ hmem hshort
  have hn : T q ≠ 0 := fun e' => e.2.2.1 (T.injective (ht.trans e'.symm))
  have hb := axial_bisector ha hn (hu.2.trans
    (by rw [T.dist_eq,dist_comm,hq.2] : M.d = dist (T 0) (T q)))
  have hg := M.contact_height hs hu
  rw [hb,abs_div,← axial_norm ha,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hg
  linarith

theorem contact_rings (hs : M.UnitSides) :
    ∃ p q, M.UnitSite p ∧ ¬ Axial p ∧ M.UnitSite q ∧ ¬ Axial q ∧
      ∀ r, M.UnitSite r → ¬ Axial r → r ∈ pentagon p ∪ pentagon q := by
  obtain ⟨p,hp,ap,dp⟩ := M.witness
  have pu : M.UnitSite p := ⟨hp,dp⟩
  by_cases h : ∃ q, M.UnitSite q ∧ ¬ Axial q ∧ q ∉ pentagon p
  · obtain ⟨q,hq,aq,hd⟩ := h
    exact ⟨p,q,pu,ap,hq,aq,fun _ hr ar => M.unpaired_two_orbits pu hq ap aq
      (M.unit_sides_unpaired hs p) (M.unit_sides_unpaired hs q) hd hr ar⟩
  · exact ⟨p,p,pu,ap,pu,ap,fun r hr ar => Or.inl (by by_contra e; exact h ⟨r,hr,ar,e⟩)⟩

private theorem ring_across_axis {a q : E} (ha : Axial a)
    (hp : a ≠ 0) (hq : M.UnitSite q) (hc : M.d / 2 < |q 2|)
    (hd : dist a 0 ≤ M.d) (hsep : M.d ≤ dist q a) : a 2 * q 2 < 0 := by
  by_contra! h
  have ht := dist_pos.mpr hp
  have ht' := mul_lt_mul_of_pos_left hc ht
  rw [axial_norm ha,← abs_mul,abs_of_nonneg h] at ht'
  have hsq := pow_le_pow_left₀ M.positive.le hsep 2
  have hh : dist a 0 ^ 2 ≤ dist a 0 * M.d := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_left hd ht.le
  have gg : dist q a ^ 2 = M.d ^ 2 + dist a 0 ^ 2 - 2 * (a 2 * q 2) := by
    rw [← hq.2, dist_sq_xyz, dist_sq_xyz, dist_sq_xyz,ha.1,ha.2]
    simp only [PiLp.zero_apply]
    ring
  rw [axial_norm ha] at hh gg
  linarith only [gg,hh,ht',hsq]

theorem pole_opposite (hs : M.UnitSides) {a q : E} (ua : M.UnitSite a)
    (aa : Axial a) (uq : M.UnitSite q) (aq : ¬ Axial q) : a 2 * q 2 < 0 := by
  have hn : q ≠ a := fun e => aq (e.symm ▸ aa)
  exact M.ring_across_axis aa (dist_pos.mp (ua.2.symm ▸ M.positive)) uq
    (M.contact_height hs uq) ua.2.le (le_of_not_gt fun e =>
      M.unit_sides_unpaired hs q ⟨uq,a,ua,uq.1,ua.1,hn,e⟩)

theorem unique_pole (hs : M.UnitSides) {a b : E} (ua : M.UnitSite a)
    (aa : Axial a) (ub : M.UnitSite b) (ab : Axial b) : a = b := by
  obtain ⟨p,hp,ap,dp⟩ := M.witness
  have h₁ := M.pole_opposite hs ua aa ⟨hp,dp⟩ ap
  have h₂ := M.pole_opposite hs ub ab ⟨hp,dp⟩ ap
  have he : |a 2| = |b 2| := by rw [← axial_norm aa,← axial_norm ab,ua.2,ub.2]
  suffices a 2 = b 2 by
    apply dist_eq_zero.mp
    rw [axial_distance aa ab,this,sub_self,abs_zero]
  rcases abs_eq_abs.mp he with e|e
  · exact e
  · rw [e] at h₁
    linarith only [h₁,h₂]

theorem single_ring_across_axis (hs : M.UnitSides) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (aq : ¬ Axial q)
    {a : E} (ha : a 2 * p 2 < 0) (hb : a 2 * q 2 < 0) : q ∈ pentagon p := by
  by_contra hn
  have e := M.unpaired_opposite hp hq ap aq (M.unit_sides_unpaired hs p) hn
  rcases mul_neg_iff.mp ha with ⟨u,v⟩|⟨u,v⟩ <;>
    rcases mul_neg_iff.mp hb with ⟨s,t⟩|⟨s,t⟩ <;>
    first | exact (mul_nonneg t.le v.le).not_gt e |
      exact (mul_nonneg_of_nonpos_of_nonpos t.le v.le).not_gt e | linarith

theorem dimer_single_ring (hs : M.UnitSides) (h : M.Dimer) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (aq : ¬ Axial q) :
    q ∈ pentagon p := by
  obtain ⟨a,ha,_⟩ := (show ∃! a, M.Short a from h)
  have aux (z : E) (hz : M.UnitSite z) : a 2 * z 2 < 0 :=
    M.ring_across_axis (M.short_axis _ ha.1 ha.2.2) ha.2.1 hz (M.contact_height hs hz)
      ha.2.2.le (M.unit_partner_separation h ha hz)
  exact M.single_ring_across_axis hs hp hq ap aq (aux _ hp) (aux _ hq)

/-- The fourth vertex of the regular pentagon with consecutive vertices
a, b, c, expressed without choosing the orientation of its plane. -/
def pentNext (a b c : E) : E := a + (1 + 2 * cos72) • (c - b)

theorem pentNext_dist (a b c z : E) :
    dist z (pentNext a b c) ^ 2 = dist z a ^ 2 +
      (1 + 2 * cos72) * (dist z c ^ 2 - dist z b ^ 2 + dist a b ^ 2 - dist a c ^ 2) +
      (1 + 2 * cos72)^2 * dist b c ^ 2 := by
  simp only [pentNext, dist_sq_xyz, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem map_pentNext (F : E ≃ᵢ E) (a b c : E) :
    F (pentNext a b c) = pentNext (F a) (F b) (F c) := by
  apply dist_eq_zero.mp
  apply (sq_eq_sq₀ dist_nonneg le_rfl).mp
  rw [pentNext_dist]
  simp only [F.dist_eq]
  rw [← pentNext_dist,dist_self]

private theorem golden_poly : (1 + 2 * cos72)^2 = (1 + 2 * cos72) + 1 := by
  unfold cos72
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem pentNext_turn (p : E) :
    pentNext ((turn^[4]) p) p (turn p) = turn (turn p) := by
  change pentNext (turn (turn (turn (turn p)))) p (turn p) = _
  ext i
  fin_cases i
  · simp only [pentNext, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    change turn (turn (turn (turn p))) 0 + (1 + 2 * cos72) * (turn p 0 - p 0) = turn (turn p) 0
    rw [turn_four_apply_zero,turn_twice_apply_zero,turn_apply_zero,turnCosTwice,turnSinTwice]
    ring
  · simp only [pentNext, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    change turn (turn (turn (turn p))) 1 + (1 + 2 * cos72) * (turn p 1 - p 1) = turn (turn p) 1
    rw [turn_four_apply_one,turn_twice_apply_one,turn_apply_one,turnCosTwice,turnSinTwice]
    ring
  · simp only [pentNext, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    change p 2 + (1 + 2 * cos72) * (p 2 - p 2) = p 2
    ring

theorem pentNext_reverse (a b c : E) :
    pentNext b c (pentNext a b c) = pentNext c b a := by
  ext i
  simp only [pentNext, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  linarith only [congrArg (fun t : ℝ => t * (c i - b i)) golden_poly]

theorem pentNext_back (p : E) :
    pentNext (turn p) p ((turn^[4]) p) = turn (turn (turn p)) := by
  rw [← pentNext_reverse, pentNext_turn]
  have he := pentNext_turn (turn p)
  have hf : (turn^[4]) (turn p) = p := turn_iterate_five_apply p
  rwa [hf] at he

/-- The unit contact graph completes every two-edge path. In addition to
membership, the new vertex touches both the shell center and the last site. -/
theorem contact_extension (hs : M.UnitSides) {a b c : E}
    (ha : M.UnitSite a) (hb : M.UnitSite b) (hc : M.UnitSite c)
    (hab : dist a b = M.d) (hcb : dist c b = M.d) (hne : a ≠ c) :
    M.UnitSite (pentNext a b c) ∧ dist (pentNext a b c) c = M.d := by
  obtain ⟨ab,u⟩ := (M.contact_iff hs hb ha).mp hab
  obtain ⟨_,v⟩ := (M.contact_iff hs hb hc).mp hcb
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact (hne rfl).elim
  · rw [pentNext_back]
    refine ⟨M.unit_rotate hb 3,?_⟩
    have e := (turn_iterate_isometry 3).dist_eq b (turn b)
    rw [dist_comm b (turn b),hs hb ab] at e
    exact e
  · rw [pentNext_turn]
    exact ⟨M.unit_rotate hb 2,(turn_isometry.dist_eq (turn b) b).trans (hs hb ab)⟩
  · exact (hne rfl).elim

theorem contact_extension_at (hs : M.UnitSides) {y a b c : E}
    (hy : y ∈ M.X) (ha : a ∈ M.X) (hb : b ∈ M.X) (hc : c ∈ M.X)
    (day : dist a y = M.d) (dby : dist b y = M.d) (dcy : dist c y = M.d)
    (hab : dist a b = M.d) (hcb : dist c b = M.d) (hne : a ≠ c) :
    pentNext a b c ∈ M.X ∧ dist (pentNext a b c) y = M.d ∧ dist (pentNext a b c) c = M.d := by
  obtain ⟨F,hf,hk⟩ := M.frames y hy
  obtain ⟨hu,he⟩ := M.contact_extension hs
    ((M.realizes_unit hf hk a).mpr ⟨ha,day⟩)
    ((M.realizes_unit hf hk b).mpr ⟨hb,dby⟩)
    ((M.realizes_unit hf hk c).mpr ⟨hc,dcy⟩)
    ((F.dist_eq _ _).trans hab) ((F.dist_eq _ _).trans hcb) (F.injective.ne hne)
  rw [← map_pentNext] at hu he
  rw [F.dist_eq] at he
  obtain ⟨hm,hg⟩ := (M.realizes_unit hf hk _).mp hu
  exact ⟨hm,hg,he⟩

/-- Work in a fixed ambient frame even for vertices beyond the initial
closed cluster. Membership is always tested against the full set X. -/
def InFrame (F : E ≃ᵢ E) (p : E) : Prop := F.symm p ∈ M.X

theorem contact_frame (hs : M.UnitSides) {F : E ≃ᵢ E} {y a b c : E}
    (hy : M.InFrame F y) (ha : M.InFrame F a) (hb : M.InFrame F b) (hc : M.InFrame F c)
    (day : dist a y = M.d) (dby : dist b y = M.d) (dcy : dist c y = M.d)
    (hab : dist a b = M.d) (hcb : dist c b = M.d) (hne : a ≠ c) :
    M.InFrame F (pentNext a b c) ∧ dist (pentNext a b c) y = M.d ∧
      dist (pentNext a b c) c = M.d := by
  obtain ⟨hm,hn,he⟩ := M.contact_extension_at hs hy ha hb hc
    ((F.symm.dist_eq _ _).trans day) ((F.symm.dist_eq _ _).trans dby)
    ((F.symm.dist_eq _ _).trans dcy) ((F.symm.dist_eq _ _).trans hab)
    ((F.symm.dist_eq _ _).trans hcb) (F.symm.injective.ne hne)
  rw [← map_pentNext] at hm hn he
  rw [F.symm.dist_eq] at hn he
  exact ⟨hm,hn,he⟩

def icoPole (p : E) : E := WithLp.toLp 2 ![0,0,(3 + 2 * cos72) * p 2]

def icoUpper (p : E) : E := icoPole p - (turn^[3]) p

theorem icoPole_turn (p : E) : icoPole (turn p) = icoPole p := rfl

theorem icoPole_iterate (p : E) (n : ℕ) : icoPole ((turn^[n]) p) = icoPole p := by
  unfold icoPole
  rw [turn_iterate_third]

theorem icoUpper_step (p : E) :
    pentNext ((turn^[4]) p) 0 (turn p) = icoUpper p := by
  have h₃ : (turn^[3]) p = pentNext (turn p) p ((turn^[4]) p) := (pentNext_back p).symm
  rw [icoUpper,h₃]
  have e₀ : (turn^[4]) p 0 = cos72 * p 0 + sin72 * p 1 := turn_four_apply_zero p
  have e₁ : (turn^[4]) p 1 = -sin72 * p 0 + cos72 * p 1 := turn_four_apply_one p
  ext i
  simp only [pentNext,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,PiLp.zero_apply,smul_eq_mul]
  fin_cases i
  · change (turn^[4]) p 0 + (1 + 2 * cos72) * (turn p 0 - 0) =
      0 - (turn p 0 + (1 + 2 * cos72) * ((turn^[4]) p 0 - p 0))
    rw [e₀,turn_apply_zero]
    linarith only [congrArg (fun t : ℝ => t * p 0) golden_poly]
  · change (turn^[4]) p 1 + (1 + 2 * cos72) * (turn p 1 - 0) =
      0 - (turn p 1 + (1 + 2 * cos72) * ((turn^[4]) p 1 - p 1))
    rw [e₁,turn_apply_one]
    linarith only [congrArg (fun t : ℝ => t * p 1) golden_poly]
  · change p 2 + (1 + 2 * cos72) * (p 2 - 0) =
      (3 + 2 * cos72) * p 2 - (p 2 + (1 + 2 * cos72) * (p 2 - p 2))
    ring

theorem icoPole_step (p : E) : pentNext p (turn p) (icoUpper (turn p)) = icoPole p := by
  rw [icoUpper,icoPole_turn]
  have e₀ : (turn^[3]) (turn p) 0 = cos72 * p 0 + sin72 * p 1 := turn_four_apply_zero p
  have e₁ : (turn^[3]) (turn p) 1 = -sin72 * p 0 + cos72 * p 1 := turn_four_apply_one p
  ext i
  simp only [pentNext,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  fin_cases i
  · change p 0 + (1 + 2 * cos72) * (0 - (turn^[3]) (turn p) 0 - turn p 0) = 0
    rw [e₀,turn_apply_zero]
    linarith only [congrArg (fun t : ℝ => t * p 0) golden_poly]
  · change p 1 + (1 + 2 * cos72) * (0 - (turn^[3]) (turn p) 1 - turn p 1) = 0
    rw [e₁,turn_apply_one]
    linarith only [congrArg (fun t : ℝ => t * p 1) golden_poly]
  · change p 2 + (1 + 2 * cos72) * ((3 + 2 * cos72) * p 2 - p 2 - p 2) =
      (3 + 2 * cos72) * p 2
    linarith only [congrArg (fun t : ℝ => t * p 2) golden_poly]

theorem upper_contact (hs : M.UnitSides) {F : E ≃ᵢ E}
    (hF : ∀ z ∈ M.K, M.InFrame F z) {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p) :
    M.InFrame F (icoUpper p) ∧ dist (icoUpper p) p = M.d ∧
      dist (icoUpper p) (turn p) = M.d := by
  have he : (turn^[4]) p ≠ turn p := by
    intro e
    have h := turn_orbit_injective ap (a₁ := (4:Fin 5)) (a₂ := (1:Fin 5)) e
    exact (by decide : (4:Fin 5) ≠ 1) h
  rw [← icoUpper_step]
  exact M.contact_frame hs (hF p hp.1) (hF _ (M.iterate_turn_mem hp.1 4))
    (hF _ M.origin) (hF _ (M.rotate hp.1))
    ((M.contact_iff hs hp (M.unit_rotate hp 4)).mpr ⟨ap,Or.inr rfl⟩)
    ((dist_comm 0 p).trans hp.2) (hs hp ap) (M.unit_rotate hp 4).2 (M.unit_rotate hp 1).2 he

theorem pole_contact (hs : M.UnitSides) {F : E ≃ᵢ E}
    (hF : ∀ z ∈ M.K, M.InFrame F z) {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p) :
    M.InFrame F (icoPole p) ∧ dist (icoPole p) (icoUpper p) = M.d := by
  have aq : ¬ Axial (turn p) := by
    intro a
    have u := ringRadius_turn p
    rw [show ringRadius (turn p) = 0 by simp [ringRadius,ringRadiusSq,a.1,a.2]] at u
    have d := hs hp ap
    rw [dist_turn_eq_chord_mul_radius,← u,mul_zero] at d
    exact M.positive.ne d
  obtain ⟨ha,da,ea⟩ := M.upper_contact hs hF hp ap
  obtain ⟨hb,db,_⟩ := M.upper_contact hs hF (M.unit_rotate hp 1) aq
  have hab : dist (icoUpper (turn p)) (icoUpper p) = M.d := by
    rw [icoUpper,icoUpper,icoPole_turn,dist_sub_left, (turn_iterate_isometry 3).dist_eq]
    exact hs hp ap
  have hn : p ≠ icoUpper (turn p) := by
    intro e
    have ez := congrArg (fun t : E => t 2) e
    change p 2 = (3 + 2 * cos72) * p 2 - p 2 at ez
    have u := M.contact_height hs hp
    have v := abs_pos.mp (lt_trans (half_pos M.positive) u)
    apply (mul_ne_zero (by linarith [cos72_pos] : 1 + 2 * cos72 ≠ 0) v)
    linarith only [ez]
  have hr := M.contact_frame hs ha (hF _ hp.1) (hF _ (M.rotate hp.1)) hb
    ((dist_comm _ _).trans da) ((dist_comm _ _).trans ea) hab
    ((dist_comm _ _).trans (hs hp ap)) db hn
  rw [Function.iterate_one,icoPole_step] at hr
  exact ⟨hr.1,hr.2.1⟩

/-- The two antipodal six-point caps, in a frame taking the lower pole to zero. -/
def icoVertices (p : E) : Set E :=
  insert 0 (pentagon p) ∪ (fun q => icoPole p - q) '' insert 0 (pentagon p)

theorem contact_iterate_off (hs : M.UnitSides) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) (j : ℕ) : ¬ Axial ((turn^[j]) p) := by
  intro a
  have r := ringRadius_iterate_turn p j
  rw [show ringRadius ((turn^[j]) p) = 0 by simp [ringRadius,ringRadiusSq,a.1,a.2]] at r
  have e := hs hp ap
  rw [dist_turn_eq_chord_mul_radius,← r,mul_zero] at e
  exact M.positive.ne e

theorem icoVertices_mem (hs : M.UnitSides) {F : E ≃ᵢ E}
    (hF : ∀ z ∈ M.K, M.InFrame F z) {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p)
    {v : E} (hv : v ∈ icoVertices p) : M.InFrame F v := by
  rcases hv with (rfl|⟨j,rfl⟩)|⟨q,(rfl|⟨j,rfl⟩),rfl⟩
  · exact hF _ M.origin
  · exact hF _ (M.iterate_turn_mem hp.1 j.val)
  · change M.InFrame F (icoPole p - 0)
    rw [sub_zero]
    exact (M.pole_contact hs hF hp ap).1
  · have he := (M.upper_contact hs hF (M.unit_rotate hp (2+j.val))
      (M.contact_iterate_off hs hp ap (2+j.val))).1
    rw [icoUpper,icoPole_iterate,Function.iterate_add_apply turn 2 j.val,
      ← Function.iterate_add_apply turn 3 2,show 3+2 = 5 by rfl,turn_iterate_five_apply] at he
    exact he

theorem contact_height_sq (hs : M.UnitSides) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) : (3 + 2 * cos72) * p 2 ^ 2 = M.d ^ 2 := by
  have h := dist_turn_sq p
  rw [hs hp ap,← ringRadius_sq] at h
  have g := M.unit_radius_identity hp
  linarith only [congrArg (fun x : ℝ => x * (3 + 2 * cos72)) g,
    congrArg (fun x : ℝ => x * (2 + 2 * cos72)) h,
    congrArg (fun x : ℝ => x * ringRadius p ^ 2) golden_poly]

theorem icoVertices_card (hs : M.UnitSides) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) : (icoVertices p).ncard = 12 := by
  let A : Set E := insert 0 (pentagon p)
  have hf : A.Finite := (Set.finite_range _).insert _
  have ht : p 2 ≠ 0 := abs_pos.mp (lt_trans (half_pos M.positive) (M.contact_height hs hp))
  have nz : (0:E) ∉ pentagon p := by
    rintro ⟨i,hi⟩
    change (turn^[i.val]) p = 0 at hi
    apply ht
    rw [← turn_iterate_third p i.val,hi]
    rfl
  have hc : A.ncard = 6 := by
    rw [show A = insert 0 (pentagon p) from rfl, Set.ncard_insert_of_notMem nz (Set.finite_range _),
      pentagon_card ap]
  have hz (x : E) (hx : x ∈ A) : x 2 * p 2 ≤ p 2 ^ 2 := by
    rcases hx with rfl|⟨i,rfl⟩
    · simp [sq_nonneg]
    · change ((turn^[i.val]) p) 2 * p 2 ≤ _
      rw [turn_iterate_third,pow_two]
  have hd : Disjoint A ((fun q => icoPole p - q) '' A) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y,hy,rfl⟩
    have h := hz _ hx
    change ((3 + 2 * cos72) * p 2 - y 2) * p 2 ≤ p 2 ^ 2 at h
    linarith only [h,hz _ hy,sq_pos_of_ne_zero ht,mul_nonneg cos72_pos.le (sq_nonneg (p 2))]
  have hi : Function.Injective (fun q => icoPole p - q) := fun _ _ e => sub_right_inj.mp e
  rw [icoVertices,Set.ncard_union_eq hd hf (hf.image _), Set.ncard_image_of_injective _ hi,hc]

theorem icoPole_sq (hs : M.UnitSides) {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p) :
    dist (0:E) (icoPole p) ^ 2 = 4 * (Icosa.circumradius * M.d) ^ 2 := by
  rw [dist_comm,axial_norm (show Axial (icoPole p) from ⟨rfl,rfl⟩),sq_abs]
  change ((3 + 2 * cos72) * p 2) ^ 2 = _
  have eq : 4 * Icosa.circumradius ^ 2 = 3 + 2 * cos72 := by
    rw [Icosa.circumradius_sq]
    unfold cos72
    ring
  rw [mul_pow,mul_pow,← mul_assoc,eq,← M.contact_height_sq hs hp ap]
  ring

theorem icoVertices_radius (hs : M.UnitSides) {p : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) {v : E} (hv : v ∈ icoVertices p) :
    dist v (pairCenter 0 (icoPole p)) = Icosa.circumradius * M.d := by
  have hd := M.icoPole_sq hs hp ap
  have hcap (q : E) (hq : q ∈ insert 0 (pentagon p)) :
      dist q 0 ^ 2 + dist q (icoPole p) ^ 2 = dist (0:E) (icoPole p) ^ 2 := by
    rcases hq with rfl|⟨i,rfl⟩
    · simp
    · have he (a : E) (ha : dist a 0 = M.d) (hz : a 2 = p 2) :
          dist a 0 ^ 2 + dist a (icoPole p) ^ 2 = dist (0:E) (icoPole p) ^ 2 := by
        have hg := congrArg (fun t : ℝ => t^2) ha
        have h₀ : icoPole p 0 = 0 := rfl
        have h₁ : icoPole p 1 = 0 := rfl
        have h₂ : icoPole p 2 = (3 + 2 * cos72) * p 2 := rfl
        simp only [dist_sq_xyz,h₀,h₁,h₂,PiLp.zero_apply,hz] at hg ⊢
        linarith only [hg,M.contact_height_sq hs hp ap]
      exact he _ (M.unit_rotate hp i.val).2 (turn_iterate_third p i.val)
  have hsum : dist v 0 ^ 2 + dist v (icoPole p) ^ 2 = dist (0:E) (icoPole p) ^ 2 := by
    rcases hv with h|⟨q,hq,rfl⟩
    · exact hcap _ h
    · change dist (icoPole p - q) 0 ^ 2 + dist (icoPole p - q) (icoPole p) ^ 2 = _
      have h := hcap q hq
      simp only [dist_sq_xyz, PiLp.sub_apply,PiLp.zero_apply] at h ⊢
      linarith only [h]
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg Icosa.circumradius_pos.le M.positive.le)).mp
  linarith only [hd,hsum,center_sq 0 (icoPole p) v]

/-- The unscaled twelve-point configuration is actually present in X.
The initial frame need not contain its upper cap in the original cluster. -/
theorem icosahedron_at (hs : M.UnitSides) {x : E} {F : E ≃ᵢ E}
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p) :
    (F.symm '' icoVertices p).ncard = 12 ∧ F.symm '' icoVertices p ⊆ M.X ∧
      ∀ v ∈ F.symm '' icoVertices p,
        dist v (F.symm (pairCenter 0 (icoPole p))) = Icosa.circumradius * M.d := by
  refine ⟨?_,?_,?_⟩
  · rw [Set.ncard_image_of_injective _ F.symm.injective,M.icoVertices_card hs hp ap]
  · rintro _ ⟨v,hv,rfl⟩
    have hF (z : E) (hz : z ∈ M.K) : M.InFrame F z := by
      rw [← hk] at hz
      obtain ⟨w,hw,rfl⟩ := hz
      unfold InFrame
      rw [F.symm_apply_apply]
      exact hw.1
    exact M.icoVertices_mem hs hF hp ap hv
  · rintro _ ⟨v,hv,rfl⟩
    rw [F.symm.dist_eq,M.icoVertices_radius hs hp ap hv]

def icoCenter (F : E ≃ᵢ E) (p : E) := F.symm (pairCenter 0 (icoPole p))

def icoSet (F : E ≃ᵢ E) (p : E) := F.symm '' icoVertices p

end Fivefold.Model
