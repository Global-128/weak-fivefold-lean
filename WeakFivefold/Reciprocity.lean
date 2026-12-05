module

public import WeakFivefold.ReciprocalOrbit

@[expose] public section

/-! Reverse unit contacts in the isolated dimer case. The normalized
latitude of the exceptional ring is forced by the axial pole. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

def poleRatio : ℝ := (4 * cos72 + 1) / 5

theorem pole_ratio_identities :
    (1 - cos72) * poleRatio = cos72 ∧ poleRatio ^ 2 = 1 / 5 ∧
    2 / 5 < poleRatio ∧ poleRatio < 1 / 2 := by
  have hc := turnCosTwice_eq
  unfold turnCosTwice at hc
  have he : poleRatio ^ 2 = 1 / 5 := by unfold poleRatio; linarith
  have hp : 0 < poleRatio := by unfold poleRatio; have := cos72_pos; positivity
  refine ⟨?_,he,?_,?_⟩
  · unfold poleRatio; linarith
  · nlinarith
  · nlinarith

private theorem axial_dist_expand {a : E} (ha : Axial a) (z : E) :
    dist z a ^ 2 = dist z 0 ^ 2 + a 2 ^ 2 - 2 * z 2 * a 2 := by
  rw [dist_sq_xyz, dist_sq_xyz, ha.1, ha.2]
  simp only [PiLp.zero_apply]
  ring

private theorem axial_unit_sq {a : E} (ha : Axial a) (hu : M.UnitSite a) :
    a 2 ^ 2 = M.d ^ 2 := by rw [← hu.2, axial_norm ha, sq_abs]

theorem pole_latitude {p a : E} (hp : M.UnitSite p) (ha : Axial a)
    (hu : M.UnitSite a) (hd : dist p a = dist (turn p) p) (np : ¬ Axial p) :
    p 2 = poleRatio * a 2 := by
  have h₁ := M.axial_unit_sq ha hu
  have h₂ := radial_pythagoras p
  rw [hp.2] at h₂
  have h₃ := axial_dist_expand ha p
  rw [hp.2, hd, dist_turn_sq, ← ringRadius_sq] at h₃
  have hn : a 2 - p 2 ≠ 0 := by
    intro he
    have hs := lt_of_lt_of_le (div_pos M.positive ringChord_pos) (M.ring_radius_ge hp.1 np)
    rw [sub_eq_zero.mp he] at h₁
    linarith only [h₁,h₂,sq_pos_of_pos hs]
  have zero : (a 2 - p 2) * (cos72 * a 2 - (1 - cos72) * p 2) = 0 := by
    linarith only [h₁,h₂,h₃,congrArg (fun z => cos72 * z) h₁,congrArg (fun z => cos72 * z) h₂]
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hn)
  apply mul_left_cancel₀ (sub_pos.mpr cos72_lt_one).ne'
  rw [← eq, ← mul_assoc, pole_ratio_identities.1]

theorem pole_radius {p a : E} (hp : M.UnitSite p) (ha : Axial a)
    (hu : M.UnitSite a) (he : p 2 = poleRatio * a 2) :
    ringRadius p ^ 2 = 4 / 5 * M.d ^ 2 := by
  have ht := radial_pythagoras p
  rw [hp.2,he,mul_pow,pole_ratio_identities.2.1,M.axial_unit_sq ha hu] at ht
  linarith only [ht]

theorem pole_reflection {p a q : E} (hp : M.UnitSite p) (ha : Axial a)
    (hu : M.UnitSite a) (hd : dist q 0 = dist p a) (he : dist q a = M.d) :
    q 2 = a 2 - p 2 ∧ ringRadius q = ringRadius p := by
  have h₁ := M.axial_unit_sq ha hu
  have h₂ := axial_dist_expand ha p
  have h₃ := axial_dist_expand ha q
  rw [hp.2] at h₂
  rw [he,hd] at h₃
  have hn : a 2 ≠ 0 := by
    intro h
    rw [h] at h₁
    linarith only [h₁,sq_pos_of_pos M.positive]
  have hz : q 2 = a 2 - p 2 := by
    apply mul_right_cancel₀ hn
    linarith only [h₁,h₂,h₃]
  refine ⟨hz,?_⟩
  apply (sq_eq_sq₀ (show 0 ≤ ringRadius q from Real.sqrt_nonneg _)
    (show 0 ≤ ringRadius p from Real.sqrt_nonneg _)).mp
  have hp' := radial_pythagoras p
  have hq' := radial_pythagoras q
  rw [hp.2] at hp'
  rw [hd,hz] at hq'
  linarith only [h₂,hp',hq']

theorem pole_second_height {p a q z : E} (ha : Axial a) (hu : M.UnitSite a)
    (hz : M.UnitSite z) (ht : p 2 = poleRatio * a 2)
    (hr : ringRadius q ^ 2 = 4 / 5 * M.d ^ 2)
    (he : dist z a = dist (turn (turn q)) q) : z 2 = -p 2 := by
  have hn : a 2 ≠ 0 := by
    have h₁ := M.axial_unit_sq ha hu
    intro h
    rw [h] at h₁
    linarith only [h₁,sq_pos_of_pos M.positive]
  have h₂ := axial_dist_expand ha z
  rw [he,dist_turn_twice_sq, ← ringRadius_sq,hr,turnCosTwice_eq,hz.2,
    ← M.axial_unit_sq ha hu] at h₂
  rw [ht]
  unfold poleRatio
  apply mul_right_cancel₀ hn
  linarith only [h₂]

theorem opposite_sites_partner_bound (h : M.Dimer) {p z b : E} (hb : M.Short b)
    (hp : M.UnitSite p) (hz : M.UnitSite z) (he : z 2 = -p 2) :
    2 * |p 2| < dist b 0 := by
  have hp' := M.dimer_height_strict h hb hp
  have hz' := M.dimer_height_strict h hb hz
  have eq : signedHeight b z = -signedHeight b p := by
    rw [signedHeight, signedHeight, he,neg_mul,neg_div]
  rw [eq] at hz'
  rw [← M.signedHeight_abs hb p]
  have hs : |signedHeight b p| < dist b 0 / 2 := abs_lt.mpr ⟨by linarith, hp'⟩
  linarith

private theorem reverse_cross_distance {p a q : E} (ha : Axial a) (hu : M.UnitSite a)
    (ht : p 2 = poleRatio * a 2) (hz : q 2 = a 2 - p 2)
    (hr : ringRadius q = ringRadius p) (hp : ringRadius p ^ 2 = 4 / 5 * M.d ^ 2) :
    ∃ j : Fin 5, (turn^[j.val]) q ≠ p ∧ dist ((turn^[j.val]) q) p < 2 * |p 2| := by
  obtain ⟨j,hd⟩ := exists_turn_horizontal_dot_ge q p
  let w := (turn^[j.val]) q
  have hv : w 2 = a 2 - p 2 := (turn_iterate_third q j.val).trans hz
  have hw : ringRadius w = ringRadius p := (ringRadius_iterate_turn q j.val).trans hr
  have ha' := M.axial_unit_sq ha hu
  have hr' := pole_ratio_identities.2.2
  have hp' : p 2 ^ 2 = 1 / 5 * M.d ^ 2 := by
    rw [ht,mul_pow,pole_ratio_identities.2.1,ha']
  have hl : 2 / 5 * M.d ^ 2 < p 2 * a 2 := by
    rw [ht,mul_assoc,← sq,ha']
    exact mul_lt_mul_of_pos_right hr'.1 (sq_pos_of_pos M.positive)
  have hu' : p 2 * a 2 < 1 / 2 * M.d ^ 2 := by
    rw [ht,mul_assoc,← sq,ha']
    exact mul_lt_mul_of_pos_right hr'.2 (sq_pos_of_pos M.positive)
  refine ⟨j,?_,?_⟩
  · change w ≠ p
    intro he
    rw [he] at hv
    linarith only [hu',ha',congrArg (fun r => r * a 2) hv]
  · have hdot : 809 / 1000 * (4 / 5 * M.d ^ 2) ≤ horizontalDot w p := by
      rw [hr,mul_assoc,← sq,hp] at hd
      exact (mul_le_mul_of_nonneg_right cos36_lower
        (mul_nonneg (by norm_num) (sq_nonneg _))).trans hd
    have hw' : w 0 ^ 2 + w 1 ^ 2 = 4 / 5 * M.d ^ 2 := by
      change ringRadiusSq w = _
      rw [← ringRadius_sq,hw,hp]
    rw [ringRadius_sq, ringRadiusSq] at hp
    unfold horizontalDot at hdot
    change dist w p < _
    apply (sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * |p 2|)).mp
    rw [dist_sq_xyz,hv,mul_pow,sq_abs]
    linarith only [hdot,hw',hp,ha',hl,hp',sq_pos_of_pos M.positive]

/-- The original and reversed cluster coordinates cannot display an
off-axis unit site and an axial reverse contact at the same edge. -/
theorem dimer_reverse_obstruction (h : M.Dimer) {p : E} (hp : M.UnitSite p) (np : ¬ Axial p)
    {T : E ≃ᵢ E} (ht : T p = 0) (ha : Axial (T 0)) (hu : M.UnitSite (T 0))
    (hm : T (turn p) ∈ M.K) (hrot : ∀ n : ℕ, M.UnitSite (T.symm ((turn^[n]) (T (turn p))))) :
    False := by
  obtain ⟨i,hi⟩ := M.reversed_ring_pole h hp np ht ha hu hrot
  let a := T 0
  let q := T a
  have hq : q ∈ M.K := by
    change T (T 0) ∈ M.K
    rw [← hi]
    exact M.iterate_turn_mem hm i.val
  have hd : dist q 0 = dist p a := by
    change dist (T a) 0 = _
    rw [show dist (T a) 0 = dist a p from by simpa only [ht] using T.dist_eq a p, dist_comm]
  have he : dist q a = M.d := (T.dist_eq a 0).trans hu.2
  have side : dist p a = dist (turn p) p := by
    rw [← hd]
    change dist (T (T 0)) 0 = _
    rw [← hi]
    conv => lhs; rhs; rw [← Function.iterate_fixed turn_zero i.val]
    rw [(turn_iterate_isometry i.val).dist_eq]
    simpa only [ht] using T.dist_eq (turn p) p
  have lat := M.pole_latitude hp ha hu side np
  have rad := M.pole_radius hp ha hu lat
  obtain ⟨height,radius⟩ := M.pole_reflection hp ha hu hd he
  let z := T.symm (turn (turn q))
  have hz : M.UnitSite z := by
    have hr := hrot (2 + i.val)
    rw [Function.iterate_add_apply,hi] at hr
    exact hr
  have hz' : dist z a = dist (turn (turn q)) q := by
    rw [← T.dist_eq z a]
    exact congrArg (fun r => dist r q) (T.apply_symm_apply _)
  have opp := M.pole_second_height ha hu hz lat (by rw [radius,rad]) hz'
  obtain ⟨b,hb⟩ := h.exists
  have bound := M.opposite_sites_partner_bound h hb hp hz opp
  obtain ⟨j,hne,hclose⟩ := M.reverse_cross_distance ha hu lat height radius rad
  have link : M.Linked ((turn^[j.val]) q) p :=
    ⟨M.iterate_turn_mem hq j.val,hp.1,hne,hclose.trans (bound.trans hb.2.2)⟩
  exact (hclose.trans bound).ne (M.linked_length h hb link)

/-- E4, in the physical Delone set with arbitrary compatible local frames. -/
theorem dimer_reciprocity (h : M.Dimer) {x y : E} (hx : x ∈ M.X) (hy : y ∈ M.X)
    {F G : E ≃ᵢ E} (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    (hg : G y = 0) (hl : G '' cluster M.X (coveringRadius M.X) y = M.K)
    (hd : dist y x = M.d) (hn : ¬ Axial (F y)) : ¬ Axial (G x) := by
  intro ha
  obtain ⟨hm,hr⟩ := M.reversed_ring_transport h hx hy hf hk hg hl hd ha
  let T := F.symm.trans G
  have ht : T (F y) = 0 := by simp [T,hg]
  have he : T 0 = G x := by
    change G (F.symm 0) = G x
    rw [← hf, F.symm_apply_apply]
  have hp := (M.realizes_unit hf hk y).mpr ⟨hy,hd⟩
  have hu := (M.realizes_unit hg hl x).mpr ⟨hx,by rw [dist_comm,hd]⟩
  exact M.dimer_reverse_obstruction h hp hn ht (by rwa [he]) (by rwa [he]) hm hr

end Fivefold.Model
