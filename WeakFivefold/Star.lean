module

public import WeakFivefold.Dimer

@[expose] public section

/-! Propagation of the dimer-midpoint stars in E3. -/
noncomputable section
namespace Fivefold.Model

theorem center_sq (x y z : E) :
    2 * dist z (pairCenter x y) ^ 2 + dist x y ^ 2 / 2 =
      dist z x ^ 2 + dist z y ^ 2 := by
  simp only [pairCenter, dist_sq_xyz, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

theorem map_center (F : E ≃ᵢ E) (x y : E) :
    F (pairCenter x y) = pairCenter (F x) (F y) := by
  have he := center_sq (F x) (F y) (F (pairCenter x y))
  rw [F.dist_eq, F.dist_eq, F.dist_eq] at he
  have hu := center_sq x y (pairCenter x y)
  rw [dist_self] at hu
  apply dist_eq_zero.mp
  apply (sq_eq_sq₀ dist_nonneg le_rfl).mp
  linarith only [he, hu]

theorem axial_bisector {a p : E} (ha : Axial a) (hn : a ≠ 0)
    (hd : dist p 0 = dist p a) : p 2 = a 2 / 2 := by
  have hn' := dist_pos.mpr hn
  rw [axial_norm ha] at hn'
  apply mul_right_cancel₀ (abs_pos.mp hn')
  have hs := congrArg (fun r : ℝ => r ^ 2) hd
  simp only [dist_sq_xyz, ha.1, ha.2, PiLp.zero_apply] at hs
  linarith only [hs]

theorem flat_radius {a p : E} (ha : Axial a) (hf : p 2 = a 2 / 2) :
    dist p (pairCenter 0 a) = ringRadius p := by
  apply (sq_eq_sq₀ dist_nonneg (show 0 ≤ ringRadius p from Real.sqrt_nonneg _)).mp
  rw [dist_sq_xyz, ringRadius_sq]
  simp only [pairCenter, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.zero_apply,
    ha.1, ha.2, hf, ringRadiusSq]
  ring

private theorem horizontal_det_inj {p q r : E} (hn : 0 < ringRadius p)
    (hz : q 2 = r 2) (hd : horizontalDot p q = horizontalDot p r)
    (he : horizontalDet p q = horizontalDet p r) : q = r := by
  have hs : ringRadiusSq p ≠ 0 := by rw [← ringRadius_sq]; exact (sq_pos_of_pos hn).ne'
  unfold horizontalDot at hd
  unfold horizontalDet at he
  ext i
  fin_cases i
  · apply mul_left_cancel₀ hs
    unfold ringRadiusSq
    change (p 0 ^ 2 + p 1 ^ 2) * q 0 = (p 0 ^ 2 + p 1 ^ 2) * r 0
    linarith only [congrArg (fun t => p 0 * t) hd, congrArg (fun t => p 1 * t) he]
  · apply mul_left_cancel₀ hs
    unfold ringRadiusSq
    change (p 0 ^ 2 + p 1 ^ 2) * q 1 = (p 0 ^ 2 + p 1 ^ 2) * r 1
    linarith only [congrArg (fun t => p 1 * t) hd, congrArg (fun t => p 0 * t) he]
  · exact hz

/-- A known vertex and a side chord determine exactly the two adjacent
vertices of a nondegenerate pentagon in its horizontal plane. -/
theorem adjacent_choice {p q : E} (hn : 0 < ringRadius p) (hz : q 2 = p 2)
    (hr : ringRadius q = ringRadius p)
    (hd : dist q p = ringChord * ringRadius p) :
    q = turn p ∨ q = (turn^[4]) p := by
  have hu : dist q p ^ 2 = dist (turn p) p ^ 2 := by rw [hd, dist_turn_eq_chord_mul_radius]
  have hv := congrArg (fun t : ℝ => t ^ 2) (hr.trans (ringRadius_turn p).symm)
  simp only [dist_sq_xyz, turn_apply_two, hz] at hu
  simp only [ringRadius_sq, ringRadiusSq] at hv
  have hx : horizontalDot p q = horizontalDot p (turn p) := by
    unfold horizontalDot
    linarith only [hu, hv]
  have h₁ := horizontal_lagrange p q
  rw [hx, hr] at h₁
  have h₂ := horizontal_lagrange p (turn p)
  rw [ringRadius_turn] at h₂
  have he : horizontalDet p q ^ 2 = horizontalDet p (turn p) ^ 2 := by linarith only [h₁, h₂]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact Or.inl (horizontal_det_inj hn hz hx h)
  · right
    apply horizontal_det_inj hn (hz.trans (turn_iterate_third p 4).symm)
    · rw [hx]
      change horizontalDot p (turn p) = horizontalDot p (turn (turn (turn (turn p))))
      unfold horizontalDot
      rw [turn_four_apply_zero, turn_four_apply_one, turn_apply_zero, turn_apply_one]
      ring
    · rw [h]
      change -horizontalDet p (turn p) = horizontalDet p (turn (turn (turn (turn p))))
      unfold horizontalDet
      rw [turn_four_apply_zero, turn_four_apply_one, turn_apply_zero, turn_apply_one]
      ring

variable (M : Model)

def IsCenter (p : E) : Prop := ∃ x y, M.Partners x y ∧ pairCenter x y = p

def Cross (x y u v : E) : Prop :=
  M.Partners x y ∧ M.Partners u v ∧ dist u x = M.d ∧ dist v x = M.d ∧
    dist u y = M.d ∧ dist v y = M.d

theorem cross_symm {x y u v : E} (hc : M.Cross x y u v) : M.Cross u v x y := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc
  exact ⟨h₂,h₁,(dist_comm _ _).trans h₃,(dist_comm _ _).trans h₅,
    (dist_comm _ _).trans h₄,(dist_comm _ _).trans h₆⟩

theorem cross_flat {x y u v : E} (hc : M.Cross x y u v) :
    dist (pairCenter u v) x = dist (pairCenter u v) y := by
  obtain ⟨_,_,h₃,h₄,h₅,h₆⟩ := hc
  have hx := center_sq u v x
  have hy := center_sq u v y
  rw [dist_comm x u, dist_comm x v, h₃, h₄] at hx
  rw [dist_comm y u, dist_comm y v, h₅, h₆] at hy
  rw [dist_comm _ x, dist_comm _ y]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [hx,hy]

theorem cross_dist {x y u v : E} (hc : M.Cross x y u v) :
    0 < dist (pairCenter u v) (pairCenter x y) := by
  obtain ⟨hp,hq,h₃,h₄,h₅,h₆⟩ := hc
  have he := pairCenter_sq_identity u v x y
  rw [h₃,h₄,h₅,h₆] at he
  by_contra! hs
  have hz := le_antisymm hs dist_nonneg
  rw [hz] at he
  linarith only [he, (sq_lt_sq₀ dist_nonneg M.positive.le).mpr hp.2.2.2,
    (sq_lt_sq₀ dist_nonneg M.positive.le).mpr hq.2.2.2, sq_pos_of_pos M.positive]

def spin (F : E ≃ᵢ E) (n : ℕ) : E ≃ᵢ E :=
  (F.trans (turnEquiv ^ n)).trans F.symm

theorem spin_apply (F : E ≃ᵢ E) (n : ℕ) (p : E) :
    F (spin F n p) = (turn^[n]) (F p) := by
  simp only [spin, IsometryEquiv.trans_apply, F.apply_symm_apply]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change turn ((turnEquiv ^ n) (F p)) = _
    rw [ih]

theorem spin_fixed {F : E ≃ᵢ E} {p : E} (hp : Axial (F p)) (n : ℕ) :
    spin F n p = p := by
  apply F.injective
  rw [spin_apply]
  apply Function.iterate_fixed
  ext i
  fin_cases i
  · simp [turn_apply_zero, hp.1, hp.2]
  · simp [turn_apply_one, hp.1, hp.2]
  · rfl

theorem cross_spin {x y u v : E} (hc : M.Cross x y u v) {F : E ≃ᵢ E}
    (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) (n : ℕ) :
    M.Cross x y (spin F n u) (spin F n v) := by
  obtain ⟨hp,hq,h₃,h₄,h₅,h₆⟩ := hc
  have hs := (M.realizes_short hp.1 hf hk y).mpr
    ⟨hp.2.1,hp.2.2.1.symm,by rw [dist_comm]; exact hp.2.2.2⟩
  have hy := spin_fixed (M.short_axis _ hs.1 hs.2.2) n
  have ht : ∀ z ∈ M.X, dist z x = M.d → spin F n z ∈ M.X ∧ dist (spin F n z) x = M.d := by
    intro z hz hd
    apply (M.realizes_unit hf hk _).mp
    rw [spin_apply]
    exact M.unit_rotate ((M.realizes_unit hf hk z).mpr ⟨hz,hd⟩) n
  obtain ⟨hu,hu'⟩ := ht u hq.1 h₃
  obtain ⟨hv,hv'⟩ := ht v hq.2.1 h₄
  refine ⟨hp, ⟨hu,hv,(spin F n).injective.ne hq.2.2.1,
    by rw [(spin F n).dist_eq]; exact hq.2.2.2⟩, hu',hv', ?_, ?_⟩
  · rw [← hy, (spin F n).dist_eq, h₅]
  · rw [← hy, (spin F n).dist_eq, h₆]

theorem cross_flat_frame {x y u v : E} (hc : M.Cross x y u v) {F : E ≃ᵢ E}
    (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) :
    Axial (F y) ∧ F y ≠ 0 ∧ (F (pairCenter u v)) 2 = F y 2 / 2 ∧
      ringRadius (F (pairCenter u v)) = dist (pairCenter u v) (pairCenter x y) := by
  have hp := hc.1
  have hs := (M.realizes_short hp.1 hf hk y).mpr
    ⟨hp.2.1,hp.2.2.1.symm,by rw [dist_comm]; exact hp.2.2.2⟩
  have ha := M.short_axis _ hs.1 hs.2.2
  have he := M.cross_flat hc
  rw [← F.dist_eq _ x, ← F.dist_eq _ y, hf] at he
  have hv := axial_bisector ha hs.2.1 he
  refine ⟨ha,hs.2.1,hv,?_⟩
  rw [← F.dist_eq _ (pairCenter x y), map_center F x y, hf, flat_radius ha hv]

/-- Metric propagation of a star face. No visibility of the second-ring
point z from the endpoints u,v is required. -/
theorem star_propagate {x y u v z : E} (hc : M.Cross x y u v)
    (hz : dist z x = dist z y)
    (hr : dist z (pairCenter x y) = dist (pairCenter u v) (pairCenter x y))
    (hd : dist z (pairCenter u v) = ringChord * dist (pairCenter u v) (pairCenter x y)) :
    M.IsCenter z := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1.1
  obtain ⟨ha,hn,hq,hρ⟩ := M.cross_flat_frame hc hf hk
  rw [← F.dist_eq _ x, ← F.dist_eq _ y, hf] at hz
  have hz' := axial_bisector ha hn hz
  rw [← F.dist_eq z (pairCenter x y), map_center F x y, hf, flat_radius ha hz'] at hr
  rw [← F.dist_eq z (pairCenter u v), ← hρ] at hd
  have hh : ∃ n : ℕ, F z = (turn^[n]) (F (pairCenter u v)) := by
    rcases adjacent_choice (hρ.symm ▸ M.cross_dist hc : 0 < ringRadius (F (pairCenter u v)))
        (hz'.trans hq.symm) (hr.trans hρ.symm) hd with e|e
    · exact ⟨1,e⟩
    · exact ⟨4,e⟩
  obtain ⟨n,he⟩ := hh
  refine ⟨_, _, (M.cross_spin hc hf hk n).2.1, ?_⟩
  rw [← map_center]
  exact F.injective ((spin_apply _ _ _).trans he.symm)

/-- Horizontal projections of two vectors perpendicular to the same
nonzero horizontal chord are collinear. -/
theorem horizontal_parallel {x y p z : E} (hne : x ≠ y) (hv : x 2 = y 2)
    (hp : dist p x = dist p y) (hz : dist z x = dist z y)
    (hxy : dist x 0 = dist y 0) : horizontalDet p z = 0 := by
  have he (w : E) (hw : dist w x = dist w y) :
      w 0 * (x 0 - y 0) + w 1 * (x 1 - y 1) = 0 := by
    have h₁ := congrArg (fun t : ℝ => t ^ 2) hw
    have h₂ := congrArg (fun t : ℝ => t ^ 2) hxy
    simp only [dist_sq_xyz, PiLp.zero_apply, hv] at h₁ h₂
    linarith only [h₁,h₂]
  have hu := he _ hp
  have hw := he _ hz
  unfold horizontalDet
  by_cases h : x 0 = y 0
  · have hh : x 1 ≠ y 1 := by
      intro h₁
      apply hne
      ext i
      fin_cases i
      · exact h
      · exact h₁
      · exact hv
    apply mul_right_cancel₀ (sub_ne_zero.mpr hh)
    linarith only [congrArg (fun t : ℝ => z 0 * t) hu, congrArg (fun t : ℝ => p 0 * t) hw]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    linarith only [congrArg (fun t : ℝ => z 1 * t) hu, congrArg (fun t : ℝ => p 1 * t) hw]

theorem center_equidistant (x y : E) : dist (pairCenter x y) x = dist (pairCenter x y) y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [pairCenter, dist_sq_xyz, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

theorem star_radius_algebra {p q z : E} (ha : Axial q) (hv : p 2 = q 2)
    (hn : 0 < dist p q) (hdet : horizontalDet p z = 0)
    (hr : dist z p = dist p q) (hd : dist z q = ringChord * dist p q) :
    ringRadius z = (1 - cos72) * dist p q := by
  have he : ringRadius p = dist p q := by
    apply (sq_eq_sq₀ (show 0 ≤ ringRadius p from Real.sqrt_nonneg _) dist_nonneg).mp
    rw [ringRadius_sq, dist_sq_xyz, ha.1, ha.2,hv]
    unfold ringRadiusSq
    ring
  have hu : 2 * horizontalDot p z = dist z q ^ 2 + dist p q ^ 2 - dist z p ^ 2 := by
    rw [dist_sq_xyz, dist_sq_xyz, dist_sq_xyz, ha.1,ha.2,hv]
    unfold horizontalDot
    ring
  rw [hr,hd,mul_pow,ringChord_sq] at hu
  have hdot : horizontalDot p z = (1 - cos72) * dist p q ^ 2 := by linarith only [hu]
  have h₁ := horizontal_lagrange p z
  rw [he,hdet,hdot] at h₁
  apply mul_left_cancel₀ hn.ne'
  apply (sq_eq_sq₀ (mul_nonneg hn.le (show 0 ≤ ringRadius z from Real.sqrt_nonneg _))
    (mul_nonneg hn.le (mul_nonneg (sub_nonneg.mpr cos72_lt_one.le) hn.le))).mp
  rw [← h₁]
  ring

theorem star_radius {x y u v z : E} (hc : M.Cross x y u v)
    (hz : dist z x = dist z y)
    (hr : dist z (pairCenter x y) = dist (pairCenter u v) (pairCenter x y))
    (hd : dist z (pairCenter u v) = ringChord * dist (pairCenter u v) (pairCenter x y))
    {G : E ≃ᵢ E} (hg : G u = 0)
    (hl : G '' cluster M.X (coveringRadius M.X) u = M.K) :
    ringRadius (G z) = (1 - cos72) * dist (pairCenter u v) (pairCenter x y) := by
  obtain ⟨ha, hn, hh, _⟩ := M.cross_flat_frame (M.cross_symm hc) hg hl
  have hqa : Axial (G (pairCenter u v)) := by
    rw [map_center,hg]
    simp only [Axial, pairCenter, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      PiLp.zero_apply,ha.1,ha.2,add_zero,mul_zero,and_self]
  have hv : G (pairCenter x y) 2 = G (pairCenter u v) 2 := by
    rw [hh,map_center G u v,hg]
    simp only [pairCenter, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.zero_apply]
    ring
  have hdist := M.cross_dist (M.cross_symm hc)
  obtain ⟨hp,_,h₁,h₂,h₃,h₄⟩ := hc
  have hx : G x 2 = G v 2 / 2 := axial_bisector ha hn (by
    rw [← hg,G.dist_eq,G.dist_eq,dist_comm x u,dist_comm x v,h₁,h₂])
  have hy : G y 2 = G v 2 / 2 := axial_bisector ha hn (by
    rw [← hg,G.dist_eq,G.dist_eq,dist_comm y u,dist_comm y v,h₃,h₄])
  have hdet : horizontalDet (G (pairCenter x y)) (G z) = 0 :=
    horizontal_parallel (G.injective.ne hp.2.2.1) (hx.trans hy.symm)
      (by rw [G.dist_eq,G.dist_eq,center_equidistant]) (by rw [G.dist_eq,G.dist_eq,hz])
      (by rw [← hg,G.dist_eq,G.dist_eq,dist_comm x u,dist_comm y u,h₁,h₃])
  rw [dist_comm (pairCenter u v), ← G.dist_eq (pairCenter x y) (pairCenter u v)]
  apply star_radius_algebra hqa hv _ hdet
  · rw [G.dist_eq,G.dist_eq,hr,dist_comm (pairCenter u v)]
  · rw [G.dist_eq,G.dist_eq,hd,dist_comm (pairCenter u v)]
  · rw [G.dist_eq]
    exact hdist

theorem star_neighbor {x y u v : E} (hc : M.Cross x y u v) :
    ∃ z, M.IsCenter z ∧ dist z x = dist z y ∧
      dist z (pairCenter x y) = dist (pairCenter u v) (pairCenter x y) ∧
      dist z (pairCenter u v) = ringChord * dist (pairCenter u v) (pairCenter x y) := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1.1
  have ht := M.cross_spin hc hf hk 1
  have hρ := (M.cross_flat_frame hc hf hk).2.2.2
  have hr := (M.cross_flat_frame ht hf hk).2.2.2
  refine ⟨_, ⟨_,_,ht.2.1,rfl⟩, M.cross_flat ht, ?_, ?_⟩
  · rw [← hr, ← hρ, ← map_center, spin_apply, ringRadius_iterate_turn]
  · rw [← map_center, ← F.dist_eq (spin F 1 (pairCenter u v)) (pairCenter u v),spin_apply]
    change dist (turn (F (pairCenter u v))) (F (pairCenter u v)) = _
    rw [dist_turn_eq_chord_mul_radius, hρ]

theorem propagated_neighbor {x y u v z : E} (hc : M.Cross x y u v)
    (hz : dist z x = dist z y)
    (hr : dist z (pairCenter x y) = dist (pairCenter u v) (pairCenter x y))
    (hd : dist z (pairCenter u v) = ringChord * dist (pairCenter u v) (pairCenter x y))
    {G : E ≃ᵢ E} (hg : G u = 0)
    (hl : G '' cluster M.X (coveringRadius M.X) u = M.K) :
    M.IsCenter (spin G 1 z) := by
  have ht := M.cross_symm (M.cross_spin (M.cross_symm hc) hg hl 1)
  have ha := (M.cross_flat_frame (M.cross_symm hc) hg hl).1
  have he : spin G 1 (pairCenter u v) = pairCenter u v := by
    rw [map_center, spin_fixed ha, spin_fixed (show Axial (G u) by rw [hg]; exact ⟨rfl,rfl⟩)]
  apply M.star_propagate ht
  · rw [(spin G 1).dist_eq, (spin G 1).dist_eq, hz]
  · rw [← map_center, ← he, (spin G 1).dist_eq, (spin G 1).dist_eq,hr]
  · rw [← map_center, ← he, (spin G 1).dist_eq, (spin G 1).dist_eq,hd]

theorem centers_separated (h : M.Dimer) {a z w : E} (ha : M.Short a)
    (hz : M.IsCenter z) (hw : M.IsCenter w) (hne : z ≠ w) :
    M.d ^ 2 - dist a 0 ^ 2 / 2 ≤ dist z w ^ 2 := by
  obtain ⟨x,y,hxy,rfl⟩ := hz
  obtain ⟨u,v,huv,rfl⟩ := hw
  exact M.pairCenter_separation h ha hxy huv hne

theorem cross_sq (h : M.Dimer) {a x y u v : E} (ha : M.Short a)
    (hc : M.Cross x y u v) :
    dist (pairCenter u v) (pairCenter x y) ^ 2 = M.d ^ 2 - dist a 0 ^ 2 / 2 := by
  obtain ⟨hp,hq,h₁,h₂,h₃,h₄⟩ := hc
  have hs := pairCenter_sq_identity u v x y
  rw [M.partners_length h ha hq, M.partners_length h ha hp,h₁,h₂,h₃,h₄] at hs
  linarith only [hs]

/-- Four unit cross-distances would give two distinct dimer midpoints
closer than the universal separation for midpoints. -/
theorem no_cross (h : M.Dimer) {x y u v : E} (hc : M.Cross x y u v) : False := by
  obtain ⟨a,ha,_⟩ := (show ∃! a, M.Short a from h)
  obtain ⟨z, hcenter, hz,hr,hd⟩ := M.star_neighbor hc
  obtain ⟨G,hg,hl⟩ := M.frames u hc.2.1.1
  have hw := M.propagated_neighbor hc hz hr hd hg hl
  have hρ := M.star_radius hc hz hr hd hg hl
  have hg' : dist (spin G 1 z) z =
      ringChord * (1 - cos72) * dist (pairCenter u v) (pairCenter x y) := by
    rw [← G.dist_eq (spin G 1 z) z, spin_apply]
    change dist (turn (G z)) (G z) = _
    rw [dist_turn_eq_chord_mul_radius, hρ, mul_assoc]
  have hlo : 0.309 ≤ cos72 := by
    unfold cos72
    linarith only [Pairs.sqrt_five_enclosure.1]
  have hk : ringChord ≤ 1.176 := by linarith only [ringChord_bounds.2]
  obtain ⟨hpos,hlt⟩ := Pairs.midpoint_star_chord_bound (M.cross_dist hc)
    ringChord_pos hk hlo cos72_lt_one
  rw [← hg'] at hpos hlt
  have hsep := M.centers_separated h ha hw hcenter (dist_pos.mp hpos)
  rw [← M.cross_sq h ha hc] at hsep
  exact hsep.not_gt ((sq_lt_sq₀ hpos.le (M.cross_dist hc).le).mpr hlt)

/-- E3. Every short pair in the unit shell would give a physical cross,
by the shell identity from E2. -/
theorem no_paired_site (h : M.Dimer) (p : E) : ¬ M.PairedSite p := by
  intro hp
  obtain ⟨a,ha,_⟩ := (show ∃! a, M.Short a from h)
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  have he : ∀ z, M.PairedSite z → M.BisectorSite a z := by
    intro z hz
    exact (Set.ext_iff.mp (M.dimer_shell_eq h ha) z).mpr hz
  obtain ⟨hu,q,hv,hl⟩ := hp
  have hb := he p ⟨hu,q,hv,hl⟩
  have hb' := he q ⟨hv,p,hu,M.linked_symm hl⟩
  have hy := (M.realizes_short hx hf hk (F.symm a)).mp (by rw [F.apply_symm_apply]; exact ha)
  have hpu := (M.realizes_unit hf hk (F.symm p)).mp (by rw [F.apply_symm_apply]; exact hu)
  have hqv := (M.realizes_unit hf hk (F.symm q)).mp (by rw [F.apply_symm_apply]; exact hv)
  apply M.no_cross h (x := x) (y := F.symm a) (u := F.symm p) (v := F.symm q)
  exact ⟨M.partners_symm ⟨hy.1,hx,hy.2⟩,
    ⟨hpu.1,hqv.1,F.symm.injective.ne hl.2.2.1,by rw [F.symm.dist_eq]; exact hl.2.2.2⟩,
    hpu.2,hqv.2,by rw [F.symm.dist_eq, hb.2],by rw [F.symm.dist_eq,hb'.2]⟩

theorem no_bisector_site (h : M.Dimer) {a : E} (ha : M.Short a) (p : E) :
    ¬ M.BisectorSite a p :=
  fun hp => M.no_paired_site h p ((Set.ext_iff.mp (M.dimer_shell_eq h ha) p).mp hp)

theorem dimer_height_strict (h : M.Dimer) {a p : E} (ha : M.Short a) (hp : M.UnitSite p) :
    signedHeight a p < dist a 0 / 2 :=
  M.unpaired_height_lt h ha hp (M.no_paired_site h p)

theorem dimer_distinct_opposite (h : M.Dimer) {p q : E} (hp : M.UnitSite p)
    (hq : M.UnitSite q) (hpa : ¬ Axial p) (hqa : ¬ Axial q)
    (hd : q ∉ pentagon p) : q 2 * p 2 < 0 :=
  M.unpaired_opposite hp hq hpa hqa (M.no_paired_site h p) hd

theorem dimer_two_orbits (h : M.Dimer) {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (hpa : ¬ Axial p) (hqa : ¬ Axial q) (hd : q ∉ pentagon p)
    {r : E} (hr : M.UnitSite r) (hra : ¬ Axial r) :
    r ∈ pentagon p ∪ pentagon q :=
  M.unpaired_two_orbits hp hq hpa hqa (M.no_paired_site h p) (M.no_paired_site h q) hd hr hra

end Fivefold.Model
end
