module

public import WeakFivefold.Branches
public import WeakFivefold.Packing

@[expose] public section

/-! The farthest point of the closed Voronoi cell admits at least four
distinct nearest sites in dimension three. We use no generic position
hypothesis. The proof perturbs in an orthogonal direction while preserving
all ties and preserving all strict inequalities by local finiteness. -/
noncomputable section
namespace Fivefold

open scoped RealInnerProductSpace
open Set Module

variable {X : Set E} {x p : E}

def cell (X : Set E) (x : E) := {p : E | ∀ y ∈ X, dist p x ≤ dist p y}

theorem cell_self (_hx : x ∈ X) : x ∈ cell X x := by
  intro y _
  rw [dist_self]
  exact dist_nonneg

theorem cell_bound (h : Delone X) (hp : p ∈ cell X x) :
    dist p x ≤ coveringRadius X := by
  obtain ⟨y, hy, hpy⟩ := h.covers p
  exact (hp y hy).trans hpy

theorem cell_compact (h : Delone X) (x : E) : IsCompact (cell X x) := by
  refine (isCompact_closedBall x (coveringRadius X)).of_isClosed_subset ?_ ?_
  · have he : cell X x = ⋂ y ∈ X, {p : E | dist p x ≤ dist p y} := by
      ext p
      simp [cell]
    rw [he]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  · intro p hp
    exact cell_bound h hp

theorem strict_cell_gap (h : Delone X) (x p : E) :
    ∃ e : ℝ, 0 < e ∧ ∀ y ∈ X, dist p x < dist p y → dist p x + 2*e < dist p y := by
  let S := {z | z ∈ X ∧ dist z p ≤ dist p x + 1} ∩ {z | dist p x < dist p z}
  have hs : S.Finite := (h.1.bounded_finite p (dist p x + 1)).inter_of_left _
  by_cases ne : S.Nonempty
  · obtain ⟨a, ha, hm⟩ := Set.exists_min_image S (dist p) hs ne
    have h0 : dist p x < dist p a := ha.2
    have hu : dist p a ≤ dist p x + 1 := by rw [dist_comm]; exact ha.1.2
    refine ⟨(dist p a - dist p x) / 3, by linarith, ?_⟩
    intro y hy hy'
    by_cases t : dist y p ≤ dist p x + 1
    · have ht := hm y ⟨⟨hy,t⟩,hy'⟩
      linarith
    · linarith [dist_comm y p]
  · refine ⟨1/3, by norm_num, ?_⟩
    intro y hy hy'
    have ht : ¬ dist y p ≤ dist p x + 1 := fun t => ne ⟨y, ⟨hy,t⟩, hy'⟩
    linarith [dist_comm y p]

theorem shift_sq (p x v : E) :
    dist (p + v) x ^ 2 = dist p x ^ 2 + 2 * ⟪p - x, v⟫ + ‖v‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm, norm_add_sq_real]

theorem shift_preserves_cell {v : E} (hp : p ∈ cell X x)
    (hstrict : ∀ y ∈ X, dist p x < dist p y → dist p x + 2*‖v‖ < dist p y)
    (htie : ∀ y ∈ X, dist p x = dist p y → 0 ≤ ⟪x - y,v⟫) :
    p + v ∈ cell X x := by
  intro y hy
  rcases (hp y hy).eq_or_lt with he | hl
  · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [shift_sq, shift_sq, he, inner_sub_left, inner_sub_left]
    have he' := htie y hy he
    rw [inner_sub_left] at he'
    linarith
  · have hv : dist (p+v) p = ‖v‖ := by rw [dist_eq_norm]; simp
    linarith [hstrict y hy hl, dist_triangle (p+v) p x, dist_triangle p (p+v) y,
      dist_comm p (p+v)]

theorem perpendicular_step (a b w : E) {e : ℝ} (he : 0 < e) :
    ∃ v : E, ‖v‖ = e ∧ ⟪a,v⟫ = 0 ∧ ⟪b,v⟫ = 0 ∧ 0 ≤ ⟪w,v⟫ := by
  let K := Submodule.span ℝ ({a,b} : Set E)
  have hdim : finrank ℝ K ≤ 2 := by
    refine le_trans (finrank_span_le_ncard (R := ℝ) ({a,b} : Set E) ((Set.finite_singleton b).insert a)) ?_
    exact (Set.ncard_insert_le a {b}).trans (by simp)
  have hk : K ≠ ⊤ := by
    intro heq
    rw [heq, finrank_top, finrank_euclideanSpace_fin] at hdim
    norm_num at hdim
  have hver : ∃ u ∈ Kᗮ, u ≠ (0:E) :=
    Submodule.exists_mem_ne_zero_of_ne_bot (fun he => hk (Submodule.orthogonal_eq_bot_iff.mp he))
  obtain ⟨u, hu, hne⟩ := hver
  have hu0 := norm_pos_iff.mpr hne
  let v := (e / ‖u‖) • u
  have hv : ‖v‖ = e := by
    rw [show v = (e / ‖u‖) • u from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos he hu0), div_mul_cancel₀ _ hu0.ne']
  have hva : ⟪a,v⟫ = 0 := by
    have h := (K.mem_orthogonal u).mp hu a (Submodule.subset_span (by simp))
    rw [show v = (e / ‖u‖) • u from rfl, real_inner_smul_right, h, mul_zero]
  have hvb : ⟪b,v⟫ = 0 := by
    have h := (K.mem_orthogonal u).mp hu b (Submodule.subset_span (by simp))
    rw [show v = (e / ‖u‖) • u from rfl, real_inner_smul_right, h, mul_zero]
  rcases le_total 0 ⟪w,v⟫ with ht|ht
  · exact ⟨v,hv,hva,hvb,ht⟩
  · exact ⟨-v, by simpa using hv, by simp [hva], by simp [hvb], by simpa using ht⟩

theorem further_tie (h : Delone X) (hp : p ∈ cell X x)
    (hmax : ∀ q ∈ cell X x, dist q x ≤ dist p x) (a b : E) :
    ∃ y ∈ X, dist p x = dist p y ∧ y ≠ x ∧ y ≠ a ∧ y ≠ b := by
  by_contra! hno
  obtain ⟨e, he, hgap⟩ := strict_cell_gap h x p
  obtain ⟨v,hv,ha,hb,hw⟩ := perpendicular_step (x-a) (x-b) (p-x) he
  have hpm : p + v ∈ cell X x := by
    apply shift_preserves_cell hp
    · rw [hv]
      exact hgap
    · intro y hy hxy
      by_cases h1 : y = x
      · rw [h1, sub_self, inner_zero_left]
      by_cases h2 : y = a
      · rw [h2, ha]
      rw [hno y hy hxy h1 h2, hb]
  have hd := pow_le_pow_left₀ dist_nonneg (hmax (p+v) hpm) 2
  rw [shift_sq, hv] at hd
  linarith [sq_pos_of_pos he]

theorem Delone.four_nearest (h : Delone X) (hx : x ∈ X) :
    ∃ p y z t : E, y ∈ X ∧ z ∈ X ∧ t ∈ X ∧
      y ≠ x ∧ z ≠ x ∧ z ≠ y ∧ t ≠ x ∧ t ≠ y ∧ t ≠ z ∧
      p ∈ cell X x ∧ dist p x = dist p y ∧ dist p x = dist p z ∧ dist p x = dist p t := by
  have hc : Continuous (fun q : E => dist q x) := continuous_id.dist continuous_const
  obtain ⟨p, hp, hm⟩ := (cell_compact h x).exists_isMaxOn ⟨x,cell_self hx⟩
    hc.continuousOn
  have hmax : ∀ q ∈ cell X x, dist q x ≤ dist p x := fun _ hq => hm hq
  obtain ⟨y,hy,he,hyx,_,_⟩ := further_tie h hp hmax x x
  obtain ⟨z,hz,hf,hzx,hzy,_⟩ := further_tie h hp hmax y y
  obtain ⟨t,ht,hg,htx,hty,htz⟩ := further_tie h hp hmax y z
  exact ⟨p,y,z,t,hy,hz,ht,hyx,hzx,hzy,htx,hty,htz,hp,he,hf,hg⟩

theorem four_centroid (p x y z t : E) :
    dist y x ^ 2 + dist z x ^ 2 + dist z y ^ 2 + dist t x ^ 2 + dist t y ^ 2 + dist t z ^ 2 ≤
      4 * (dist p x ^ 2 + dist p y ^ 2 + dist p z ^ 2 + dist p t ^ 2) := by
  simp only [dist_sq_xyz]
  linarith only [sq_nonneg (x 0 + y 0 + z 0 + t 0 - 4 * p 0),
    sq_nonneg (x 1 + y 1 + z 1 + t 1 - 4 * p 1),
    sq_nonneg (x 2 + y 2 + z 2 + t 2 - 4 * p 2)]

theorem Model.noShort_cover_sq (M : Model) (h : M.NoShort) :
    6 * M.d ^ 2 ≤ 16 * coveringRadius M.X ^ 2 := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨p,y,z,t,hy,hz,ht,hyx,hzx,hzy,htx,hty,htz,hp,he,hf,hg⟩ := M.delone.four_nearest hx
  have hm := four_centroid p x y z t
  rw [← he, ← hf, ← hg] at hm
  have hsep : ∀ {u v : E}, u ∈ M.X → v ∈ M.X → v ≠ u → M.d ^ 2 ≤ dist v u ^ 2 :=
    fun hu hv hne => pow_le_pow_left₀ M.positive.le (M.noShort_separation h hu hv hne) 2
  have hb := pow_le_pow_left₀ dist_nonneg (cell_bound M.delone hp) 2
  linarith only [hb, hm, hsep hx hy hyx, hsep hx hz hzx, hsep hy hz hzy,
       hsep hx ht htx, hsep hy ht hty, hsep hz ht htz]

theorem Model.noShort_cover (M : Model) (h : M.NoShort) :
    Real.sqrt (3 / 2) * M.d ≤ 2 * coveringRadius M.X := by
  have hd := M.positive
  have hr := M.delone.radius_nonneg
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [M.noShort_cover_sq h]

theorem ringChord_lt_sqrt_three_halves : ringChord < Real.sqrt (3 / 2) :=
  chord_upper.trans_lt ((Real.lt_sqrt (by norm_num)).2 (by norm_num))

theorem Model.noShort_chord_visible (M : Model) (h : M.NoShort) :
    ringChord * M.d ≤ 2 * coveringRadius M.X :=
  (mul_le_mul_of_nonneg_right ringChord_lt_sqrt_three_halves.le M.positive.le).trans
    (M.noShort_cover h)

theorem Model.noShort_ring_visible (M : Model) (h : M.NoShort) {p : E}
    (hp : dist p 0 = M.d) : dist (turn p) p ≤ 2 * coveringRadius M.X :=
  M.unit_ring_side_visible_of_cover hp (M.noShort_chord_visible h)

/-- A2 in any frame realizing the model. The representatives are arbitrary
physical sites up to the specified distance. Their membership in the closed
cluster follows from the covering estimate. -/
theorem Model.noShort_three_orbits_at (M : Model) (h : M.NoShort) {x : E}
    {F : E ≃ᵢ E} (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    {ι : Type} (p : ι → E) (hp : ∀ i, p i ∈ M.X) (ha : ∀ i, ¬ Axial (F (p i)))
    (hs : ∀ i, dist (p i) x ≤ ringChord * M.d)
    (hne : ∀ i j, (∃ n : Fin 5, (turn^[n.val]) (F (p i)) = F (p j)) → i = j) :
    Function.Injective (fun i => band (latitude (F (p i)))) := by
  refine M.at_most_three_orbits h (fun i => F (p i)) ?_ ha ?_ hne
  · intro i
    rw [← hk]
    exact ⟨p i, ⟨hp i, (hs i).trans (M.noShort_chord_visible h)⟩, rfl⟩
  · intro i
    rw [← hf, F.dist_eq]
    exact hs i

/-- On the common nearest-site locus of two sites, one can find a
third nearest site outside any two further prescribed sites. A linear
functional can be maximized on this compact locus. Its direction is
orthogonal to two differences and has the favorable sign for the third. -/
theorem Delone.extra_nearest (h : Delone X) {y : E} (hp : p ∈ cell X x)
    (he : dist p x = dist p y) (a b : E) :
    ∃ q z : E, q ∈ cell X x ∧ dist q x = dist q y ∧ z ∈ X ∧ dist q x = dist q z ∧
      z ≠ x ∧ z ≠ y ∧ z ≠ a ∧ z ≠ b := by
  obtain ⟨v, hv, hvy, hva, hvb⟩ := perpendicular_step (x-y) (x-a) (x-b) zero_lt_one
  let T := cell X x ∩ {q : E | dist q x = dist q y}
  have hc : IsCompact T := (cell_compact h x).inter_right
    (isClosed_eq (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))
  have hf : Continuous (fun q : E => ⟪q,v⟫) := continuous_id.inner continuous_const
  obtain ⟨q,hq,hm⟩ := hc.exists_isMaxOn ⟨p,hp,he⟩ hf.continuousOn
  have hqy : dist q x = dist q y := hq.2
  by_contra! hno
  obtain ⟨e,he0,hgap⟩ := strict_cell_gap h x q
  have hw : ‖e • v‖ = e := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos he0, hv, mul_one]
  have hq' : q + e • v ∈ cell X x := by
    apply shift_preserves_cell hq.1
    · rw [hw]
      exact hgap
    · intro z hz hez
      rw [real_inner_smul_right]
      apply mul_nonneg he0.le
      by_cases hx : z = x
      · rw [hx, sub_self, inner_zero_left]
      by_cases hy : z = y
      · rw [hy, hvy]
      by_cases ha : z = a
      · rw [ha, hva]
      rw [hno q z hq.1 hqy hz hez hx hy ha]
      exact hvb
  have ht : q + e • v ∈ T := by
    refine ⟨hq', ?_⟩
    change dist (q + e • v) x = dist (q + e • v) y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [inner_sub_left, sub_eq_zero] at hvy
    rw [shift_sq, shift_sq, hqy, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left, inner_sub_left, hvy]
  have hu : ⟪q + e • v,v⟫ ≤ ⟪q,v⟫ := hm ht
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv] at hu
  linarith

theorem three_centroid (p x y z : E) :
    dist y x ^ 2 + dist z x ^ 2 + dist z y ^ 2 ≤
      3 * (dist p x ^ 2 + dist p y ^ 2 + dist p z ^ 2) := by
  simp only [dist_sq_xyz]
  linarith only [sq_nonneg (x 0 + y 0 + z 0 - 3 * p 0),
    sq_nonneg (x 1 + y 1 + z 1 - 3 * p 1), sq_nonneg (x 2 + y 2 + z 2 - 3 * p 2)]

theorem Model.dimer_three_nearest (M : Model) (h : M.Dimer) {x : E} (hx : x ∈ M.X) :
    ∃ q y z : E, q ∈ cell M.X x ∧ y ∈ M.X ∧ z ∈ M.X ∧
      dist q x = dist q y ∧ dist q x = dist q z ∧
      M.d ≤ dist y x ∧ M.d ≤ dist z x ∧ M.d ≤ dist z y := by
  obtain ⟨_,_,_,hpartner⟩ := M.dimer_length h
  obtain ⟨a,_,_,_,ha⟩ := hpartner x hx
  have hc : Continuous (fun q : E => dist q x) := continuous_id.dist continuous_const
  obtain ⟨p,hp,hm⟩ := (cell_compact M.delone x).exists_isMaxOn
    ⟨x,cell_self hx⟩ hc.continuousOn
  obtain ⟨y,hy,he,hyx,hya,_⟩ := further_tie M.delone hp (fun _ hq => hm hq) a a
  obtain ⟨b,_,_,_,hb⟩ := hpartner y hy
  obtain ⟨q,z,hq,hqy,hz,hqz,hzx,hzy,hza,hzb⟩ := M.delone.extra_nearest hp he a b
  exact ⟨q,y,z,hq,hy,hz,hqy,hqz,le_of_not_gt (fun hl => hya (ha y hy hyx hl)),
    le_of_not_gt (fun hl => hza (ha z hz hzx hl)),le_of_not_gt (fun hl => hzb (hb z hz hzy hl))⟩

theorem Model.dimer_cover_sq (M : Model) (h : M.Dimer) :
    M.d ^ 2 ≤ 3 * coveringRadius M.X ^ 2 := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨q,y,z,hq,_,_,he,hf,hyx,hzx,hzy⟩ := M.dimer_three_nearest h hx
  have hm := three_centroid q x y z
  rw [← he, ← hf] at hm
  linarith only [hm, pow_le_pow_left₀ dist_nonneg (cell_bound M.delone hq) 2,
    pow_le_pow_left₀ M.positive.le hyx 2, pow_le_pow_left₀ M.positive.le hzx 2,
    pow_le_pow_left₀ M.positive.le hzy 2]

theorem Model.dimer_cover (M : Model) (h : M.Dimer) :
    2 / Real.sqrt 3 * M.d ≤ 2 * coveringRadius M.X := by
  have hd := M.positive
  have hr := M.delone.radius_nonneg
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  linarith only [M.dimer_cover_sq h]

/-- A point on the sphere of covering radius around a site is covered by
some other site as well. Otherwise it would maximize distance on the cell
without a second nearest site. -/
theorem Delone.covering_sphere (h : Delone X) (hr : dist p x = coveringRadius X) :
    ∃ y ∈ X, y ≠ x ∧ dist p y ≤ coveringRadius X := by
  by_contra! hn
  have hp : p ∈ cell X x := by
    intro y hy
    by_cases he : y = x
    · rw [he]
    exact hr.le.trans (hn y hy he).le
  obtain ⟨y,hy,he,hne,_,_⟩ :=
    further_tie h hp (fun _ hq => (cell_bound h hq).trans hr.ge) x x
  exact (hn y hy hne).ne (hr.symm.trans he)

/-- The supporting inequality needed in D.1 follows by covering the point
at distance exactly R in a prescribed direction in the model frame. -/
theorem Model.cover_direction (M : Model) {w : E} (hw : ‖w‖ = 1) :
    ∃ q ∈ M.K, q ≠ 0 ∧ dist q 0 ^ 2 ≤ 2 * coveringRadius M.X * ⟪q,w⟫ := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  let p := F.symm (coveringRadius M.X • w)
  have hfp : F p = coveringRadius M.X • w := F.apply_symm_apply _
  have hn : ‖coveringRadius M.X • w‖ = coveringRadius M.X := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg M.delone.radius_nonneg, hw, mul_one]
  have hr : dist p x = coveringRadius M.X := by
    rw [← F.dist_eq, hfp, hf, dist_zero_right, hn]
  obtain ⟨y, hy, hne, hb⟩ := M.delone.covering_sphere hr
  refine ⟨F y, ?_, fun he => hne (F.injective (he.trans hf.symm)), ?_⟩
  · rw [← hk]
    exact ⟨y, ⟨hy, by linarith [dist_triangle_left y x p]⟩, rfl⟩
  · have hs := pow_le_pow_left₀ dist_nonneg hb 2
    rw [← F.dist_eq, hfp, dist_eq_norm, norm_sub_sq_real, real_inner_smul_left,
      real_inner_comm (F y) w, hn] at hs
    rw [dist_zero_right]
    linarith

theorem Model.strict_cone_direction (M : Model) {w : E} (hw : ‖w‖ = 1)
    (hsmall : 2 * coveringRadius M.X < ringChord * M.d) :
    ∃ q ∈ M.K, q ≠ 0 ∧ 1 / ringChord * dist q 0 ^ 2 < M.d * ⟪q,w⟫ := by
  obtain ⟨q,hq,hne,hb⟩ := M.cover_direction hw
  have hu : 0 < ⟪q,w⟫ := by
    by_contra! he
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 * coveringRadius M.X by linarith [M.delone.radius_nonneg]) he
    exact (sq_pos_of_pos (dist_pos.mpr hne)).not_ge (hb.trans hm)
  refine ⟨q,hq,hne,?_⟩
  rw [one_div, inv_mul_lt_iff₀ ringChord_pos, ← mul_assoc]
  exact hb.trans_lt (mul_lt_mul_of_pos_right hsmall hu)

/-- The initial radius and height estimates of D2, before selecting the
direction of the cone. All lengths are measured at the scale of the model. -/
theorem Model.dimer_invisible_bounds (M : Model) (h : M.Dimer) {y : E}
    (hy : dist y 0 = M.d) (hs : 2 * coveringRadius M.X < dist (turn y) y) :
    2 * coveringRadius M.X < ringChord * M.d ∧
    981 / 1000 * M.d < ringRadius y ∧ |y 2| < 19 / 100 * M.d := by
  rw [dist_turn_eq_chord_mul_radius] at hs
  have hd := M.positive
  have hl : (11546 : ℝ) / 10000 < 2 / Real.sqrt 3 := by
    apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)).2
    apply (sq_lt_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr : 4909 / 5000 * M.d < ringRadius y := by
    have hn : 0 ≤ ringRadius y := Real.sqrt_nonneg _
    have hu := mul_le_mul_of_nonneg_right chord_upper hn
    linarith only [(mul_lt_mul_of_pos_right hl hd).trans_le (M.dimer_cover h), hs, hu, hd]
  refine ⟨hs.trans_le (mul_le_mul_of_nonneg_left ((ringRadius_le_distance y).trans hy.le)
    ringChord_pos.le), by linarith, ?_⟩
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  have he := radial_pythagoras y
  rw [hy] at he
  have hsqr := (sq_lt_sq₀ (by positivity) (show 0 ≤ ringRadius y from Real.sqrt_nonneg _)).2 hr
  linarith only [hsqr, he, sq_pos_of_pos hd]

end Fivefold
