module

public import WeakFivefold.RingAxial
public import WeakFivefold.Cycle

@[expose] public section

/-! Incidence and orientation of the two sides at a maximal ring vertex. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

theorem joint_of_frames {x y : E} {F G : E ≃ᵢ E} (hf : F x = 0) (hg : G y = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    (hl : G '' cluster M.X (coveringRadius M.X) y = M.K) :
    M.Joint (F y) (F.symm.trans G) := by
  refine ⟨by simp [hg], ?_, ?_⟩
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

private theorem unit_pole_dot {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (ap : Axial p) : dist q p ^ 2 = 2 * M.d^2 - 2 * (p 2 * q 2) := by
  have a := dist_sq_xyz p 0
  have b := dist_sq_xyz q 0
  rw [hp.2,ap.1,ap.2] at a
  rw [hq.2] at b
  rw [dist_sq_xyz,ap.1,ap.2]
  simp only [PiLp.zero_apply,sub_zero] at a b
  linarith

theorem unit_radius_085 {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p) :
    |p 2| < 527 / 1000 * M.d := by
  have hh := radial_pythagoras p
  rw [hp.2] at hh
  have hd := M.positive
  have hr := M.radius_floor_085 hp.1 ap
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  nlinarith only [hh, pow_le_pow_left₀ (by positivity) hr.le 2,sq_pos_of_pos hd]

private theorem common_height {p q : E} (hp : Axial p) (dp : 0 < dist p 0)
    (he : dist q p = dist q 0) : p 2 = 2*q 2 := by
  rw [axial_norm hp] at dp
  have hsq := congrArg (fun t : ℝ => t^2) he
  rw [dist_sq_xyz,dist_sq_xyz,hp.1,hp.2] at hsq
  simp only [PiLp.zero_apply] at hsq
  apply mul_left_cancel₀ (abs_pos.mp dp)
  linarith

theorem max_side_short_lower {r : E} (hr : M.MaxUnit r)
    (hs : dist (turn r) r ≤ 1054 / 1000 * M.d)
    {z : E} (hz : M.UnitSite z) : 42 / 100 * M.d < |z 2| := by
  have hd := M.positive
  have hn : 0 ≤ ringRadius r := Real.sqrt_nonneg _
  have hp := hr.2.2 _ hz
  rw [dist_turn_eq_chord_mul_radius] at hs
  have h : ringRadius z ≤ 9 / 10 * M.d := by
    linarith only [hs,hd,hp,mul_le_mul_of_nonneg_right ringChord_bounds.1.le hn]
  have he := radial_pythagoras z
  rw [hz.2] at he
  apply (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mp
  rw [sq_abs]
  nlinarith only [he,pow_le_pow_left₀ (show 0 ≤ ringRadius z from Real.sqrt_nonneg _) h 2,
    sq_pos_of_pos hd]

theorem side_axis_reverse (h : M.NoShort) {r : E} (hr : M.MaxUnit r)
    (hl : M.d < dist (turn r) r) {p q : E} {T : E ≃ᵢ E}
    (ht : M.Joint p T) (ha : Axial (T 0)) (hq : M.UnitSite q)
    (he : dist q p = M.d) (hp : dist p 0 = dist (turn r) r) : Axial p := by
  by_contra ap
  have hd := M.positive
  have hb : dist p 0 < 2*M.d := by
    rw [hp,dist_turn_eq_chord_mul_radius]
    have hh := ringRadius_le_distance r
    rw [hr.1.2] at hh
    linarith only [mul_le_mul_of_nonneg_left hh ringChord_pos.le,
      mul_lt_mul_of_pos_right ringChord_bounds.2 hd,hd]
  have hp' : M.d ≤ dist p 0 := by rw [hp]; exact hl.le
  obtain ⟨z,hz,hi,ds,tr⟩ := M.axial_image_orbit ht ha hq hp' hb he.ge
    (by rw [he]; linarith) (he.le.trans M.visible)
  obtain ⟨i,ai⟩ := M.five_force_pole h ap z hz hi fun j k => (ds j).trans (ds k).symm
  let u := T (z i)
  have du : M.UnitSite u := by
    have hδ := (ds i).trans he
    exact ⟨ht.2.1 _ (hz i).1 (hδ.le.trans M.visible),
      by simpa only [ht.1,hδ] using T.dist_eq (z i) p⟩
  have h0 : dist (T 0) 0 = dist p 0 := by simpa only [ht.1,dist_comm (0:E) p] using T.dist_eq 0 p
  have hu : dist u (T 0) = M.d := (T.dist_eq _ _).trans (hz i).2
  have hh := common_height ha (by rw [h0]; exact hd.trans_le hp') (hu.trans du.2.symm)
  have hlen : dist (turn r) r = 2 * |u 2| := by
    rw [← hp,← h0,axial_norm ha,hh,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have au : ¬ Axial u := by
    intro ax
    have hn := du.2
    rw [axial_norm ax] at hn
    linarith only [hb,hp,hlen,hn]
  have hs : dist (turn r) r ≤ 1054 / 1000 * M.d := by linarith only [hlen,M.unit_radius_085 du au]
  let v := T.symm (turn (turn u))
  have fix : turn (T 0) = T 0 := by
    ext j
    fin_cases j
    · simp [turn_apply_zero,ha.1,ha.2]
    · simp [turn_apply_one,ha.1,ha.2]
    · rfl
  have d0 : dist (turn (turn u)) (T 0) = M.d := by
    have s := (turn_iterate_isometry 2).dist_eq u (T 0)
    rw [Function.iterate_fixed fix,hu] at s
    exact s
  have dv : M.UnitSite v :=
    ⟨ht.2.2 _ (M.rotate (M.rotate du.1)) (d0.le.trans M.visible),
      by rw [← T.dist_eq v 0]; simpa [v] using d0⟩
  have hv : dist v (z i) ^ 2 = 2*(1-turnCosTwice)*ringRadius u ^ 2 := by
    rw [← T.dist_eq v (z i),ringRadius_sq]
    simp only [v,T.apply_symm_apply]
    exact dist_turn_twice_sq u
  have he' := M.unit_pole_dot (hz i) dv ai
  have hr' := radial_pythagoras u
  rw [du.2] at hr'
  have hlo : 1/2 * M.d ≤ |u 2| := by linarith only [hl,hlen]
  have hhi := M.unit_radius_085 du au
  have rl : 72/100*M.d^2 ≤ ringRadius u ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hhi.le 2
    rw [sq_abs] at hsq
    linarith only [hsq,hr',sq_nonneg M.d]
  have ru : ringRadius u ^ 2 ≤ 75/100*M.d^2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hlo 2
    rw [sq_abs] at hsq
    linarith only [hsq,hr']
  have hcos : -82/100 ≤ turnCosTwice ∧ turnCosTwice ≤ -8/10 := by
    rw [turnCosTwice_eq]
    have lo := pow_le_pow_left₀ (by norm_num) ringChord_bounds.1.le 2
    have hi' := pow_le_pow_left₀ ringChord_pos.le ringChord_bounds.2.le 2
    constructor <;> linarith only [lo,hi',ringChord_sq]
  have hlt : |z i 2 * v 2| < 42/100 * M.d ^ 2 := by
    rw [abs_lt]
    have lc := mul_le_mul_of_nonneg_right hcos.1 (sq_nonneg (ringRadius u))
    have uc := mul_le_mul_of_nonneg_right hcos.2 (sq_nonneg (ringRadius u))
    constructor <;> linarith only [lc,uc,hv,he',rl,ru,sq_pos_of_pos hd]
  rw [abs_mul,← axial_norm ai,(hz i).2] at hlt
  linarith only [hlt,mul_lt_mul_of_pos_left (M.max_side_short_lower hr hs dv) hd]

theorem pentagon_diagonal (p : E) :
    dist (turn (turn p)) p ^ 2 = (4 - ringChord ^ 2) * dist (turn p) p ^ 2 := by
  rw [dist_turn_twice_sq,dist_turn_sq,turnCosTwice_eq,ringChord_sq,← mul_assoc]
  congr 1
  have hh : 4*cos72^2+2*cos72=1 := by
    unfold cos72
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  linarith

theorem no_axial_corner {u v : E} {a : ℝ} (ha : 0 < a)
    (h₁ : dist u 0 = a) (h₂ : dist v 0 = a)
    (h₃ : dist u v ^ 2 = (4 - ringChord ^ 2) * a ^ 2) :
    ¬ (Axial u ∧ Axial v) := by
  rintro ⟨au,av⟩
  have h := three_on_line (u 2) (v 2)
  rw [← axial_distance au av, ← axial_norm au, ← axial_norm av,h₁,h₂] at h
  have low := mul_lt_mul_of_pos_right
    (show 0 < ringChord^2 from sq_pos_of_pos ringChord_pos) (sq_pos_of_pos ha)
  have high := mul_lt_mul_of_pos_right
    (show ringChord^2 < 4 by linarith only [pow_le_pow_left₀ ringChord_pos.le ringChord_bounds.2.le 2])
    (sq_pos_of_pos ha)
  rcases h with he|he|he
  · rw [he] at h₃
    linarith only [h₃,low]
  all_goals
    have hz : dist u v = 0 := by linarith
    rw [hz] at h₃
    linarith only [h₃,high]

private theorem unmatched_vertex (P : Fin 5 → Prop) (hn : ∀ i, ¬ (P i ∧ P (Cycle.prev i))) :
    ∃ i, ¬ P i ∧ ¬ P (Cycle.prev i) := by
  by_contra! he
  have alt (i : Fin 5) : P (Cycle.prev i) ↔ ¬ P i :=
    ⟨fun a b => hn i ⟨b,a⟩,he i⟩
  have h0 : P 4 ↔ ¬ P 0 := alt 0
  have h1 : P 0 ↔ ¬ P 1 := alt 1
  have h2 : P 1 ↔ ¬ P 2 := alt 2
  have h3 : P 2 ↔ ¬ P 3 := alt 3
  have h4 : P 3 ↔ ¬ P 4 := alt 4
  tauto

theorem maximal_corner (h : M.NoShort) {r : E} (hr : M.MaxUnit r)
    (hl : M.d < dist (turn r) r) :
    ∃ v u w, M.UnitSite v ∧ ¬ Axial v ∧ u ∈ M.K ∧ w ∈ M.K ∧
      ¬ Axial u ∧ ¬ Axial w ∧ dist u 0 = dist (turn r) r ∧ dist w 0 = dist (turn r) r ∧
      dist u v = M.d ∧ dist w v = M.d ∧
      dist u w ^ 2 = (4 - ringChord ^ 2) * dist (turn r) r ^ 2 := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  let y := fun i : Fin 5 => F.symm ((turn^[i.val]) r)
  have eq (i : Fin 5) : F (y i) = (turn^[i.val]) r := F.apply_symm_apply _
  have mem (i) : M.UnitSite (F (y i)) := by rw [eq]; exact M.unit_rotate hr.1 i.val
  have site (i) := (M.realizes_unit hf hk (y i)).mp (mem i)
  have nx (i) : F (y (Cycle.next i)) = turn (F (y i)) := by
    rw [eq,eq]
    fin_cases i <;> first | rfl | exact (turn_iterate_five_apply r).symm
  have sc (i) : dist (turn (F (y i))) (F (y i)) = dist (turn r) r := by
    rw [dist_turn_eq_chord_mul_radius,eq,ringRadius_iterate_turn,dist_turn_eq_chord_mul_radius]
  have side (i) : dist (y (Cycle.next i)) (y i) = dist (turn r) r := by
    rw [← F.dist_eq,nx,sc]
  have pn (i : Fin 5) : Cycle.next (Cycle.prev i) = i := by fin_cases i <;> rfl
  have back (i) : dist (y (Cycle.prev i)) (y i) = dist (turn r) r := by
    rw [dist_comm]; simpa only [pn] using side (Cycle.prev i)
  have diag (i) : dist (y (Cycle.next i)) (y (Cycle.prev i)) ^ 2 =
      (4 - ringChord ^ 2) * dist (turn r) r ^ 2 := by
    have hprev := nx (Cycle.prev i)
    rw [pn] at hprev
    rw [← F.dist_eq,nx,hprev,pentagon_diagonal,sc]
  choose G hg hgk using fun i => M.frames (y i) (site i).1
  have gd (i j : Fin 5) : dist (G i (y j)) 0 = dist (y j) (y i) := by
    rw [← hg i,(G i).dist_eq]
  have symm (i j : Fin 5) (hs : dist (y i) (y j) = dist (turn r) r)
      (ax : Axial (G i (y j))) : Axial (G j (y i)) := by
    have ht := M.joint_of_frames (hg j) (hg i) (hgk j) (hgk i)
    have ax' : Axial (((G j).symm.trans (G i)) 0) := by rw [← hg j]; simp [ax]
    have hq := (M.realizes_unit (hg j) (hgk j) x).mpr ⟨hx,by rw [dist_comm,(site j).2]⟩
    exact M.side_axis_reverse h hr hl ht ax' hq (by rw [(G j).dist_eq,dist_comm,(site i).2])
      ((gd j i).trans hs)
  have atMost (i) : ¬ (Axial (G i (y (Cycle.next i))) ∧ Axial (G i (y (Cycle.prev i)))) := by
    apply no_axial_corner (M.positive.trans hl) ((gd _ _).trans (side i)) ((gd _ _).trans (back i))
    rw [(G i).dist_eq,diag]
  let P := fun i => Axial (G i (y (Cycle.next i)))
  have hn (i) : ¬ (P i ∧ P (Cycle.prev i)) := by
    rintro ⟨a,b⟩
    unfold P at b
    rw [pn] at b
    exact atMost i ⟨a,symm _ _ (back i) b⟩
  obtain ⟨i,ai,bi⟩ := unmatched_vertex P hn
  have bn : ¬ Axial (G i (y (Cycle.prev i))) := by
    intro ha
    apply bi
    unfold P
    rw [pn]
    exact symm _ _ (by rw [dist_comm,back]) ha
  have ap : ¬ Axial (F (y i)) := by
    intro ha
    have h0 : ringRadius (F (y i)) = 0 := by simp [ringRadius,ringRadiusSq,ha.1,ha.2]
    have hs := sc i
    rw [dist_turn_eq_chord_mul_radius,h0,mul_zero] at hs
    linarith [M.positive]
  have na := M.noShort_reverse_off_axis h (mem i) ap
    (M.joint_of_frames hf (hg i) hk (hgk i)) (by rw [sc]; exact hl)
  have nv : ¬ Axial (G i x) := by
    intro a
    apply na
    rw [← hf]
    simpa only [IsometryEquiv.trans_apply,F.symm_apply_apply]
  have vis (j) (hj : dist (y j) (y i) = dist (turn r) r) : G i (y j) ∈ M.K := by
    rw [← hgk i]
    exact ⟨_,⟨(site j).1,hj.le.trans (M.noShort_ring_visible h hr.1.2)⟩,rfl⟩
  refine ⟨G i x,G i (y (Cycle.next i)),G i (y (Cycle.prev i)),
    (M.realizes_unit (hg i) (hgk i) x).mpr ⟨hx,by rw [dist_comm,(site i).2]⟩,nv,
    vis _ (side i), vis _ (back i),ai,bn,(gd _ _).trans (side i),(gd _ _).trans (back i),
    ?_,?_,?_⟩
  · rw [(G i).dist_eq,(site _).2]
  · rw [(G i).dist_eq,(site _).2]
  · rw [(G i).dist_eq,diag]

end Fivefold.Model
