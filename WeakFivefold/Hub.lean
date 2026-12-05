module

public import WeakFivefold.Contact
public import WeakFivefold.ColumnShell

@[expose] public section

/-! A frame-independent description of an icosahedral center incident to
a marked site. Three consecutive neighbors determine that center. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

def Hub (x c : E) : Prop :=
  x ∈ M.X ∧ ∃ a b e, a ∈ M.X ∧ b ∈ M.X ∧ e ∈ M.X ∧
    dist a x = M.d ∧ dist b x = M.d ∧ dist e x = M.d ∧
    dist a b = M.d ∧ dist e b = M.d ∧ a ≠ e ∧
    dist a c = dist x c ∧ dist b c = dist x c ∧ dist e c = dist x c

private theorem sum_bisector {b c : E} (h : dist b c = dist (0:E) c) :
    2*(horizontalDot b c+b 2*c 2) = dist b 0^2 := by
  have hh := congrArg (fun t : ℝ => t^2) h
  rw [dist_sq_xyz, dist_sq_xyz] at hh
  rw [dist_sq_xyz]
  simp only [PiLp.zero_apply,sub_zero] at hh ⊢
  unfold horizontalDot
  linarith

private theorem center_of_triple (hs : M.UnitSides) {b c : E} (hb : M.UnitSite b) (ab : ¬ Axial b)
    (h : dist b c = dist (0:E) c) (h₁ : dist (turn b) c = dist (0:E) c)
    (h₂ : dist ((turn^[4]) b) c = dist (0:E) c) : c = pairCenter 0 (icoPole b) := by
  have d := sum_bisector h
  have d₁ := sum_bisector h₁
  have d₂ := sum_bisector h₂
  rw [hb.2] at d
  rw [horizontal_dot_turn,turn_apply_two,(show dist (turn b) 0 = M.d from (M.unit_rotate hb 1).2)] at d₁
  rw [horizontal_dot_turn_inverse,turn_iterate_third,(M.unit_rotate hb 4).2] at d₂
  have dd : horizontalDot b c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr cos72_lt_one.ne')
    linarith only [d,d₁,d₂]
  have de : horizontalDet b c = 0 := by
    apply mul_left_cancel₀ sin72_pos.ne'
    linarith only [d₁,d₂]
  have ax : Axial c := by
    have he := horizontal_lagrange b c
    rw [dd,de,mul_pow,ringRadius_sq c] at he
    have hr : 0 < ringRadius b := (div_pos M.positive ringChord_pos).trans_le (M.ring_radius_ge hb.1 ab)
    have hz : ringRadiusSq c = 0 := (mul_eq_zero.mp (show ringRadius b ^ 2 * ringRadiusSq c = 0
      by linarith only [he])).resolve_left (sq_pos_of_pos hr).ne'
    unfold ringRadiusSq at hz
    exact ⟨by nlinarith [sq_nonneg (c 1)],by nlinarith [sq_nonneg (c 0)]⟩
  rw [dd] at d
  have nb : b 2 ≠ 0 := abs_pos.mp ((half_pos M.positive).trans (M.contact_height hs hb))
  ext i
  fin_cases i
  · simp [pairCenter,icoPole,ax.1]
  · simp [pairCenter,icoPole,ax.2]
  · simp only [pairCenter,PiLp.smul_apply,zero_add,smul_eq_mul]
    change c 2 = (2:ℝ)⁻¹ * ((3 + 2*cos72)*b 2)
    apply mul_left_cancel₀ nb
    linarith only [d,M.contact_height_sq hs hb ab]

theorem hub_frame (hs : M.UnitSides) {x c : E} (hc : M.Hub x c)
    {F : E ≃ᵢ E} (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) :
    ∃ p, M.UnitSite p ∧ ¬ Axial p ∧ F c = pairCenter 0 (icoPole p) := by
  obtain ⟨_,a,b,e,ha,hb,he,da,db,de,ab,eb,ane,ca,cb,ce⟩ := hc
  have ua := (M.realizes_unit hf hk a).mpr ⟨ha,da⟩
  have ub := (M.realizes_unit hf hk b).mpr ⟨hb,db⟩
  have ue := (M.realizes_unit hf hk e).mpr ⟨he,de⟩
  obtain ⟨np,s⟩ := (M.contact_iff hs ub ua).mp ((F.dist_eq a b).trans ab)
  obtain ⟨_,t⟩ := (M.contact_iff hs ub ue).mp ((F.dist_eq e b).trans eb)
  have eq (z : E) (hz : dist z c = dist x c) : dist (F z) (F c) = dist (0:E) (F c) := by
    simpa only [hf,F.dist_eq] using
      (show dist (F z) (F c) = dist (F x) (F c) by rw [F.dist_eq,F.dist_eq,hz])
  refine ⟨F b,ub,np,M.center_of_triple hs ub np (eq b cb) ?_ ?_⟩
  all_goals
    rcases s with s|s <;> rcases t with t|t <;>
      first | exact (ane (F.injective (s.trans t.symm))).elim |
        rw [← s]; exact eq a ca | rw [← t]; exact eq e ce

theorem hub_radius (hs : M.UnitSides) {x c : E} (hc : M.Hub x c) :
    dist x c = Icosa.circumradius * M.d := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  obtain ⟨p,hp,ap,dp⟩ := M.hub_frame hs hc hf hk
  rw [← F.dist_eq,hf,dp]
  exact M.icoVertices_radius hs hp ap (Or.inl (Set.mem_insert _ _))

private theorem hub_cap (hs : M.UnitSides) {p c : E} (hp : M.UnitSite p)
    (ap : ¬ Axial p) (g : E → E) (hg : Isometry g) (h : ∀ z ∈ insert 0 (pentagon p),
      g z ∈ M.X ∧ dist (g z) c = Icosa.circumradius * M.d) :
    ∀ z ∈ insert 0 (pentagon p), M.Hub (g z) c := by
  have h0 := h 0 (Set.mem_insert _ _)
  have aux (b : E) (hb : b ∈ pentagon p) :
      M.Hub (g 0) c ∧ M.Hub (g b) c := by
    have ub : M.UnitSite b ∧ ¬ Axial b := by
      obtain ⟨i,rfl⟩ := hb
      exact ⟨M.unit_rotate hp i.val,M.contact_iterate_off hs hp ap i.val⟩
    let a := turn b
    let e := (turn^[4]) b
    have ha : a ∈ pentagon p := pentagon_transitive (show a ∈ pentagon b from ⟨1,rfl⟩) hb
    have he : e ∈ pentagon p := pentagon_transitive (show e ∈ pentagon b from ⟨4,rfl⟩) hb
    have va := h a (Set.mem_insert_of_mem _ ha)
    have vb := h b (Set.mem_insert_of_mem _ hb)
    have ve := h e (Set.mem_insert_of_mem _ he)
    have da : dist (g a) (g 0) = M.d := (hg.dist_eq _ _).trans (M.unit_rotate ub.1 1).2
    have db : dist (g b) (g 0) = M.d := (hg.dist_eq _ _).trans ub.1.2
    have de : dist (g e) (g 0) = M.d := (hg.dist_eq _ _).trans (M.unit_rotate ub.1 4).2
    have ab : dist (g a) (g b) = M.d := (hg.dist_eq _ _).trans (hs ub.1 ub.2)
    have eb : dist (g e) (g b) = M.d := (hg.dist_eq _ _).trans
      ((M.contact_iff hs ub.1 (M.unit_rotate ub.1 4)).mpr ⟨ub.2,Or.inr rfl⟩)
    have ne : g a ≠ g e := hg.injective.ne
      ((turn_orbit_injective ub.2).ne (by decide : (1:Fin 5) ≠ 4))
    exact ⟨⟨h0.1,_,_,_,va.1,vb.1,ve.1,da,db,de,ab,eb,ne,
      va.2.trans h0.2.symm,vb.2.trans h0.2.symm,ve.2.trans h0.2.symm⟩,
      ⟨vb.1,_,_,_,va.1,h0.1,ve.1,ab,(dist_comm _ _).trans db,eb,da,de,ne,
      va.2.trans vb.2.symm,h0.2.trans vb.2.symm,ve.2.trans vb.2.symm⟩⟩
  rintro z (rfl|hz)
  · exact (aux p ⟨0,rfl⟩).1
  · exact (aux _ hz).2

theorem hub_all (hs : M.UnitSides) {x : E} {F : E ≃ᵢ E}
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p) :
    ∀ v ∈ icoSet F p, M.Hub v (icoCenter F p) := by
  obtain ⟨_,mem,rad⟩ := M.icosahedron_at hs hk hp ap
  have h (z : E) (hz : z ∈ icoVertices p) :
      F.symm z ∈ M.X ∧ dist (F.symm z) (icoCenter F p) = Icosa.circumradius * M.d :=
    ⟨mem ⟨_,hz,rfl⟩,rad _ ⟨_,hz,rfl⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  rcases hz with hu|⟨w,hw,rfl⟩
  · exact M.hub_cap hs hp ap F.symm F.symm.isometry (fun t a => h t (Or.inl a)) z hu
  · have hi : Isometry (fun t => F.symm (icoPole p - t)) := by
      refine Isometry.of_dist_eq fun a b => ?_
      rw [F.symm.dist_eq,dist_sub_left]
    exact M.hub_cap hs hp ap _ hi (fun t a => h _ (Or.inr ⟨_,a,rfl⟩)) w hw

theorem hub_at (hs : M.UnitSides) {x : E} {F : E ≃ᵢ E} (hf : F x = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p) : M.Hub x (icoCenter F p) :=
  M.hub_all hs hk hp ap x ⟨0,Or.inl (Set.mem_insert _ _),by rw [← hf,F.symm_apply_apply]⟩

end Fivefold.Model
