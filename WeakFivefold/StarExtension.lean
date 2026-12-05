module

public import WeakFivefold.FiniteStar

@[expose] public section

/-! A local matching propagates under two explicit isometries. Only finitely
many applications are used. There is no assumption about a global symmetry. -/
noncomputable section
namespace Fivefold.FiniteStar
open Real Fivefold.Coordinates Fivefold.Model

variable {M : Model} {x y p : E} {F : E ≃ᵢ E} {L c s b : ℝ}

private theorem height_same {u v a : E} (ha : Axial a) (hn : a ≠ 0)
    (h₁ : dist u 0 = dist v 0) (h₂ : dist u a = dist v a) : u 2 = v 2 := by
  have hp := dist_pos.mpr hn
  rw [axial_norm ha] at hp
  apply mul_right_cancel₀ (abs_pos.mp hp)
  have e := congrArg (fun t : ℝ => t^2) h₁
  have g := congrArg (fun t : ℝ => t^2) h₂
  simp only [dist_sq_xyz,PiLp.zero_apply,ha.1,ha.2] at e g
  linarith only [e,g]

theorem rotate_site (hx : M.Partners (F x) (F y)) (ax : Axial x) (ay : Axial y)
    (hp : F p ∈ M.X) (hu : dist (F p) (F x) = M.d) : F (turn p) ∈ M.X := by
  obtain ⟨G,hg,hk⟩ := M.frames _ hx.1
  have hy := (M.realizes_short hx.1 hg hk (F y)).mpr
    ⟨hx.2.1,hx.2.2.1.symm,by rw [dist_comm]; exact hx.2.2.2⟩
  let T := F.trans G
  have tx : T x = 0 := hg
  have ty : Axial (T y) := M.short_axis _ hy.1 hy.2.2
  have ne : x ≠ y := fun e => hx.2.2.1 (congrArg F e)
  have fix (z : E) (hz : Axial z) : turn z = z := by
    ext i
    fin_cases i <;> simp [turn_apply_zero,turn_apply_one,turn_apply_two,hz.1,hz.2]
  have h0 : dist (T (turn p)) 0 = dist (T p) 0 := by
    rw [← tx,T.dist_eq,T.dist_eq]
    simpa only [fix x ax] using turn_isometry.dist_eq p x
  have h1 : dist (T (turn p)) (T y) = dist (T p) (T y) := by
    rw [T.dist_eq,T.dist_eq]
    simpa only [fix y ay] using turn_isometry.dist_eq p y
  have hz := height_same ty (show T y ≠ 0 from hy.2.1) h0 h1
  have ht : ringRadius (T (turn p)) = ringRadius (T p) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
    have he := congrArg (fun t : ℝ => t^2) h0
    simp only [dist_sq_xyz,PiLp.zero_apply,hz,sub_zero] at he
    change ringRadius _ ^ 2 = ringRadius _ ^ 2
    rw [ringRadius_sq,ringRadius_sq,ringRadiusSq,ringRadiusSq]
    linarith
  have rad : ringRadius (T p) = ringRadius p := by
    have he := vertical_radius T tx ty ne (ax.1.trans ay.1.symm) (ax.2.trans ay.2.symm) p
    rw [ax.1,ax.2,sub_zero,sub_zero] at he
    exact (sq_eq_sq₀ (show 0 ≤ ringRadius (T p) from Real.sqrt_nonneg _)
      (show 0 ≤ ringRadius p from Real.sqrt_nonneg _)).mp (he.trans (ringRadius_sq p).symm)
  have hd : dist (T (turn p)) (T p) = ringChord * ringRadius (T p) := by
    rw [T.dist_eq,dist_turn_eq_chord_mul_radius,rad]
  have hu' : M.UnitSite (T p) := (M.realizes_unit hg hk _).mpr ⟨hp,hu⟩
  suffices ht' : M.UnitSite (T (turn p)) from ((M.realizes_unit hg hk _).mp ht').1
  rcases lt_or_eq_of_le (show 0 ≤ ringRadius (T p) from Real.sqrt_nonneg _) with h|h
  · rcases adjacent_choice h hz ht hd with e|e
    · rw [e]; exact M.unit_rotate hu' 1
    · rw [e]; exact M.unit_rotate hu' 4
  · rw [← h,mul_zero] at hd
    rwa [dist_eq_zero.mp hd]

def tip (b : ℝ) : E := canon 0 0 (b/2)

theorem turn_tip (b : ℝ) : turn (tip b) = tip b := by
  ext i
  fin_cases i <;> simp [tip,canon,turn_apply_zero,turn_apply_one,turn_apply_two]

theorem tip_center (b : ℝ) : pairCenter (tip (-b)) (tip b) = 0 := by
  ext i
  fin_cases i <;> simp [pairCenter,tip,canon,PiLp.smul_apply,PiLp.add_apply]; ring

structure Flag (M : Model) (b L c s : ℝ) (F : E ≃ᵢ E) : Prop where
  first : M.Partners (F (tip (-b))) (F (tip b))
  second : M.Partners (F (jump L c s (tip (-b)))) (F (jump L c s (tip b)))
  left : dist (F (jump L c s (tip (-b)))) (F (tip (-b))) = M.d
  right : dist (F (jump L c s (tip b))) (F (tip b)) = M.d

theorem Flag.reverse (g : Flag M b L c s F) (hc : c^2+s^2=1) :
    Flag M b L c s ((halfTurn L c s hc).trans F) := by
  have e (p : E) : ((halfTurn L c s hc).trans F) p = F (jump L c s p) := rfl
  refine ⟨g.second,?_,?_,?_⟩
  · rw [e,e,jump_twice hc,jump_twice hc]; exact g.first
  · rw [e,e,jump_twice hc,dist_comm]; exact g.left
  · rw [e,e,jump_twice hc,dist_comm]; exact g.right

theorem Flag.rotate (g : Flag M b L c s F) :
    Flag M b L c s (turnEquiv.trans F) := by
  have e (p : E) : (turnEquiv.trans F) p = F (turn p) := rfl
  have hp := rotate_site g.first (by exact ⟨rfl,rfl⟩) (by exact ⟨rfl,rfl⟩) g.second.1 g.left
  have hq := rotate_site (M.partners_symm g.first) (by exact ⟨rfl,rfl⟩)
    (by exact ⟨rfl,rfl⟩) g.second.2.1 g.right
  have hd (p q : E) : dist ((turnEquiv.trans F) p) ((turnEquiv.trans F) q) = dist (F p) (F q) := by
    rw [(turnEquiv.trans F).dist_eq,F.dist_eq]
  refine ⟨?_,⟨hp,hq,?_,?_⟩,?_,?_⟩
  · rw [e,e,turn_tip,turn_tip]; exact g.first
  · exact dist_pos.mp (by rw [hd]; exact dist_pos.mpr g.second.2.2.1)
  · rw [hd]; exact g.second.2.2.2
  · rw [hd]; exact g.left
  · rw [hd]; exact g.right

theorem Flag.center (g : Flag M b L c s F) : M.IsCenter (F 0) := by
  exact ⟨_,_,g.first,by rw [← map_center,tip_center]⟩

theorem no_small_flag (h : M.Dimer) {a : E} (ha : M.Short a)
    (gap : dist a 0 ^ 2 ≤ 618/1000*M.d^2) (hc : c^2+s^2=1) (hc0 : 0 ≤ c)
    (hl : 0 < L) (le : L ≤ M.d) (g : Flag M b L c s F) : False := by
  let P := fun p : E => ∀ G : E ≃ᵢ E, Flag M b L c s G → M.IsCenter (G p)
  have t : ∀ p, P p → P (jump L c s p) := fun _ hp G hg => hp _ (hg.reverse hc)
  have r : ∀ p, P p → P (turn p) := fun _ hp G hg => hp _ hg.rotate
  have e : P (canon L 0 0) := by
    have he : jump L c s 0 = canon L 0 0 := by simp [jump]
    rw [← he]
    exact t 0 (fun G hg => hg.center)
  obtain ⟨p,q,hp,hq,hne,d⟩ := close_centers hc hc0 hl e r t
  have hs := M.centers_separated h ha (hp F g) (hq F g) (F.injective.ne hne)
  rw [F.dist_eq] at hs
  linarith only [hs,d,pow_le_pow_left₀ hl.le le 2,gap,
    sq_pos_of_pos M.positive]

end Fivefold.FiniteStar
