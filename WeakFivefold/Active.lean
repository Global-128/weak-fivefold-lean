module

public import WeakFivefold.FlagFrame

@[expose] public section

/-! A short matching with equal cross distances gives the geometric flag
used in the finite midpoint argument. -/
noncomputable section
namespace Fivefold.Model
open Fivefold.FiniteStar
variable (M : Model)

theorem no_small_match (h : M.Dimer) {a : E} (ha : M.Short a)
    (gap : dist a 0 ^ 2 ≤ 618/1000*M.d^2) {x y z w : E}
    (xy : M.Partners x y) (zw : M.Partners z w) (hx : dist z x = M.d)
    (hy : dist w y = M.d) (cross : dist z y = dist w x) (far : M.d < dist w x) : False := by
  obtain ⟨F,hf,hk⟩ := M.frames x xy.1
  have fy : F y = a := h.unique ((M.realizes_short xy.1 hf hk y).mpr
    ⟨xy.2.1,xy.2.2.1.symm,by rw [dist_comm];exact xy.2.2.2⟩) ha
  have hb := dist_pos.mpr ha.2.1
  let m := pairCenter z w
  let L := dist m (pairCenter x y)
  have em : dist m x = dist m y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    have f := center_sq z w x
    have g := center_sq z w y
    rw [dist_comm x z,dist_comm x w,hx,dist_comm x (pairCenter z w)] at f
    rw [dist_comm y z,dist_comm y w,hy,cross,dist_comm y (pairCenter z w)] at g
    unfold m
    linarith only [f,g]
  have hl : 0 < L := by
    have e := pairCenter_sq_identity z w x y
    rw [M.partners_length h ha zw,M.partners_length h ha xy,hx,hy,cross] at e
    apply dist_pos.mpr
    intro he
    change pairCenter z w = pairCenter x y at he
    rw [he,dist_self] at e
    linarith only [e,gap,sq_pos_of_pos M.positive,sq_nonneg (dist w x)]
  have em' : dist (F m) 0 = dist (F m) a := by
    rw [← hf,← fy,F.dist_eq,F.dist_eq,em]
  have lm : dist (F m) (pairCenter 0 a) = L := by
    rw [← hf,← fy,← map_center,F.dist_eq]
  obtain ⟨G,gx,gy,gm⟩ := midpoint_frame (M.short_axis _ ha.1 ha.2.2) rfl hb em' lm hl
  let U := F.trans G
  have ux : U x = tip (-dist a 0) := by simp only [U,IsometryEquiv.trans_apply,hf,gx]
  have uy : U y = tip (dist a 0) := by simp only [U,IsometryEquiv.trans_apply,fy,gy]
  have eh : pairCenter (U z) (U w) = Fivefold.Coordinates.canon L 0 0 := by
    rw [← map_center];exact gm
  obtain ⟨le,c,s,hc,hc0,ez,ew⟩ := match_shape hb hl eh (d := M.d)
    (by rw [← ux,U.dist_eq,hx]) (by rw [← uy,U.dist_eq,hy])
    (by rw [← ux,U.dist_eq];exact far) (by rw [U.dist_eq];exact M.partners_length h ha zw)
  apply no_small_flag h ha gap hc hc0 hl le (F := U.symm) (b := dist a 0)
  constructor
  · rwa [← ux,← uy,U.symm_apply_apply,U.symm_apply_apply]
  · rwa [ez,ew,U.symm_apply_apply,U.symm_apply_apply]
  · rwa [ez,← ux,U.symm_apply_apply,U.symm_apply_apply]
  · rwa [ew,← uy,U.symm_apply_apply,U.symm_apply_apply]

private theorem opposite_coordinates {p q a : E} (ax : Axial a) (an : a ≠ 0)
    (eq : dist p 0 = dist q a) (cross : dist p a = dist q 0) :
    q 2 = a 2 - p 2 ∧ ringRadius q = ringRadius p := by
  have hu := congrArg (fun t : ℝ => t^2) eq
  have hv := congrArg (fun t : ℝ => t^2) cross
  simp only [dist_sq_xyz,PiLp.zero_apply,ax.1,ax.2,sub_zero] at hu hv
  have hn := dist_pos.mpr an
  rw [axial_norm ax] at hn
  have hz : q 2 = a 2 - p 2 := by
    apply mul_right_cancel₀ (abs_pos.mp hn)
    linarith only [hu,hv]
  refine ⟨hz,?_⟩
  rw [hz] at hu
  apply (sq_eq_sq₀ (show 0 ≤ ringRadius q from Real.sqrt_nonneg _)
    (show 0 ≤ ringRadius p from Real.sqrt_nonneg _)).mp
  rw [ringRadius_sq,ringRadius_sq,ringRadiusSq,ringRadiusSq]
  linarith only [hu]

theorem opposite_near {p a q : E} (ha : M.Short a) (hp : M.UnitSite p)
    (hq : dist q a = M.d) (cross : dist p a = dist q 0)
    (small : (dist a 0 + 2*|p 2|)^2 + 382/1000*M.d^2 < M.d^2) :
    ∃ u, M.UnitSite u ∧ dist u a = dist q 0 ∧ dist u q < M.d := by
  have ax := M.short_axis _ ha.1 ha.2.2
  obtain ⟨hz,hr⟩ := opposite_coordinates ax ha.2.1 (hp.2.trans hq.symm) cross
  obtain ⟨i,hi⟩ := exists_turn_horizontal_dot_ge p q
  let u := (turn^[i.val]) p
  have hu : M.UnitSite u := M.unit_rotate hp i.val
  have hu2 : u 2 = p 2 := turn_iterate_third p i.val
  have hux : dist u a = dist q 0 := by
    rw [← cross]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [M.unit_partner_distance_sq ha hu,M.unit_partner_distance_sq ha hp,hu2]
  refine ⟨u,hu,hux,(sq_lt_sq₀ dist_nonneg M.positive.le).mp ?_⟩
  have hr' : ringRadius p ^ 2 ≤ M.d^2 := by nlinarith [M.unit_radius_identity hp]
  rw [hr] at hi
  have hd : 809 / 1000 * ringRadius p ^ 2 ≤ horizontalDot u q := by
    rw [sq,← mul_assoc]
    have h₀ : 0 ≤ ringRadius p := Real.sqrt_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cos36_lower h₀) h₀) hi
  have zle : |u 2 - q 2| ≤ dist a 0 + 2*|p 2| := by
    rw [hu2,hz,axial_norm ax,abs_le]
    constructor <;> linarith [le_abs_self (p 2),neg_le_abs (p 2),le_abs_self (a 2),neg_le_abs (a 2)]
  have zsq := pow_le_pow_left₀ (abs_nonneg _) zle 2
  rw [sq_abs] at zsq
  have up : u 0 ^ 2 + u 1 ^ 2 = ringRadius p ^ 2 := by
    rw [← ringRadius_iterate_turn p i.val,ringRadius_sq];rfl
  have qp : q 0 ^ 2 + q 1 ^ 2 = ringRadius p ^ 2 := by rw [← hr,ringRadius_sq]; rfl
  rw [dist_sq_xyz]
  unfold horizontalDot at hd
  linarith only [small,zsq,up,qp,hd,hr']

theorem dimer_active_bound (h : M.Dimer) {a p : E} (ha : M.Short a) (hp : M.UnitSite p)
    {b : ℝ} (hb : |p 2| ≤ M.d*b) :
    1 ≤ (dist a 0 / M.d + 2*b)^2 + 382/1000 := by
  by_contra! hlt
  have hd := M.positive
  have small : (dist a 0 + 2*|p 2|)^2 + 382/1000*M.d^2 < M.d^2 := by
    have e := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hd)
    rw [mul_add,← mul_pow,mul_add,mul_div_cancel₀ _ hd.ne'] at e
    have le : dist a 0 + 2*|p 2| ≤ dist a 0 + M.d * (2*b) := by linarith
    linarith only [e,pow_le_pow_left₀ (by positivity) le 2]
  have gap : dist a 0 ^ 2 ≤ 618/1000*M.d^2 := by
    have le : dist a 0 ≤ dist a 0 + 2*|p 2| := by linarith [abs_nonneg (p 2)]
    linarith only [small,pow_le_pow_left₀ dist_nonneg le 2]
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  let y := F.symm a
  have fy : F y = a := F.apply_symm_apply _
  have hy := (M.realizes_short hx hf hk y).mp (by rwa [fy])
  obtain ⟨G,hg,hl⟩ := M.frames y hy.1
  have gx : G x = a := h.unique ((M.realizes_short hy.1 hg hl x).mpr
    ⟨hx,hy.2.1.symm,by rw [dist_comm];exact hy.2.2⟩) ha
  let w := G.symm p
  have gw : G w = p := G.apply_symm_apply _
  have hw := (M.realizes_unit hg hl w).mp (by rwa [gw])
  have hq : dist (F w) a = M.d := by rw [← fy,F.dist_eq,hw.2]
  have he : dist p a = dist (F w) 0 := by rw [← hf,F.dist_eq,← G.dist_eq w x,gw,gx]
  have far : M.d < dist w x := by
    rw [← G.dist_eq w x,gw,gx]
    exact (M.unit_partner_separation h ha hp).lt_of_ne (fun e => M.no_bisector_site h ha p ⟨hp,e.symm⟩)
  obtain ⟨u,hu,eu,du⟩ := M.opposite_near ha hp hq he small
  let z := F.symm u
  have fz : F z = u := F.apply_symm_apply _
  have hz := (M.realizes_unit hf hk z).mp (by rwa [fz])
  have ne : z ≠ w := fun e => far.ne (by rw [← e,hz.2])
  have zw : M.Partners z w :=
    ⟨hz.1,hw.1,ne,by rw [← F.dist_eq z w,fz]; exact du⟩
  exact M.no_small_match h ha gap (M.partners_symm ⟨hy.1,hx,hy.2⟩) zw hz.2 hw.2
    (by rw [← F.dist_eq z y,← F.dist_eq w x,fz,fy,hf,eu]) far

end Fivefold.Model
