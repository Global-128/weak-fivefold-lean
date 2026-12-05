module

public import WeakFivefold.External
public import WeakFivefold.RingAxial

@[expose] public section

/-! B6. Two nearest sites in a second icosahedron are adjacent. We use
the midpoint of the two sites and support at the exact inradius. -/
noncomputable section
namespace Fivefold.Model
namespace Exterior
variable {M : Model} (A : M.Exterior)
include A

theorem shared_nearest_bound {x c y z d : E} (hc : M.Hub x c)
    (hy : M.Hub y d) (hz : M.Hub z d) (hne : c ≠ d)
    (dy : dist y x = A.b) (dz : dist z x = A.b) : dist y z ^ 2 ≤ 4/3*M.d^2 := by
  obtain ⟨F,hf,hk⟩ := M.frames y hy.1
  have he := A.unique hy (M.hub_at A.sides hf hk A.unit A.off)
  obtain ⟨v,hv,hb⟩ := M.ico_vertex_bound A.sides A.unit A.off F x
  have hu := M.hub_all A.sides hk A.unit A.off v hv
  rw [← he] at hb hu
  have hs := (pow_le_pow_left₀ A.positive.le (A.separated hu hc hne.symm) 2).trans hb
  have h₁ := center_sq y z x
  have h₂ := center_sq y z d
  rw [dist_comm x y,dist_comm x z,dy,dz] at h₁
  rw [dist_comm d y,dist_comm d z,M.hub_radius A.sides hy,M.hub_radius A.sides hz] at h₂
  have hR : (Icosa.circumradius*M.d)^2 = (Icosa.inradius*M.d)^2 + M.d^2/3 := by
    linarith only [congrArg (fun t => t*M.d^2) Icosa.radius_identity]
  have hL := A.external_radius hy hc hne.symm
  rw [M.hub_radius A.sides hy,dist_comm x d] at hL
  have hp : dist d (pairCenter y z) ≤ Icosa.circumradius*M.d := by
    apply (sq_le_sq₀ dist_nonneg (mul_pos Icosa.circumradius_pos M.positive).le).mp
    linarith only [h₂,sq_nonneg (dist y z)]
  have hu' : dist d x - dist d (pairCenter y z) ≤ dist x (pairCenter y z) := by
    linarith only [dist_triangle_right d x (pairCenter y z)]
  have ht := pow_le_pow_left₀ (sub_nonneg.mpr (hp.trans hL.le)) hu' 2
  have hD : 0 < dist d x := (mul_pos Icosa.circumradius_pos M.positive).trans hL
  have hlow : Icosa.inradius*M.d ≤ dist d (pairCenter y z) := by
    apply le_of_mul_le_mul_left _ hD
    linarith only [hs,h₁,h₂,hR,ht]
  have hi : 0 < Icosa.inradius := by linarith only [Icosa.inradius_bounds.1]
  linarith only [pow_le_pow_left₀ (mul_pos hi M.positive).le hlow 2,hR,h₂]

theorem shared_nearest {x c y z d : E} (hc : M.Hub x c)
    (hy : M.Hub y d) (hz : M.Hub z d) (hne : c ≠ d)
    (dy : dist y x = A.b) (dz : dist z x = A.b) (h : y ≠ z) : dist y z = M.d := by
  have hd := M.positive
  have hs := A.shared_nearest_bound hc hy hz hne dy dz
  have hl := M.noShort_separation A.ns hz.1 hy.1 h
  have hu : dist z y ≤ 2*coveringRadius M.X := by
    apply le_trans _ (M.noShort_chord_visible A.ns)
    rw [dist_comm]
    apply (sq_le_sq₀ dist_nonneg (mul_pos ringChord_pos hd).le).mp
    rw [mul_pow]
    linarith only [hs,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) ringChord_bounds.1.le 2) (sq_nonneg M.d),sq_nonneg M.d]
  obtain ⟨F,hf,hk⟩ := M.frames y hy.1
  let q := F z
  have hq : q ∈ M.K := by rw [← hk]; exact ⟨z,⟨hz.1,hu⟩,rfl⟩
  have eq : dist q 0 = dist y z := by rw [← hf]; exact (F.dist_eq _ _).trans (dist_comm _ _)
  have ax : Axial (F d) := by rw [A.center hy hf hk];simp [C,Axial,pairCenter,icoPole]
  have hsame : dist q (F d) = dist (0:E) (F d) := by
    rw [← hf]
    change dist (F z) (F d) = dist (F y) (F d)
    rw [F.dist_eq,F.dist_eq,M.hub_radius A.sides hy,M.hub_radius A.sides hz]
  have hp : dist q 0 ^2 = 2*(q 2 * F d 2) := by
    have he := congrArg (fun t : ℝ => t^2) hsame
    rw [dist_sq_xyz,dist_sq_xyz,ax.1,ax.2] at he
    rw [dist_sq_xyz]
    simp only [PiLp.zero_apply] at he ⊢
    linarith only [he]
  have nq : ¬ Axial q := by
    intro a
    have non : q ≠ 0 := dist_pos.mp (by rw [eq];exact hd.trans_le hl)
    have et := axial_bisector a non (by rw [dist_comm,dist_comm (F d) q]; exact hsame.symm :
      dist (F d) 0 = dist (F d) q)
    have hc' : dist (F d) 0 = Icosa.circumradius*M.d := by
      rw [dist_comm,← hf,F.dist_eq,M.hub_radius A.sides hy]
    have eh : dist q 0 = 2*(Icosa.circumradius*M.d) := by
      rw [← hc',axial_norm ax,et,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),axial_norm a]
      ring
    have hlo : 9/10 < Icosa.circumradius^2 := by
      rw [Icosa.circumradius_sq]
      linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 22/10)).2 (by norm_num : ((22:ℝ)/10)^2<5)]
    rw [← eq,eh] at hs
    linarith only [hs,mul_lt_mul_of_pos_right hlo (sq_pos_of_pos hd),sq_pos_of_pos hd]
  by_contra ne
  have hg := M.noShort_azimuth A.ns A.unit hq (fun e => ne (eq.symm.trans e))
  have hC : F d 2 = (2:ℝ)⁻¹ * ((3+2*cos72)*A.p 2) := by
    rw [A.center hy hf hk]
    simp [C,pairCenter,icoPole]
  rw [hC,eq] at hp
  have ht : M.d^2/4 ≤ A.p 2*q 2 := by
    have hc' : cos72 < 1/2 := by
      unfold cos72
      linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ)≤5) (by norm_num : (0:ℝ)≤3)).mpr (by norm_num)]
    have sp : 0 < A.p 2*q 2 := by
      apply pos_of_mul_pos_right _ (by linarith [cos72_pos] : (0:ℝ)≤3+2*cos72)
      linarith only [hp,sq_pos_of_pos (hd.trans_le hl)]
    linarith only [mul_lt_mul_of_pos_right hc' sp,hp,pow_le_pow_left₀ hd.le hl 2]
  have lr := M.radius_floor_085 A.unit.1 A.off
  have lq := M.radius_floor_085 hq nq
  have low := mul_le_mul (mul_le_mul cos36_lower lr.le (by positivity) cos36_pos.le)
    lq.le (by positivity) (mul_nonneg cos36_pos.le (Real.sqrt_nonneg _))
  rw [eq] at hg
  linarith only [hg,low,hs,ht,sq_pos_of_pos hd]

end Exterior

end Fivefold.Model
