module

public import WeakFivefold.External
public import WeakFivefold.Receive

@[expose] public section

/-! Projection bounds and the incidence count for nearest exterior orbits. -/
noncomputable section
namespace Fivefold.Model.Exterior
variable {M : Model} (A : M.Exterior)

theorem scale : 1 < A.b / M.d :=
  (lt_div_iff₀ M.positive).mpr (by simpa using A.strict)

theorem base_radius : ringRadius A.p = Cone.B * M.d := by
  have he := A.sides A.unit A.off
  rw [dist_turn_eq_chord_mul_radius] at he
  rw [Cone.B_eq,← he,← mul_assoc,one_div,inv_mul_cancel₀ ringChord_pos.ne',one_mul]

theorem base_height : |A.p 2| = Cone.H * M.d := by
  have he := M.unit_radius_identity A.unit
  rw [A.base_radius] at he
  apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg Cone.Hpos.le M.positive.le)).mp
  rw [sq_abs]
  linarith only [he,congrArg (fun t : ℝ => t * M.d^2) Cone.circle]

theorem side_bounds {q : E} (hq : A.Near q) (hch : A.b ≤ dist (turn q) q) :
    Cone.B * A.b ≤ ringRadius q ∧ |q 2| ≤ Cone.H * A.b := by
  have hr : Cone.B * A.b ≤ ringRadius q := by
    rw [dist_turn_eq_chord_mul_radius] at hch
    rw [Cone.B_eq,one_div,inv_mul_le_iff₀ ringChord_pos]
    exact hch
  refine ⟨hr,(sq_le_sq₀ (abs_nonneg _) (mul_nonneg Cone.Hpos.le A.positive.le)).mp ?_⟩
  have h₁ := pow_le_pow_left₀ (mul_nonneg Cone.Bpos.le A.positive.le) hr 2
  rw [ringRadius_sq,ringRadiusSq] at h₁
  have h₂ := dist_sq_xyz q 0
  rw [hq.2.2] at h₂
  simp only [PiLp.zero_apply] at h₂
  rw [sq_abs]
  linarith only [h₁,h₂,congrArg (fun t : ℝ => t * A.b^2) Cone.circle]

theorem side_projection {q : E} (hq : A.Near q) :
    cos36 * ringRadius A.p * ringRadius q + A.p 2 * q 2 ≤ M.d^2/2 := by
  obtain ⟨j,hj⟩ := exists_turn_horizontal_dot_ge A.p q
  let v := (turn^[j.val]) A.p
  have hv := M.unit_rotate A.unit j.val
  have av := M.contact_iterate_off A.sides A.unit A.off j.val
  have hd := pow_le_pow_left₀ A.positive.le (A.near_ring_sep hq hv av) 2
  have hu : dist v 0 ^ 2 = M.d^2 := congrArg (fun t : ℝ => t^2) hv.2
  have hw : dist q 0 ^ 2 = A.b^2 := congrArg (fun t : ℝ => t^2) hq.2.2
  have hz : v 2 = A.p 2 := turn_iterate_third A.p _
  change A.b ^ 2 ≤ dist v q ^ 2 at hd
  have hx : cos36 * ringRadius A.p * ringRadius q ≤ v 0 * q 0 + v 1 * q 1 := hj
  simp only [dist_sq_xyz,PiLp.zero_apply,hz] at hd hu hw
  linarith only [hd,hu,hw,hx]

theorem side_upper {q : E} (hq : A.Near q) (hch : A.b ≤ dist (turn q) q) :
    A.b / M.d ≤ Icosa.goldenRatio := by
  obtain ⟨hr,hz⟩ := A.side_bounds hq hch
  have h₁ := mul_le_mul_of_nonneg_left hr
    (mul_nonneg cos36_pos.le (mul_nonneg Cone.Bpos.le M.positive.le))
  have hh := mul_le_mul_of_nonneg_left hz (abs_nonneg (A.p 2))
  rw [← abs_mul,A.base_height] at hh
  have h₂ := (abs_le.mp hh).1
  have h₃ := A.side_projection hq
  rw [A.base_radius] at h₃
  have h₄ : cos36*Cone.B^2-Cone.H^2 = cos72 := by
    rw [show Cone.H^2 = 1 - Cone.B^2 by linarith only [Cone.circle],Cone.Bsq]
    unfold cos36 cos72
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h₅ : 2*cos72*A.b ≤ M.d := by
    apply le_of_mul_le_mul_right _ M.positive
    linarith only [h₁,h₂,h₃,congrArg (fun t : ℝ => t*M.d*A.b) h₄]
  have he : 2*cos72*Icosa.goldenRatio = 1 := by
    unfold cos72 Icosa.goldenRatio
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  rw [div_le_iff₀ M.positive]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) cos72_pos)
  rwa [← mul_assoc,he,one_mul]

theorem side_center_bound {q : E} (hq : A.Near q) (hch : A.b ≤ dist (turn q) q) :
    dist q A.C ^ 2 ≤ (Icosa.externalRadius (A.b/M.d) * M.d)^2 := by
  have hh := (A.side_bounds hq hch).2
  have hc : Axial A.C := by simp [C,pairCenter,icoPole,Axial]
  have he : A.C 2 * A.p 2 = M.d^2/2 := by
    change (2:ℝ)⁻¹ * (0 + (3+2*cos72)*A.p 2) * A.p 2 = _
    linarith only [M.contact_height_sq A.sides A.unit A.off]
  have hd : |A.C 2| * Cone.H = M.d/2 := by
    have h := congrArg abs he
    rw [abs_mul,A.base_height,abs_of_nonneg (by positivity : 0 ≤ M.d^2/2)] at h
    apply mul_right_cancel₀ M.positive.ne'
    linarith only [h]
  have hp := mul_le_mul_of_nonneg_left hh (abs_nonneg (A.C 2))
  rw [← abs_mul,← mul_assoc,hd] at hp
  have hr : dist A.C 0 = Icosa.circumradius*M.d :=
    (dist_comm _ _).trans (M.icoVertices_radius A.sides A.unit A.off (Or.inl (Set.mem_insert _ _)))
  have eg : dist q A.C ^ 2 = A.b ^ 2 + (Icosa.circumradius * M.d)^2 - 2*A.C 2*q 2 := by
    rw [← hq.2.2,← hr,dist_sq_xyz,dist_sq_xyz,dist_sq_xyz,hc.1,hc.2]
    simp only [PiLp.zero_apply]
    ring
  have hu := A.scale
  rw [mul_pow,Icosa.externalRadius_sq (by linarith : 0 ≤ A.b/M.d),
    add_mul,add_mul,← mul_pow,div_mul_cancel₀ _ M.positive.ne']
  have ht : A.b/M.d*M.d^2 = A.b*M.d := by
    rw [pow_two,← mul_assoc,div_mul_cancel₀ _ M.positive.ne']
  rw [ht]
  linarith only [eg,(abs_le.mp hp).1]

/-- Simultaneously choose one frame at every site and a center which
receives at most one reverse axial arrow. -/
theorem sparse_axis :
    ∃ F : E → E ≃ᵢ E, (∀ y ∈ M.X, F y y = 0 ∧ F y '' cluster M.X (coveringRadius M.X) y = M.K) ∧
      ∃ x ∈ M.X, ∀ y ∈ M.X, ∀ z ∈ M.X,
        A.Near (F y x) → Axial (F y x) → A.Near (F z x) → Axial (F z x) → y = z := by
  classical
  have frames (y : E) : ∃ F : E ≃ᵢ E, y ∈ M.X →
      F y = 0 ∧ F '' cluster M.X (coveringRadius M.X) y = M.K := by
    by_cases hy : y ∈ M.X
    · obtain ⟨F,hf,hk⟩ := M.frames y hy
      exact ⟨F,fun _ => ⟨hf,hk⟩⟩
    · exact ⟨IsometryEquiv.refl _,fun h => (hy h).elim⟩
  choose F hF using frames
  refine ⟨F,hF,?_⟩
  by_cases he : ∃ a, A.Near a ∧ Axial a
  · obtain ⟨a,ha,aa⟩ := he
    let f (y : E) := (F y).symm a
    have hf (y : E) (hy : y ∈ M.X) : f y ∈ M.X ∧ dist (f y) y = A.b := by
      obtain ⟨c,hc⟩ := A.site hy
      obtain ⟨h₀,hk⟩ := hF y hy
      obtain ⟨z,d,hd,hz,_,ed⟩ := A.lift_near hc h₀ hk ha
      rw [show f y = z by simp [f,← hz]]
      exact ⟨hd.1,ed⟩
    obtain ⟨x,hx,hh⟩ := M.sparse_preimage A.positive f hf
    have aux (y : E) (hn : A.Near (F y x)) (hax : Axial (F y x)) : f y = x := by
      have eq := A.unique_axis ha hn aa hax
      simp [f,eq]
    exact ⟨x,hx,fun y hy z hz ny ay nz az => hh _ hy _ hz (aux y ny ay) (aux z nz az)⟩
  · obtain ⟨x,hx⟩ := M.delone.nonempty
    exact ⟨x,hx,fun _ _ _ _ ny ay _ _ => (he ⟨_,ny,ay⟩).elim⟩

end Fivefold.Model.Exterior
