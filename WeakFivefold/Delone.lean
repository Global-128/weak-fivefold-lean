module

public import Challenge
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Delone geometry before rescaling. The infimum and supremum in Challenge are
real infimum and supremum, so boundedness and nonemptiness are proved explicitly. -/
noncomputable section
namespace Fivefold

variable {X : Set E} {R : ℝ} {x y : E}

theorem Delone.nonempty (h : Delone X) : X.Nonempty := by
  obtain ⟨_, _, hb⟩ := h.2
  obtain ⟨x, hx, _⟩ := hb 0
  exact ⟨x, hx⟩

theorem Separated.bounded_finite (h : Separated X) (p : E) (b : ℝ) :
    {z | z ∈ X ∧ dist z p ≤ b}.Finite := by
  obtain ⟨δ, hd, hsep⟩ := h
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall p b).totallyBounded (δ / 2) (by linarith)
  have hf : ∀ q ∈ t, (X ∩ Metric.ball q (δ / 2)).Finite := by
    intro q _
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra hab
    have a' : dist a q < δ / 2 := ha.2
    have b' : dist b q < δ / 2 := hb.2
    linarith [hsep a ha.1 b hb.1 hab, dist_triangle_right a b q]
  apply (ht.biUnion hf).subset
  intro z hz
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hcover (show z ∈ Metric.closedBall p b from hz.2))
  obtain ⟨hqt, hzq⟩ := Set.mem_iUnion.mp hq
  exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqt, hz.1, hzq⟩⟩

theorem cluster_finite (h : Delone X) (R : ℝ) (x : E) : (cluster X R x).Finite :=
  h.1.bounded_finite x (2 * R)

theorem Delone.nearest (h : Delone X) (p : E) :
    ∃ a ∈ X, dist p a = nearestDistance X p ∧ ∀ z ∈ X, dist p a ≤ dist p z := by
  obtain ⟨x, hx⟩ := h.nonempty
  let S := {z | z ∈ X ∧ dist z p ≤ dist x p}
  have hS : S.Finite := h.1.bounded_finite p (dist x p)
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S (dist p) hS ⟨x, hx, le_rfl⟩
  have hleast : ∀ z ∈ X, dist p a ≤ dist p z := by
    intro z hz
    by_cases hle : dist z p ≤ dist x p
    · exact hmin z ⟨hz, hle⟩
    · rw [dist_comm p a, dist_comm p z]
      exact ha.2.trans (le_of_not_ge hle)
  refine ⟨a, ha.1, ?_, hleast⟩
  have lo : IsLeast (dist p '' X) (dist p a) := by
    refine ⟨⟨a, ha.1, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hleast z hz
  exact lo.csInf_eq.symm

theorem Delone.covering_lub (h : Delone X) :
    IsLUB (Set.range (nearestDistance X)) (coveringRadius X) := by
  obtain ⟨b, _, hcov⟩ := h.2
  refine isLUB_csSup (Set.range_nonempty _) ?_
  use b
  rintro _ ⟨p, rfl⟩
  obtain ⟨a, _, heq, hmin⟩ := h.nearest p
  obtain ⟨y, hy, hpy⟩ := hcov p
  exact heq ▸ (hmin y hy).trans hpy

theorem Delone.covers (h : Delone X) (p : E) :
    ∃ x ∈ X, dist p x ≤ coveringRadius X := by
  obtain ⟨a, ha, heq, _⟩ := h.nearest p
  exact ⟨a, ha, heq.symm ▸ h.covering_lub.1 (Set.mem_range_self p)⟩

theorem Delone.radius_nonneg (h : Delone X) : 0 ≤ coveringRadius X := by
  obtain ⟨x, _, hx⟩ := h.covers 0
  exact dist_nonneg.trans hx

theorem Delone.radius_le_iff (h : Delone X) (b : ℝ) :
    coveringRadius X ≤ b ↔ ∀ p : E, ∃ x ∈ X, dist p x ≤ b := by
  constructor
  · intro hb p
    obtain ⟨a, ha, hp⟩ := h.covers p
    exact ⟨a, ha, hp.trans hb⟩
  · intro hb
    apply h.covering_lub.2
    rintro _ ⟨p, rfl⟩
    obtain ⟨a, _, heq, hm⟩ := h.nearest p
    obtain ⟨z, hz, hzb⟩ := hb p
    rw [← heq]
    exact (hm z hz).trans hzb

theorem dist_sq_xyz (a b : E) :
    dist a b ^ 2 = (a 0 - b 0)^2 + (a 1 - b 1)^2 + (a 2 - b 2)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ, add_assoc]

/-- Axis in an orthonormal frame, including the center itself. -/
def OnAxis (F : E ≃ᵢ E) (p : E) : Prop := F p 0 = 0 ∧ F p 1 = 0

theorem off_axis_approx (h : Delone X) (F : E ≃ᵢ E) (hx : F x = 0)
    {e : ℝ} (he : 0 < e) :
    ∃ y ∈ X, ¬ OnAxis F y ∧ dist y x ≤ 2 * coveringRadius X + e := by
  let r := coveringRadius X
  let v : E := WithLp.toLp 2 ![r + e, 0, 0]
  let p := F.symm v
  have hp : F p = v := F.apply_symm_apply v
  obtain ⟨y, hy, hpy⟩ := h.covers p
  have hr : 0 ≤ r := h.radius_nonneg
  have hvs : dist v 0 ^ 2 = (r + e) ^ 2 := by rw [dist_sq_xyz]; simp [v]
  have hpx : dist p x = r + e := by
    rw [← F.dist_eq p x, hp, hx]
    exact (sq_eq_sq₀ dist_nonneg (by linarith : 0 ≤ r + e)).mp hvs
  refine ⟨y, hy, ?_, ?_⟩
  · intro hyax
    have hvs' := dist_sq_xyz (F p) (F y)
    rw [F.dist_eq, hp, hyax.1] at hvs'
    change dist p y ≤ r at hpy
    simp [v] at hvs'
    nlinarith [dist_nonneg (x := p) (y := y), sq_nonneg (F y 1), sq_nonneg (F y 2)]
  · change dist y x ≤ 2 * r + e
    change dist p y ≤ r at hpy
    linarith [dist_triangle y p x, dist_comm y p]

theorem off_axis_minimum (h : Delone X) (F : E ≃ᵢ E) (hx : F x = 0) :
    ∃ y ∈ cluster X (coveringRadius X) x, ¬ OnAxis F y ∧ 0 < dist y x ∧
      ∀ z ∈ X, ¬ OnAxis F z → dist y x ≤ dist z x := by
  let r := coveringRadius X
  let S := {z | z ∈ X ∧ dist z x ≤ 2 * r + 1} ∩ {z | ¬ OnAxis F z}
  have hs : S.Finite := (h.1.bounded_finite x (2*r+1)).inter_of_left _
  obtain ⟨p, hp, hpa, hpx⟩ := off_axis_approx h F hx (show (0:ℝ) < 1 by norm_num)
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image S (fun z => dist z x) hs ⟨p, ⟨hp,hpx⟩, hpa⟩
  have hm : ∀ z ∈ X, ¬ OnAxis F z → dist y x ≤ dist z x := by
    intro z hz hza
    by_cases hle : dist z x ≤ 2*r+1
    · exact hmin z ⟨⟨hz,hle⟩,hza⟩
    · exact hy.1.2.trans (le_of_not_ge hle)
  refine ⟨y, ⟨hy.1.1, ?_⟩, hy.2, dist_pos.mpr ?_, hm⟩
  · by_contra! hlt
    obtain ⟨z, hz, hza, hzx⟩ := off_axis_approx h F hx
      (show 0 < (dist y x - 2 * coveringRadius X) / 2 by linarith)
    linarith [hm z hz hza]
  · intro heq
    exact hy.2 (by simp [OnAxis, heq, hx])

end Fivefold
