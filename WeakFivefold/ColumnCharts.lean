module

public import WeakFivefold.SitePentagon
public import WeakFivefold.Equator

@[expose] public section

/-! Exclusion of the entire two-sided short-edge branch. -/
noncomputable section
namespace Fivefold.Coordinates
open Real Fivefold.Cycle

variable {M : Model} {R : Cycle.Ring} {x y z w : E}

theorem selected_ring (h : M.BothRays) :
    ∃ (R : Cycle.Ring) (p : E), Regular R ∧ M.UnitSite p ∧ ¬ Axial p ∧
      |p 2| = M.d * R.a ∧ ∀ q, M.UnitSite q → ¬ Axial q → M.d * R.a ≤ |q 2| := by
  obtain ⟨p,hp,ap,hpos,hlt,least⟩ := M.column_min_height h
  have hd := M.positive
  obtain ⟨R,g,he⟩ := regular_ring (div_pos hpos hd) ((div_le_iff₀ hd).mpr (by linarith))
  have e : |p 2| = M.d * R.a := by rw [he,mul_div_cancel₀ _ hd.ne']
  exact ⟨R,p,g,hp,ap,e,by rw [← e]; exact least⟩

theorem reverse_column_ring (h : M.BothRays) {A : AxisFrame M x}
    (hx : x ∈ M.X) (hp : M.UnitSite (A.F y)) (ap : ¬ Axial (A.F y))
    (least : ∀ q, M.UnitSite q → ¬ Axial q → M.d * R.a ≤ |q 2|) :
    ∃ (S : Cycle.Ring) (B : AxisFrame M y), Regular S ∧ R.a ≤ S.a ∧
      B.height x = S.a ∧ M.UnitSite (B.F x) ∧ ¬ Axial (B.F x) := by
  obtain ⟨hy,hu⟩ := (M.realizes_unit A.origin A.cluster_eq y).mp hp
  obtain ⟨G,hg,hk⟩ := M.frames y hy
  have gu := (M.realizes_unit hg hk x).mpr ⟨hx,by rw [dist_comm,hu]⟩
  have ga := M.column_reciprocal h (M.column_start hx A.origin A.cluster_eq)
    (M.column_start hy hg hk) ap
  have hmin := least _ gu ga
  have hd := M.positive
  have hpos : 0 < |G x 2| := (mul_pos hd R.ha).trans_le hmin
  have hlt := M.shell_height h gu ga
  obtain ⟨S,g,he⟩ := regular_ring (div_pos hpos hd) ((div_le_iff₀ hd).mpr (by linarith))
  have e : |G x 2| = M.d * S.a := by rw [he,mul_div_cancel₀ _ hd.ne']
  obtain ⟨B,hb,ht⟩ := oriented_axis hg hk e
  refine ⟨S,B,g,le_of_mul_le_mul_left (hmin.trans_eq e) hd,ht,?_,?_⟩
  · rwa [hb]
  · rwa [hb]

theorem column_vertex_chart (h : M.BothRays) {A : AxisFrame M x}
    (hx : x ∈ M.X) (g : Regular R)
    (least : ∀ q, M.UnitSite q → ¬ Axial q → M.d * R.a ≤ |q 2|)
    (hp : M.UnitSite (A.F y)) (ap : ¬ Axial (A.F y)) (ha : A.height y = R.a)
    (hz : Side A R y z) (hw : Side A R y w) (ne : z ≠ w) :
    ∃ (v : View R) (C : Chart M v x y),
      C.rightPoint = z ∧ C.leftPoint = w ∧ v.V = longitude v.b := by
  obtain ⟨S,B,g',ab,hb,hq,aq⟩ := reverse_column_ring h (A := A) hx hp ap least
  obtain ⟨p,q,h₁,h₂,hn⟩ := side_pair (R := g'.rim) B hq aq hb
  exact realize_chart (S := g'.rim) g ab ((M.realizes_unit A.origin A.cluster_eq y).mp hp).2
    ha hb hz hw ne h₁ h₂ hn

end Fivefold.Coordinates

