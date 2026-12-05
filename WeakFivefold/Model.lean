module

public import WeakFivefold.Delone

@[expose] public section

/-! A single coordinate model for all of the pointed clusters. The physical
distance d is retained in place of rescaling the ambient space. Every listed
property is constructed from a counterexample below. -/
noncomputable section
namespace Fivefold

def Axial (p : E) : Prop := p 0 = 0 ∧ p 1 = 0

structure Model where
  X : Set E
  delone : Delone X
  K : Set E
  d : ℝ
  positive : 0 < d
  visible : d ≤ 2 * coveringRadius X
  frames : ∀ x ∈ X, ∃ F : E ≃ᵢ E, F x = 0 ∧ F '' cluster X (coveringRadius X) x = K
  invariant : turn '' K = K
  witness : ∃ p ∈ K, ¬ Axial p ∧ dist p 0 = d
  short_axis : ∀ p ∈ K, dist p 0 < d → Axial p

theorem model_of_bad_point {X : Set E} (h : Delone X)
    (hc : PointedCongruent X (coveringRadius X)) {x : E} (hx : x ∈ X)
    (hb : HasFivefold X (coveringRadius X) x) : Nonempty Model := by
  obtain ⟨F, hf, hturn⟩ := hb
  obtain ⟨y, hy, ha, hd, hm⟩ := off_axis_minimum h F hf
  refine ⟨⟨X, h, F '' cluster X (coveringRadius X) x, dist y x, hd, hy.2,
    ?_, hturn, ⟨F y, ⟨y,hy,rfl⟩, ha, ?_⟩, ?_⟩⟩
  · intro z hz
    obtain ⟨g, hg, he⟩ := hc z hz x hx
    refine ⟨g.trans F, by simp [hg, hf], ?_⟩
    rw [← he, Set.image_image]
    rfl
  · rw [← hf, F.dist_eq]
  · rintro _ ⟨z, hz, rfl⟩ hlt
    rw [← hf, F.dist_eq] at hlt
    by_contra hna
    exact not_lt_of_ge (hm z hz.1 hna) hlt

namespace Model
variable (M : Model)

theorem finite : M.K.Finite := by
  obtain ⟨x, hx⟩ := M.delone.nonempty
  obtain ⟨F, _, he⟩ := M.frames x hx
  rw [← he]
  exact (cluster_finite M.delone _ _).image _

theorem origin : (0 : E) ∈ M.K := by
  obtain ⟨x, hx⟩ := M.delone.nonempty
  obtain ⟨F, hF, he⟩ := M.frames x hx
  rw [← he]
  exact ⟨x, ⟨hx, by rw [dist_self]; linarith [M.delone.radius_nonneg]⟩, hF⟩

theorem bad_point {x : E} (hx : x ∈ M.X) : HasFivefold M.X (coveringRadius M.X) x := by
  obtain ⟨F, hF, he⟩ := M.frames x hx
  exact ⟨F,hF,by rw [he, M.invariant]⟩

theorem congruent : PointedCongruent M.X (coveringRadius M.X) := by
  intro x hx y hy
  obtain ⟨F, hF, he⟩ := M.frames x hx
  obtain ⟨G, hG, hg⟩ := M.frames y hy
  refine ⟨F.trans G.symm, by rw [IsometryEquiv.trans_apply, hF, ← hG, G.symm_apply_apply], ?_⟩
  change (fun z => G.symm (F z)) '' _ = _
  rw [← Set.image_image, he, ← hg, Set.image_image]
  simp

theorem rotate {p : E} (hp : p ∈ M.K) : turn p ∈ M.K :=
  M.invariant ▸ (show turn p ∈ turn '' M.K from ⟨p, hp, rfl⟩)

/-- Only points in the intersection of the two closed clusters are transported. -/
theorem recenter {p : E} (hp : p ∈ M.K) :
    ∃ T : E ≃ᵢ E, T p = 0 ∧
      ∀ q ∈ M.K, dist q p ≤ 2 * coveringRadius M.X → T q ∈ M.K := by
  obtain ⟨x, hx⟩ := M.delone.nonempty
  obtain ⟨F, _, he⟩ := M.frames x hx
  rw [← he] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  obtain ⟨G, hG, hg⟩ := M.frames y hy.1
  refine ⟨F.symm.trans G, by simp [hG], ?_⟩
  intro q hq hd
  rw [← he] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  rw [F.dist_eq] at hd
  rw [IsometryEquiv.trans_apply, F.symm_apply_apply, ← hg]
  exact ⟨z, ⟨hz.1, hd⟩, rfl⟩

/-- A point of K strictly closer than d to p lands on the new axis. -/
theorem short_at {p : E} (hp : p ∈ M.K) :
    ∃ T : E ≃ᵢ E, T p = 0 ∧
      ∀ q ∈ M.K, dist q p < M.d → T q ∈ M.K ∧ Axial (T q) := by
  obtain ⟨T, ht, hm⟩ := M.recenter hp
  refine ⟨T, ht, fun q hq hd => ?_⟩
  have hk := hm q hq (hd.le.trans M.visible)
  exact ⟨hk, M.short_axis _ hk (by rw [← ht, T.dist_eq]; exact hd)⟩

end Model

theorem weakFivefold_iff_no_model : WeakFivefold ↔ IsEmpty Model := by
  constructor
  · intro hw
    refine ⟨fun M => ?_⟩
    obtain ⟨x,hx⟩ := M.delone.nonempty
    exact hw M.X M.delone M.congruent x hx (M.bad_point hx)
  · intro hn X h hc x hx hb
    exact (model_of_bad_point h hc hx hb).elim hn.false

end Fivefold
