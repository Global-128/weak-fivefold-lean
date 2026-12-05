module

public import WeakFivefold.HubExclusion
public import WeakFivefold.IcoSupport
public import WeakFivefold.Hub

@[expose] public section

/-! Nearest contacts between distinct single icosahedra. An exterior site
in the common cluster is obtained by testing the outward polar ray. -/
noncomputable section
namespace Fivefold.Model
open scoped RealInnerProductSpace

variable (M : Model)

structure Exterior where
  sides : M.UnitSides
  ns : M.NoShort
  unique : ∀ {x c d : E}, M.Hub x c → M.Hub x d → c = d
  p : E
  unit : M.UnitSite p
  off : ¬ Axial p
  b : ℝ
  near : ∃ y ∈ M.K, dist (0:E) (pairCenter 0 (icoPole p)) < dist y (pairCenter 0 (icoPole p)) ∧ dist y 0 = b
  least : ∀ y ∈ M.K, dist (0:E) (pairCenter 0 (icoPole p)) < dist y (pairCenter 0 (icoPole p)) → b ≤ dist y 0

private theorem exterior_cap (c : E) (hc : 0 < ‖c‖) : ∃ q ∈ M.K, dist (0:E) c < dist q c := by
  let w := -(‖c‖⁻¹ • c)
  have hw : ‖w‖ = 1 := by
    rw [show w = _ from rfl,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),
      inv_mul_cancel₀ hc.ne']
  obtain ⟨q,hq,hn,hd⟩ := M.cover_direction hw
  have hi : 0 < ⟪q,w⟫ := pos_of_mul_pos_right ((sq_pos_of_pos (dist_pos.mpr hn)).trans_le hd)
    (mul_nonneg (by norm_num) M.delone.radius_nonneg)
  unfold w at hi
  rw [inner_neg_right,real_inner_smul_right] at hi
  have hneg : ⟪q,c⟫ < 0 := neg_of_mul_neg_right (by linarith : ‖c‖⁻¹ * ⟪q,c⟫ < 0)
    (inv_pos.mpr hc).le
  refine ⟨q,hq,(sq_lt_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
  rw [dist_zero_left,dist_eq_norm,norm_sub_sq_real]
  linarith only [hneg,sq_nonneg ‖q‖]

theorem exterior_exists (hs : M.UnitSides) (hn : M.NoShort)
    (hsing : ∀ {x c d : E}, M.Hub x c → M.Hub x d → c=d) : Nonempty M.Exterior := by
  obtain ⟨p,hp,ap,dp⟩ := M.witness
  have hu : M.UnitSite p := ⟨hp,dp⟩
  let c := pairCenter 0 (icoPole p)
  have hc : 0 < ‖c‖ := by
    rw [← dist_zero_left]
    exact (mul_pos Icosa.circumradius_pos M.positive).trans_eq
      (M.icoVertices_radius hs hu ap (Or.inl (Set.mem_insert _ _))).symm
  obtain ⟨q,hq,he⟩ := M.exterior_cap c hc
  let S := {z | z ∈ M.K ∧ dist (0:E) c < dist z c}
  have hf : S.Finite := M.finite.subset fun _ h => h.1
  obtain ⟨y,hy,hm⟩ := Set.exists_min_image S (fun z => dist z 0) hf ⟨q,hq,he⟩
  exact ⟨⟨hs,hn,hsing,p,hu,ap,dist y 0,⟨y,hy.1,hy.2,rfl⟩,fun z hz he => hm z ⟨hz,he⟩⟩⟩

namespace Exterior
variable {M : Model} (A : M.Exterior)

def C := pairCenter 0 (icoPole A.p)
def Near (q : E) := q ∈ M.K ∧ dist (0:E) A.C < dist q A.C ∧ dist q 0 = A.b

theorem witness : ∃ q, A.Near q := A.near

theorem visible : A.b ≤ 2 * coveringRadius M.X := by
  obtain ⟨q,hq⟩ := A.witness
  rw [← hq.2.2]
  exact M.mem_radial_bound hq.1

theorem lower : M.d ≤ A.b := by
  obtain ⟨q,hq⟩ := A.witness
  rw [← hq.2.2]
  by_contra! h
  exact A.ns q ⟨hq.1,fun e => hq.2.1.ne (by rw [e]),h⟩

theorem positive : 0 < A.b := M.positive.trans_le A.lower

theorem center {x c : E} (hc : M.Hub x c) {F : E ≃ᵢ E} (hf : F x = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) : F c = A.C := by
  rw [A.unique hc (M.hub_at A.sides hf hk A.unit A.off),icoCenter,F.apply_symm_apply]
  rfl

include A

theorem site {x : E} (hx : x ∈ M.X) : ∃ c, M.Hub x c := by
  obtain ⟨F,hf,hk⟩ := M.frames _ hx
  exact ⟨_,M.hub_at A.sides hf hk A.unit A.off⟩

theorem external_radius {x c y d : E} (hc : M.Hub x c) (hd : M.Hub y d)
    (hne : c ≠ d) : dist x c < dist y c := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  have he := A.unique hc (M.hub_at A.sides hf hk A.unit A.off)
  obtain ⟨v,hv,hb⟩ := M.ico_vertex_bound A.sides A.unit A.off F y
  have hu := M.hub_all A.sides hk A.unit A.off v hv
  rw [← he] at hb hu
  have hy : v ≠ y := by
    intro eq
    subst v
    exact hne (A.unique hu hd)
  have h := M.noShort_separation A.ns hd.1 hu.1 hy
  have hs := (pow_le_pow_left₀ M.positive.le h 2).trans hb
  rw [M.hub_radius A.sides hc,dist_comm y c]
  by_contra! hn
  have hr : |dist c y - Icosa.inradius * M.d| ≤ Icosa.inradius * M.d := by
    rw [abs_le]
    constructor
    · linarith only [dist_nonneg (x := c) (y := y)]
    · linarith only [hn,mul_lt_mul_of_pos_right Icosa.inradius_bounds.1 M.positive,
        mul_lt_mul_of_pos_right Icosa.circumradius_upper M.positive,M.positive]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hsq
  have hi : Icosa.inradius ^ 2 < 2/3 := by
    linarith only [Icosa.radius_identity,Icosa.circumradius_sq_upper]
  linarith only [hs,hsq,mul_lt_mul_of_pos_right hi (sq_pos_of_pos M.positive)]

theorem separated {x c y d : E} (hc : M.Hub x c) (hd : M.Hub y d)
    (hne : c ≠ d) : A.b ≤ dist x y := by
  by_contra! lt
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  have hy : F y ∈ M.K := by
    rw [← hk]
    exact ⟨y,⟨hd.1,by rw [dist_comm]; exact lt.le.trans A.visible⟩,rfl⟩
  have h := A.external_radius hc hd hne
  rw [← F.dist_eq x c,← F.dist_eq y c,hf,A.center hc hf hk] at h
  have g := A.least _ hy h
  rw [← hf,F.dist_eq,dist_comm] at g
  exact g.not_gt lt

theorem realize {x c y d : E} (hc : M.Hub x c) (hd : M.Hub y d)
    {F : E ≃ᵢ E} (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) :
    A.Near (F y) ↔ c ≠ d ∧ dist y x = A.b := by
  have h1 := A.center hc hf hk
  unfold Near
  rw [← h1,← hf,F.dist_eq,F.dist_eq,F.dist_eq]
  constructor
  · rintro ⟨_,lt,e⟩
    exact ⟨fun eq => lt.ne ((M.hub_radius A.sides hc).trans
      (M.hub_radius A.sides (show M.Hub y c from eq.symm ▸ hd)).symm),e⟩
  · rintro ⟨ne,e⟩
    rw [← hk]
    exact ⟨⟨y,⟨hd.1,e.le.trans A.visible⟩,rfl⟩,A.external_radius hc hd ne,e⟩

theorem lift_near {x c : E} (hc : M.Hub x c) {F : E ≃ᵢ E} (hf : F x = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    {q : E} (hq : A.Near q) : ∃ y d, M.Hub y d ∧ F y = q ∧ c ≠ d ∧ dist y x = A.b := by
  have h := hq.1
  rw [← hk] at h
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨d,hd⟩ := A.site hy.1
  exact ⟨y,d,hd,rfl,(A.realize hc hd hf hk).mp hq⟩

theorem center_sep {x c y d : E} (hc : M.Hub x c) (hd : M.Hub y d)
    (hne : c ≠ d) : Icosa.centerSeparation (A.b/M.d) * M.d ≤ dist c d := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  obtain ⟨G,hg,hl⟩ := M.frames y hd.1
  have e := A.unique hc (M.hub_at A.sides hf hk A.unit A.off)
  have f := A.unique hd (M.hub_at A.sides hg hl A.unit A.off)
  rw [e,f]
  apply M.ico_separation_general A.sides A.unit A.off A.unit A.off
    ((le_div_iff₀ M.positive).mpr (by simpa using A.lower))
  intro u hu v hv
  rw [div_mul_cancel₀ _ M.positive.ne']
  exact A.separated (M.hub_all A.sides hk A.unit A.off u hu)
    (M.hub_all A.sides hl A.unit A.off v hv) (by rwa [← e,← f])

theorem near_rotate {q : E} (hq : A.Near q) (j : ℕ) : A.Near ((turn^[j]) q) := by
  have fix : turn A.C = A.C := by
    have e : Axial A.C := by simp [Axial,C,pairCenter,icoPole]
    ext i
    fin_cases i
    · simp [turn_apply_zero,e.1,e.2]
    · simp [turn_apply_one,e.1,e.2]
    · rfl
  have hc := (turn_iterate_isometry j).dist_eq q A.C
  rw [Function.iterate_fixed fix j] at hc
  have hd := (turn_iterate_isometry j).dist_eq q 0
  rw [Function.iterate_fixed turn_zero j] at hd
  exact ⟨M.iterate_turn_mem hq.1 j,hq.2.1.trans_eq hc.symm,hd.trans hq.2.2⟩

theorem near_ring_sep {q p : E} (hq : A.Near q) (hp : M.UnitSite p) (ap : ¬ Axial p) :
    A.b ≤ dist p q := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  have h := M.hub_at A.sides hf hk hp ap
  obtain ⟨y,d,hd,rfl,ne,_⟩ := A.lift_near h hf hk hq
  have hc : M.Hub (F.symm p) (icoCenter F p) :=
    M.hub_all A.sides hk hp ap _ ⟨p,Or.inl (Or.inr ⟨0,rfl⟩),rfl⟩
  have he := A.separated hc hd ne
  rwa [← F.dist_eq (F.symm p) y,F.apply_symm_apply] at he

theorem axial_sign {q p : E} (hq : A.Near q) (aq : Axial q) (hp : M.UnitSite p)
    (ap : ¬ Axial p) : q 2 * p 2 < 0 := by
  by_contra! hn
  have hh := mul_lt_mul_of_pos_left (M.contact_height A.sides hp) A.positive
  have he : A.b * |p 2| = q 2 * p 2 := by
    rw [← hq.2.2,axial_norm aq,← abs_mul,abs_of_nonneg hn]
  rw [he] at hh
  have hd := pow_le_pow_left₀ A.positive.le (A.near_ring_sep hq hp ap) 2
  have hu := dist_sq_xyz p 0
  have hv := dist_sq_xyz q 0
  rw [hp.2] at hu
  rw [hq.2.2,aq.1,aq.2] at hv
  rw [dist_sq_xyz,aq.1,aq.2] at hd
  simp only [PiLp.zero_apply] at hu hv
  linarith only [hd,hu,hv,hh,mul_le_mul_of_nonneg_right A.lower M.positive.le]

theorem unique_axis {q z : E} (hq : A.Near q) (hz : A.Near z)
    (aq : Axial q) (az : Axial z) : q = z := by
  have e : |q 2| = |z 2| := by rw [← axial_norm aq,← axial_norm az,hq.2.2,hz.2.2]
  rcases abs_eq_abs.mp e with h|h
  · apply dist_eq_zero.mp
    rw [axial_distance aq az,h,sub_self,abs_zero]
  · have u := A.axial_sign hq aq A.unit A.off
    rw [h] at u
    linarith only [u,A.axial_sign hz az A.unit A.off]

theorem offaxis : ∃ q, A.Near q ∧ ¬ Axial q := by
  by_contra! h
  have aux (x y c d : E) (hc : M.Hub x c) (hd : M.Hub y d) (ne : c ≠ d)
      (he : dist x y = A.b) : dist c y = Icosa.circumradius * M.d + A.b := by
    obtain ⟨F,hf,hk⟩ := M.frames x hc.1
    have hn := (A.realize hc hd hf hk).mpr ⟨ne,(dist_comm _ _).trans he⟩
    rw [M.outward_distance A.sides hc hf hk (h _ hn) (fun _ hp ap => A.axial_sign hn (h _ hn) hp ap),he]
  apply M.radial_exclusion A.sides A.lower (fun _ _ _ _ hc hd ne => A.separated hc hd ne)
  intro x c hc
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  obtain ⟨q,hq⟩ := A.witness
  obtain ⟨y,d,hd,_,ne,e⟩ := A.lift_near hc hf hk hq
  rw [dist_comm] at e
  exact ⟨y,d,hd,e,aux _ _ _ _ hc hd ne e,(dist_comm _ _).trans
    (aux _ _ _ _ hd hc ne.symm ((dist_comm _ _).trans e))⟩

theorem strict : M.d < A.b := by
  refine lt_of_le_of_ne A.lower (fun he => ?_)
  obtain ⟨q,hq,aq⟩ := A.offaxis
  have hs := A.near_ring_sep hq (show M.UnitSite q from ⟨hq.1,hq.2.2.trans he.symm⟩) aq
  rw [dist_self] at hs
  exact A.positive.not_ge hs

end Exterior
end Fivefold.Model
