module

public import WeakFivefold.ExternalOrbit
public import WeakFivefold.ExternalSide

@[expose] public section

/-! Select five distinct exterior icosahedra whose nearest vertices see the
original site off-axis. A possible axial site replaces the sole bad choice. -/
noncomputable section
namespace Fivefold.Model

namespace Exterior
variable {M : Model} (A : M.Exterior)

theorem five_choice {q : E} (hq : A.Near q) (aq : ¬ Axial q) (P : E → Prop)
    (few : ∀ u v, A.Near u → A.Near v → ¬ P u → ¬ P v → u = v)
    (allgood : (¬ ∃ a, A.Near a ∧ Axial a) → ∀ u, A.Near u → P u) :
    ∃ f : Fin 5 → E, Function.Injective f ∧
      ∀ i, A.Near (f i) ∧ P (f i) ∧ (f i ∈ pentagon q ∨ Axial (f i)) := by
  classical
  let g (i : Fin 5) := (turn^[i.val]) q
  have gi : Function.Injective g := turn_orbit_injective aq
  have gn (i : Fin 5) : A.Near (g i) := A.near_rotate hq _
  have ga (i : Fin 5) : ¬ Axial (g i) := by
    intro ha
    have h := ringRadius_iterate_turn q i.val
    have ez : ringRadius (g i) = 0 := by simp [ringRadius,ringRadiusSq,ha.1,ha.2]
    have he : ringRadius q = 0 := h.symm.trans ez
    have hh := A.ext_side hq aq
    rw [dist_turn_eq_chord_mul_radius,he,mul_zero] at hh
    exact A.positive.not_ge hh
  by_cases hg : ∀ i, P (g i)
  · exact ⟨g,gi,fun i => ⟨gn i,hg i,Or.inl ⟨i,rfl⟩⟩⟩
  push Not at hg
  obtain ⟨k,hk⟩ := hg
  have ha : ∃ a, A.Near a ∧ Axial a := by
    by_contra h
    exact hk (allgood h _ (gn k))
  obtain ⟨a,na,aa⟩ := ha
  have ne (i : Fin 5) : a ≠ g i := fun e => ga i (e ▸ aa)
  have pa : P a := by
    by_contra hn
    exact ne k (few _ _ na (gn k) hn hk)
  let f (i : Fin 5) := if i = k then a else g i
  refine ⟨f,?_,?_⟩
  · intro i j e
    unfold f at e
    split_ifs at e with hi hj hj
    · exact hi.trans hj.symm
    · exact (ne j e).elim
    · exact (ne i e.symm).elim
    · exact gi e
  · intro i
    unfold f
    split_ifs with hi
    · exact ⟨na,pa,Or.inr aa⟩
    · refine ⟨gn i,?_,Or.inl ⟨i,rfl⟩⟩
      by_contra hn
      exact hi (gi (few _ _ (gn i) (gn k) hn hk))

theorem five_centers :
    ∃ x c : E, M.Hub x c ∧ ∃ D : Fin 5 → E,
      (∀ i, dist (D i) x ^ 2 ≤ (Icosa.externalRadius (A.b/M.d) * M.d)^2) ∧
      (∀ i, Icosa.centerSeparation (A.b/M.d) * M.d ≤ dist (D i) c) ∧
      (∀ i j, i ≠ j → Icosa.centerSeparation (A.b/M.d) * M.d ≤ dist (D i) (D j)) := by
  obtain ⟨F,hF,x,hx,sparse⟩ := A.sparse_axis
  obtain ⟨c,hc⟩ := A.site hx
  obtain ⟨hf,hk⟩ := hF x hx
  let Y (u : E) := (F x).symm u
  have data (u : E) (hu : A.Near u) :
      ∃ d, M.Hub (Y u) d ∧ c ≠ d ∧ dist (Y u) x = A.b ∧ A.Near (F (Y u) x) := by
    obtain ⟨y,d,hd,hy,he,hh⟩ := A.lift_near hc hf hk hu
    have ey : Y u = y := by simp [Y,← hy]
    rw [ey]
    obtain ⟨hg,hl⟩ := hF y hd.1
    exact ⟨d,hd,he,hh,(A.realize hd hc hg hl).mpr ⟨he.symm,(dist_comm _ _).trans hh⟩⟩
  let P (u : E) := ¬ Axial (F (Y u) x)
  have few (u v : E) (hu : A.Near u) (hv : A.Near v) (nu : ¬ P u) (nv : ¬ P v) :
      u = v := by
    obtain ⟨_,du,_,_,ru⟩ := data _ hu
    obtain ⟨_,dv,_,_,rv⟩ := data _ hv
    exact (F x).symm.injective (sparse _ du.1 _ dv.1 ru (not_not.mp nu) rv (not_not.mp nv))
  have allgood (h : ¬ ∃ a, A.Near a ∧ Axial a) (u : E) (hu : A.Near u) : P u := by
    obtain ⟨_,_,_,_,ru⟩ := data _ hu
    exact fun a => h ⟨_,ru,a⟩
  obtain ⟨q,hq,aq⟩ := A.offaxis
  obtain ⟨f,inj,good⟩ := A.five_choice hq aq P few allgood
  choose D hd using fun i => data (f i) (good i).1
  have inside (i : Fin 5) : f i ∈ pentagon q ∨ (A.Near (f i) ∧ Axial (f i)) :=
    (good i).2.2.imp_right (fun a => ⟨(good i).1,a⟩)
  refine ⟨x,c,hc,D,?_,?_,?_⟩
  · intro i
    obtain ⟨hi,_,_,hr⟩ := hd i
    obtain ⟨hz,hl⟩ := hF _ hi.1
    have ht := A.side_center_bound hr (A.ext_side hr (good i).2.1)
    rw [dist_comm,← (F (Y (f i))).dist_eq x (D i),A.center hi hz hl]
    exact ht
  · intro i
    exact A.center_sep (hd i).1 hc (hd i).2.1.symm
  · intro i j hij
    obtain ⟨hi,ne,di,_⟩ := hd i
    obtain ⟨hj,_,dj,_⟩ := hd j
    apply A.center_sep hi hj
    intro e
    have hj' : M.Hub (Y (f j)) (D i) := e.symm ▸ hj
    have hn := inj.ne hij
    have ht := A.shared_nearest hc hi hj' ne di dj ((F x).symm.injective.ne hn)
    have lo := A.ext_far hq aq (inside i) (inside j) hn
    unfold Y at ht
    rw [(F x).symm.dist_eq] at ht
    exact A.strict.not_ge (lo.trans_eq ht)

end Exterior

theorem external_five (M : Model) (hs : M.UnitSides) (hn : M.NoShort)
    (single : ∀ {x c d : E}, M.Hub x c → M.Hub x d → c = d) :
    ∃ s : ℝ, 1 < s ∧ s ≤ Icosa.goldenRatio ∧ ∃ x c : E, M.Hub x c ∧ ∃ D : Fin 5 → E,
      (∀ i, dist (D i) x ^ 2 ≤ (Icosa.externalRadius s * M.d)^2) ∧
      (∀ i, Icosa.centerSeparation s * M.d ≤ dist (D i) c) ∧
      (∀ i j, i ≠ j → Icosa.centerSeparation s * M.d ≤ dist (D i) (D j)) := by
  obtain ⟨A⟩ := M.exterior_exists hs hn single
  obtain ⟨q,hq,aq⟩ := A.offaxis
  exact ⟨_,A.scale,A.side_upper hq (A.ext_side hq aq),A.five_centers⟩

end Fivefold.Model
