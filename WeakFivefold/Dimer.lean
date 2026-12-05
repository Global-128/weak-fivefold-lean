module

public import WeakFivefold.Azimuth
public import WeakFivefold.Pairs

@[expose] public section

/-! Local pairing in the original scale. The sign of the distinguished axis
is fixed by the unique short point, independently of the chosen frame. -/
noncomputable section
namespace Fivefold
namespace Model
variable (M : Model)

def Linked (p q : E) : Prop := p ∈ M.K ∧ q ∈ M.K ∧ p ≠ q ∧ dist p q < M.d

def UnitSite (p : E) : Prop := p ∈ M.K ∧ dist p 0 = M.d

def PairedSite (p : E) : Prop := M.UnitSite p ∧ ∃ q, M.UnitSite q ∧ M.Linked p q

def BisectorSite (a p : E) : Prop := M.UnitSite p ∧ dist p a = M.d

theorem linked_symm {p q : E} (hpq : M.Linked p q) : M.Linked q p :=
  ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [dist_comm]; exact hpq.2.2.2⟩

theorem linked_unique (h : M.Dimer) {p q r : E} (hpq : M.Linked p q)
    (hpr : M.Linked p r) : q = r := by
  obtain ⟨T, ht, hm⟩ := M.short_at hpq.1
  have hs : ∀ v, M.Linked p v → M.Short (T v) := by
    intro v hv
    have hd : dist v p < M.d := by rw [dist_comm]; exact hv.2.2.2
    exact ⟨(hm _ hv.2.1 hd).1, fun e => hv.2.2.1 (T.injective (ht.trans e.symm)),
      by rw [← ht, T.dist_eq]; exact hd⟩
  exact T.injective (h.unique (hs q hpq) (hs r hpr))

theorem linked_length (h : M.Dimer) {a p q : E} (ha : M.Short a)
    (hpq : M.Linked p q) : dist p q = dist a 0 := by
  obtain ⟨T, ht, hm⟩ := M.short_at hpq.2.1
  have hs : M.Short (T p) :=
    ⟨(hm _ hpq.1 hpq.2.2.2).1, fun e => hpq.2.2.1 (T.injective (e.trans ht.symm)),
      by rw [← ht, T.dist_eq]; exact hpq.2.2.2⟩
  rw [← T.dist_eq p q, ht, h.unique hs ha]

theorem unit_partner_separation (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.UnitSite p) : M.d ≤ dist p a := by
  by_contra! hd
  have hpa : p ≠ a := fun e => ha.2.2.ne (e ▸ hp.2)
  have hp0 := M.linked_unique h (M.linked_symm ⟨hp.1, ha.1, hpa, hd⟩)
    ⟨ha.1, M.origin, ha.2.1, ha.2.2⟩
  exact (dist_pos.mpr (show a ≠ 0 from ha.2.1)).not_ge
    (ha.2.2.le.trans (by rw [← hp.2, hp0, dist_self]))

/-- E.1 in dot-product coordinates, with no division by the partner length. -/
theorem unit_partner_distance_sq {a p : E} (ha : M.Short a) (hp : M.UnitSite p) :
    dist p a ^ 2 = M.d ^ 2 + dist a 0 ^ 2 - 2 * (p 2 * a 2) := by
  have hs := M.short_axis a ha.1 ha.2.2
  rw [← hp.2, dist_sq_xyz, dist_sq_xyz, dist_sq_xyz, hs.1, hs.2]
  simp only [PiLp.zero_apply]
  ring

theorem unit_partner_height (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.UnitSite p) :
    p 2 * a 2 / dist a 0 ≤ dist a 0 / 2 ∧
      (p 2 * a 2 / dist a 0 = dist a 0 / 2 ↔ dist p a = M.d) := by
  have hb := dist_pos.mpr ha.2.1
  have he := M.unit_partner_distance_sq ha hp
  have hs := M.unit_partner_separation h ha hp
  have hd := M.positive
  rw [div_le_iff₀ hb, div_eq_iff hb.ne']
  constructor
  · nlinarith only [he, sq_le_sq₀ hd.le dist_nonneg |>.mpr hs]
  · constructor
    · intro ht
      apply (sq_eq_sq₀ dist_nonneg hd.le).mp
      linarith only [he, ht]
    · intro ht
      rw [ht] at he
      linarith only [he]

theorem axial_unit_opposite (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.UnitSite p) (hax : Axial p) : dist p a = M.d + dist a 0 := by
  have haa := M.short_axis a ha.1 ha.2.2
  have hs := M.unit_partner_separation h ha hp
  have hl := three_on_line (p 2) (a 2)
  rw [← axial_distance hax haa, ← axial_norm hax, ← axial_norm haa, hp.2] at hl
  rcases hl with he|he|he
  · exact he
  · linarith only [he, hs, dist_pos.mpr ha.2.1]
  · linarith only [he, hs, ha.2.2, M.positive]

theorem bisector_nonaxial (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.BisectorSite a p) : ¬ Axial p := by
  intro hax
  linarith only [M.axial_unit_opposite h ha hp.1 hax, hp.2, dist_pos.mpr ha.2.1]

theorem linked_rotate {p q : E} (hpq : M.Linked p q) (n : ℕ) :
    M.Linked ((turn^[n]) p) ((turn^[n]) q) :=
  ⟨M.iterate_turn_mem hpq.1 n, M.iterate_turn_mem hpq.2.1 n,
    (turn_iterate_isometry n).injective.ne hpq.2.2.1,
    by rw [(turn_iterate_isometry n).dist_eq]; exact hpq.2.2.2⟩

theorem unit_rotate {p : E} (hp : M.UnitSite p) (n : ℕ) :
    M.UnitSite ((turn^[n]) p) := by
  refine ⟨M.iterate_turn_mem hp.1 n, ?_⟩
  have hz : (turn^[n]) (0 : E) = 0 := Function.iterate_fixed turn_zero n
  rw [← hz, (turn_iterate_isometry n).dist_eq, hp.2]

theorem paired_nonaxial (h : M.Dimer) {p : E} (hp : M.PairedSite p) : ¬ Axial p := by
  obtain ⟨hpu, q, hqu, hpq⟩ := hp
  intro hpa
  have hfix : turn p = p := by
    ext i
    fin_cases i
    · simp [turn_apply_zero, hpa.1, hpa.2]
    · simp [turn_apply_one, hpa.1, hpa.2]
    · rfl
  have hrot : M.Linked (turn p) (turn q) := M.linked_rotate hpq 1
  rw [hfix] at hrot
  have hqa := axial_of_turn_fixed (M.linked_unique h hrot hpq)
  have hl := three_on_line (p 2) (q 2)
  rw [← axial_distance hpa hqa, ← axial_norm hpa, ← axial_norm hqa, hpu.2, hqu.2] at hl
  rcases hl with he|he|he <;>
    linarith only [he, hpq.2.2.2, dist_pos.mpr hpq.2.2.1, M.positive]

/-- The paired vertices in the unit shell match points of two different
pentagons. Repeating a short link twice would produce a two-cycle in an
action whose fifth power is the identity. -/
theorem linked_distinct_orbits (h : M.Dimer) {p q : E} (hpq : M.Linked p q)
    (n : ℕ) : (turn^[n]) p ≠ q := by
  intro he
  have hr := M.linked_rotate hpq n
  rw [he] at hr
  have he' := M.linked_unique h hr (M.linked_symm hpq)
  have h5 : (turn^[n])^[5] p = p := by
    rw [← Function.iterate_mul, Nat.mul_comm, Function.iterate_mul, turn_iterate_five]
    exact Function.iterate_fixed (rfl : id p = p) n
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, he, he'] at h5
  exact hpq.2.2.1 h5.symm

/-- E1. The phase shift j identifies all five pairs, of the common dimer length. -/
theorem same_hemisphere_matching (h : M.Dimer) {a p q : E} (ha : M.Short a)
    (hp : M.UnitSite p) (hq : M.UnitSite q) (hpa : ¬ Axial p) (hqa : ¬ Axial q)
    (hsame : 0 ≤ p 2 * q 2) (hdistinct : ∀ j : Fin 5, (turn^[j.val]) p ≠ q) :
    ∃ j : Fin 5, ∀ n : ℕ,
      M.Linked ((turn^[n]) ((turn^[j.val]) p)) ((turn^[n]) q) ∧
      dist ((turn^[n]) ((turn^[j.val]) p)) ((turn^[n]) q) = dist a 0 := by
  obtain ⟨j, hm, hn, hd⟩ := M.same_hemisphere_short_pair hp.1 hq.1 hpa hqa
    hp.2 hq.2 hsame hdistinct
  have hl : M.Linked ((turn^[j.val]) p) q := ⟨hm, hq.1, hn, hd⟩
  exact ⟨j, fun n => ⟨M.linked_rotate hl n, M.linked_length h ha (M.linked_rotate hl n)⟩⟩

theorem realizes_unit {x : E} {F : E ≃ᵢ E} (hf : F x = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) (y : E) :
    M.UnitSite (F y) ↔ y ∈ M.X ∧ dist y x = M.d := by
  unfold UnitSite
  rw [← hf, F.dist_eq, ← hk]
  constructor
  · rintro ⟨⟨z, hz, he⟩, hd⟩
    have he' := F.injective he
    subst z
    exact ⟨hz.1, hd⟩
  · rintro ⟨hy, hd⟩
    exact ⟨⟨y, ⟨hy, hd.le.trans M.visible⟩, rfl⟩, hd⟩

/-- Equation E.2, with arbitrary centered frames at the two physical vertices.
The off-axis conditions follow from paired_nonaxial and bisector_nonaxial. -/
theorem paired_iff_bisector (h : M.Dimer) {a x y : E} (ha : M.Short a)
    (hx : x ∈ M.X) (hy : y ∈ M.X) {F G : E ≃ᵢ E}
    (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    (hg : G y = 0) (hl : G '' cluster M.X (coveringRadius M.X) y = M.K) :
    M.PairedSite (F y) ↔ M.BisectorSite a (G x) := by
  constructor
  · rintro ⟨hu, q, hq, hpq⟩
    let z := F.symm q
    have hfz : F z = q := F.apply_symm_apply q
    have hz := (M.realizes_unit hf hk z).mp (by rw [hfz]; exact hq)
    have hza : G z = a := by
      apply h.unique _ ha
      apply (M.realizes_short hy hg hl z).mpr
      refine ⟨hz.1, fun e => hpq.2.2.1 (by rw [← e, hfz]), ?_⟩
      rw [dist_comm, ← F.dist_eq y z, hfz]
      exact hpq.2.2.2
    refine ⟨(M.realizes_unit hg hl x).mpr ⟨hx, ?_⟩, ?_⟩
    · rw [dist_comm]
      exact ((M.realizes_unit hf hk y).mp hu).2
    · rw [← hza, G.dist_eq, dist_comm]
      exact hz.2
  · rintro ⟨hu, hd⟩
    let z := G.symm a
    have hgz : G z = a := G.apply_symm_apply a
    have hz := (M.realizes_short hy hg hl z).mp (by rw [hgz]; exact ha)
    have hyu : M.UnitSite (F y) := by
      apply (M.realizes_unit hf hk y).mpr
      exact ⟨hy, (dist_comm _ _).trans ((M.realizes_unit hg hl x).mp hu).2⟩
    have hzu : M.UnitSite (F z) := by
      apply (M.realizes_unit hf hk z).mpr
      refine ⟨hz.1, ?_⟩
      rw [dist_comm, ← G.dist_eq x z, hgz, hd]
    exact ⟨hyu, F z, hzu, hyu.1, hzu.1, F.injective.ne hz.2.1.symm,
      by rw [F.dist_eq, dist_comm]; exact hz.2.2⟩

theorem paired_exists_iff_bisector_exists (h : M.Dimer) {a : E} (ha : M.Short a) :
    (∃ p, M.PairedSite p) ↔ ∃ p, M.BisectorSite a p := by
  obtain ⟨x, hx⟩ := M.delone.nonempty
  obtain ⟨F, hf, hk⟩ := M.frames x hx
  constructor
  · rintro ⟨p, hp⟩
    have hmem := hp.1.1
    rw [← hk] at hmem
    obtain ⟨y, hy, rfl⟩ := hmem
    obtain ⟨G, hg, hl⟩ := M.frames y hy.1
    exact ⟨G x, (M.paired_iff_bisector h ha hx hy.1 hf hk hg hl).mp hp⟩
  · rintro ⟨p, hp⟩
    have hmem := hp.1.1
    rw [← hk] at hmem
    obtain ⟨y, hy, rfl⟩ := hmem
    obtain ⟨G, hg, hl⟩ := M.frames y hy.1
    exact ⟨G x, (M.paired_iff_bisector h ha hy.1 hx hg hl hf hk).mpr hp⟩

def pentagon (p : E) : Set E := Set.range (fun i : Fin 5 => (turn^[i.val]) p)

theorem pentagon_card {p : E} (hp : ¬ Axial p) : (pentagon p).ncard = 5 := by
  unfold pentagon
  rw [Set.ncard_range_of_injective (turn_orbit_injective hp)]
  simp

theorem pentagon_symm {p q : E} (hp : p ∈ pentagon q) : q ∈ pentagon p := by
  obtain ⟨i, rfl⟩ := hp
  by_cases hz : i.val = 0
  · exact ⟨i, by simp [hz]⟩
  · refine ⟨⟨5 - i.val, by omega⟩, ?_⟩
    change (turn^[5 - i.val]) ((turn^[i.val]) q) = q
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), turn_iterate_five_apply]

theorem linked_disjoint (h : M.Dimer) {p q : E} (hpq : M.Linked p q) :
    Disjoint (pentagon p) (pentagon q) := by
  rw [Set.disjoint_left]
  rintro r ⟨i, rfl⟩ hr
  obtain ⟨j, hj⟩ := pentagon_symm hr
  exact M.linked_distinct_orbits h hpq (j.val + i.val)
    ((Function.iterate_add_apply turn _ _ _).trans hj)

theorem linked_pentagon_card (h : M.Dimer) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (hpq : M.Linked p q) :
    (pentagon p ∪ pentagon q).ncard = 10 := by
  have hpa := M.paired_nonaxial h ⟨hp, q, hq, hpq⟩
  have hqa := M.paired_nonaxial h ⟨hq, p, hp, M.linked_symm hpq⟩
  rw [Set.ncard_union_eq (M.linked_disjoint h hpq) (Set.finite_range _) (Set.finite_range _),
    pentagon_card hpa, pentagon_card hqa]

theorem paired_pentagon {p : E} (hp : M.PairedSite p) :
    pentagon p ⊆ {q | M.PairedSite q} := by
  obtain ⟨hu, q, hq, hl⟩ := hp
  rintro _ ⟨i, rfl⟩
  exact ⟨M.unit_rotate hu i.val, _, M.unit_rotate hq i.val, M.linked_rotate hl i.val⟩

theorem paired_card_ge_ten (h : M.Dimer) {p : E} (hp : M.PairedSite p) :
    10 ≤ {q | M.PairedSite q}.ncard := by
  obtain ⟨hu, q, hq, hl⟩ := hp
  rw [← M.linked_pentagon_card h hu hq hl]
  exact Set.ncard_le_ncard (Set.union_subset (M.paired_pentagon ⟨hu, q, hq, hl⟩)
    (M.paired_pentagon ⟨hq, p, hu, M.linked_symm hl⟩))
    (M.finite.subset fun _ hv => hv.1.1)

theorem bisector_pentagon (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.BisectorSite a p) : pentagon p ⊆ {q | M.BisectorSite a q} := by
  rintro _ ⟨i, rfl⟩
  have hu := M.unit_rotate hp.1 i.val
  refine ⟨hu, (M.unit_partner_height h ha hu).2.mp ?_⟩
  rw [turn_iterate_third]
  exact (M.unit_partner_height h ha hp.1).2.mpr hp.2

theorem bisector_aligned (h : M.Dimer) {a p q : E} (ha : M.Short a)
    (hp : M.BisectorSite a p) (hq : M.BisectorSite a q) : p 2 = q 2 := by
  have hv := (M.unit_partner_height h ha hp.1).2.mpr hp.2
  have hw := (M.unit_partner_height h ha hq.1).2.mpr hq.2
  have hb := dist_pos.mpr ha.2.1
  have hn := hb
  rw [axial_norm (M.short_axis _ ha.1 ha.2.2)] at hn
  exact mul_right_cancel₀ (abs_pos.mp hn) (div_left_inj₀ hb.ne' |>.mp (hv.trans hw.symm))

theorem bisector_other_link (h : M.Dimer) {a p q : E} (ha : M.Short a)
    (hp : M.BisectorSite a p) (hq : M.BisectorSite a q) (hne : q ∉ pentagon p) :
    ∃ r ∈ pentagon q, M.Linked p r := by
  have hs : 0 ≤ q 2 * p 2 := by rw [M.bisector_aligned h ha hq hp]; exact mul_self_nonneg _
  have hd : ∀ j : Fin 5, (turn^[j.val]) q ≠ p :=
    fun j e => hne (pentagon_symm ⟨j, e⟩)
  obtain ⟨j, hm, hn, hlt⟩ := M.same_hemisphere_short_pair hq.1.1 hp.1.1
    (M.bisector_nonaxial h ha hq) (M.bisector_nonaxial h ha hp) hq.1.2 hp.1.2 hs hd
  exact ⟨_, ⟨j, rfl⟩, M.linked_symm ⟨hm, hp.1.1, hn, hlt⟩⟩

/-- The bisector shell is one pentagon or exactly two disjoint, linked
pentagons whenever it is nonempty. This conclusion precedes counting. -/
theorem bisector_dichotomy (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.BisectorSite a p) :
    {q | M.BisectorSite a q} = pentagon p ∨
      ∃ q, M.BisectorSite a q ∧ M.Linked p q ∧
        {r | M.BisectorSite a r} = pentagon p ∪ pentagon q := by
  by_cases hs : {q | M.BisectorSite a q} ⊆ pentagon p
  · exact Or.inl (Set.Subset.antisymm hs (M.bisector_pentagon h ha hp))
  obtain ⟨z, hz, hne⟩ := Set.not_subset.mp hs
  obtain ⟨q, hq, hl⟩ := M.bisector_other_link h ha hp hz hne
  have hqb : M.BisectorSite a q := M.bisector_pentagon h ha hz hq
  refine Or.inr ⟨q, hqb, hl, Set.Subset.antisymm ?_
    (Set.union_subset (M.bisector_pentagon h ha hp) (M.bisector_pentagon h ha hqb))⟩
  intro r hr
  by_cases hrp : r ∈ pentagon p
  · exact Or.inl hrp
  obtain ⟨s, hs, hps⟩ := M.bisector_other_link h ha hp hr hrp
  have he := M.linked_unique h hps hl
  subst s
  exact Or.inr (pentagon_symm hs)

theorem paired_structure_of_count (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.BisectorSite a p)
    (hc : {q | M.PairedSite q}.ncard ≤ {q | M.BisectorSite a q}.ncard) :
    ∃ q, M.Linked p q ∧ {r | M.BisectorSite a r} = pentagon p ∪ pentagon q ∧
      {r | M.BisectorSite a r} = {r | M.PairedSite r} ∧ {r | M.PairedSite r}.ncard = 10 := by
  obtain ⟨y, hy⟩ := (M.paired_exists_iff_bisector_exists h ha).mpr ⟨p, hp⟩
  have hten := M.paired_card_ge_ten h hy
  rcases M.bisector_dichotomy h ha hp with he|⟨q, hq, hl, he⟩
  · rw [he, pentagon_card (M.bisector_nonaxial h ha hp)] at hc
    omega
  have ht := M.linked_pentagon_card h hp.1 hq.1 hl
  have hs : {r | M.BisectorSite a r} ⊆ {r | M.PairedSite r} := by
    rw [he]
    exact Set.union_subset (M.paired_pentagon ⟨hp.1, q, hq.1, hl⟩)
      (M.paired_pentagon ⟨hq.1, p, hp.1, M.linked_symm hl⟩)
  refine ⟨q, hl, he, Set.eq_of_subset_of_ncard_le hs hc (M.finite.subset fun _ hv => hv.1.1), ?_⟩
  rw [he, ht] at hc
  exact le_antisymm hc hten

/-- Physical points in a closed ball with arbitrary center. -/
def sites (c : E) (r : ℝ) : Set E := {x | x ∈ M.X ∧ dist x c ≤ r}

theorem sites_finite (c : E) (r : ℝ) : (M.sites c r).Finite :=
  M.delone.1.bounded_finite c r

/-- Count oriented incidences in a ball, reversing them with E.2.
Both local coordinate systems are chosen for each vertex once and for all. -/
theorem dimer_population_step (h : M.Dimer) {a : E} (ha : M.Short a) (c : E) (r : ℝ) :
    (M.sites c r).ncard * {p | M.PairedSite p}.ncard ≤
    (M.sites c (r + M.d)).ncard * {p | M.BisectorSite a p}.ncard := by
  classical
  have hh : ∀ x : E, ∃ F : E ≃ᵢ E, x ∈ M.X →
      F x = 0 ∧ F '' cluster M.X (coveringRadius M.X) x = M.K := by
    intro x
    by_cases hx : x ∈ M.X
    · obtain ⟨F, hf⟩ := M.frames x hx
      exact ⟨F, fun _ => hf⟩
    · exact ⟨IsometryEquiv.refl E, fun e => (hx e).elim⟩
  choose F hF using hh
  let rev : E × E → E × E := fun u =>
    let y := (F u.1).symm u.2
    (y, F y u.1)
  have hi : Function.Involutive rev := by
    rintro ⟨x, p⟩
    simp [rev]
  rw [← Set.ncard_prod, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn rev ?_ hi.injective.injOn
    ((M.sites_finite _ _).prod (M.finite.subset fun _ hv => hv.1.1))
  rintro ⟨x, p⟩ ⟨hx, hp⟩
  let y := (F x).symm p
  have he : F x y = p := (F x).apply_symm_apply _
  have hp' : M.PairedSite (F x y) := by rw [he]; exact hp
  obtain ⟨hf, hk⟩ := hF x hx.1
  obtain ⟨hy, hd⟩ := (M.realizes_unit hf hk y).mp hp'.1
  obtain ⟨hg, hl⟩ := hF y hy
  exact ⟨⟨hy, by change dist y c ≤ r + M.d; linarith only [hd, hx.2, dist_triangle y x c]⟩,
    (M.paired_iff_bisector h ha hx.1 hy hf hk hg hl).mp hp'⟩

private theorem finite_cover_card {t : Set E} (ht : t.Finite) (s : E → Set E)
    (N : ℕ) (hs : ∀ x, (s x).ncard ≤ N) :
    (⋃ x ∈ t, s x).ncard ≤ t.ncard * N := by
  classical
  induction t, ht using Set.Finite.induction_on with
  | empty => simp
  | @insert x t hx ht ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem hx ht, Nat.add_mul, one_mul, Nat.add_comm]
    exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add (hs x) ih)

/-- A fixed finite cover of a compact ball gives uniform population bounds
after translation and positive scaling. -/
theorem sites_cover_bound {R r : ℝ} (hr : 0 < r) :
    ∃ C : ℕ, ∀ (L : ℝ), 0 < L → ∀ N : ℕ, (∀ x, (M.sites x (L * r)).ncard ≤ N) →
      ∀ c, (M.sites c (L * R)).ncard ≤ C * N := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E) R).totallyBounded r hr
  refine ⟨t.ncard, ?_⟩
  intro L hL N hN c
  let s := fun q : E => M.sites (L • q + c) (L * r)
  refine le_trans (Set.ncard_le_ncard ?_ (ht.biUnion (fun q _ => M.sites_finite (L • q + c)
    (L * r)))) (finite_cover_card ht s N (fun q => hN _))
  intro z hz
  let w := L⁻¹ • (z - c)
  have hw : L • w = z - c := smul_inv_smul₀ hL.ne' _
  have hscale : ∀ q : E, dist z (L • q + c) = L * dist w q := by
    intro q
    rw [← dist_sub_right z (L • q + c) c, add_sub_cancel_right, ← hw,
      dist_smul₀, Real.norm_eq_abs, abs_of_pos hL]
  have hwR : w ∈ Metric.closedBall (0 : E) R := by
    apply (mul_le_mul_iff_right₀ hL).mp
    rw [← hscale, smul_zero, zero_add]
    exact hz.2
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hcov hwR)
  obtain ⟨hqt, hwq⟩ := Set.mem_iUnion.mp hq
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqt, hz.1, ?_⟩⟩
  rw [hscale]
  exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hwq).le hL.le

theorem sites_max (R : ℝ) : ∃ c, ∀ x, (M.sites x R).ncard ≤ (M.sites c R).ncard := by
  obtain ⟨δ, hd, hs⟩ := M.delone.1
  obtain ⟨C, hc⟩ := M.sites_cover_bound (R := R) (r := δ / 3) (by linarith)
  have hb : ∀ x, (M.sites x (1 * (δ / 3))).ncard ≤ 1 := by
    intro x
    apply (Set.ncard_le_one (M.sites_finite _ _)).mpr
    intro p hp q hq
    by_contra he
    linarith only [hs p hp.1 q hq.1 he, hp.2, hq.2, hd, dist_triangle_right p q x]
  have ht := hc 1 (by norm_num) 1 hb
  simp only [one_mul, mul_one] at ht
  let f := fun x => (M.sites x R).ncard
  have hf : (Set.range f).Finite :=
    (Set.finite_Iic C).subset (by rintro _ ⟨x, rfl⟩; exact ht x)
  obtain ⟨m, hm, hmax⟩ := hf.toFinset.exists_max_image id
    ⟨f 0, hf.mem_toFinset.mpr ⟨0, rfl⟩⟩
  obtain ⟨c, rfl⟩ := hf.mem_toFinset.mp hm
  exact ⟨c, fun x => hmax (f x) (hf.mem_toFinset.mpr ⟨x, rfl⟩)⟩

/-- A bounded-length incidence relation cannot have uniformly higher
out-degree than in-degree. A ball of maximal population at radius R is
used to avoid boundary asymptotics or a density assumption. -/
theorem sites_growth_obstruction {m p : ℕ}
    (step : ∀ c r, (M.sites c r).ncard * m ≤ (M.sites c (r + M.d)).ncard * p) :
    m ≤ p := by
  by_contra! h
  obtain ⟨C, hC⟩ := M.sites_cover_bound (R := 2) (r := 1) (by norm_num)
  let n := C * p + 1
  let R : ℝ := n * M.d
  have hn : 0 < n := Nat.succ_pos _
  have hR : 0 < R := mul_pos (by exact_mod_cast hn) M.positive
  obtain ⟨c, hc⟩ := M.sites_max R
  let k := (M.sites c R).ncard
  obtain ⟨x, hx⟩ := M.delone.nonempty
  have hk : 0 < k := lt_of_lt_of_le ((Set.ncard_pos (M.sites_finite x R)).mpr
    ⟨x, hx, by rw [dist_self]; exact hR.le⟩) (hc x)
  have hg : ∀ i : ℕ, i * k ≤ (M.sites c (R + i * M.d)).ncard * p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hs : k ≤ (M.sites c (R + i * M.d)).ncard := by
        refine Set.ncard_le_ncard ?_ (M.sites_finite _ _)
        intro z hz
        exact ⟨hz.1, hz.2.trans (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) M.positive.le))⟩
      have hm := Nat.mul_le_mul_left (M.sites c (R + i * M.d)).ncard (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hm
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (Nat.add_le_add ih hs).trans (hm.trans (step _ _))
  have hub := hC R hR k (by rw [mul_one]; exact hc) c
  have he : R + (n : ℝ) * M.d = R * 2 := by change R + R = R * 2; ring
  have hlow := hg n
  rw [he] at hlow
  have hbad := hlow.trans (Nat.mul_le_mul_right p hub)
  have hlt : C * k * p < n * k := by
    unfold n
    rw [add_mul, one_mul, mul_right_comm C p k]
    exact Nat.lt_add_of_pos_right hk
  exact hlt.not_ge hbad

theorem dimer_count_le (h : M.Dimer) {a : E} (ha : M.Short a) :
    {q | M.PairedSite q}.ncard ≤ {q | M.BisectorSite a q}.ncard :=
  M.sites_growth_obstruction (M.dimer_population_step h ha)

/-- Lemma E2. In a nonempty paired shell the two linked pentagons exhaust
both sets. The conclusion is in the actual common cluster of the model. -/
theorem paired_shell_structure (h : M.Dimer) {a : E} (ha : M.Short a)
    (hm : ∃ y, M.PairedSite y) :
    ∃ p q, M.Linked p q ∧ {r | M.BisectorSite a r} = pentagon p ∪ pentagon q ∧
      {r | M.BisectorSite a r} = {r | M.PairedSite r} ∧ {r | M.PairedSite r}.ncard = 10 := by
  obtain ⟨p, hp⟩ := (M.paired_exists_iff_bisector_exists h ha).mp hm
  exact ⟨p, M.paired_structure_of_count h ha hp (M.dimer_count_le h ha)⟩

theorem dimer_shell_eq (h : M.Dimer) {a : E} (ha : M.Short a) :
    {r | M.BisectorSite a r} = {r | M.PairedSite r} := by
  by_cases hm : ∃ y, M.PairedSite y
  · obtain ⟨_, _, _, _, he, _⟩ := M.paired_shell_structure h ha hm
    exact he
  · have hb := mt (M.paired_exists_iff_bisector_exists h ha).mpr hm
    exact Set.ext fun r => ⟨fun e => (hb ⟨r, e⟩).elim, fun e => (hm ⟨r, e⟩).elim⟩

theorem dimer_count_eq (h : M.Dimer) {a : E} (ha : M.Short a) :
    {q | M.PairedSite q}.ncard = {q | M.BisectorSite a q}.ncard := by
  rw [M.dimer_shell_eq h ha]

/-- Signed height in the direction of the unique short point. -/
def signedHeight (a p : E) : ℝ := p 2 * a 2 / dist a 0

theorem signedHeight_constant (a p : E) (n : ℕ) :
    signedHeight a ((turn^[n]) p) = signedHeight a p := by
  rw [signedHeight, turn_iterate_third, signedHeight]

theorem signedHeight_abs {a : E} (ha : M.Short a) (p : E) :
    |signedHeight a p| = |p 2| := by
  have hb := dist_pos.mpr ha.2.1
  rw [signedHeight, abs_div, abs_mul, abs_of_pos hb,
    ← axial_norm (M.short_axis _ ha.1 ha.2.2), mul_div_cancel_right₀ _ hb.ne']

/-- Full radius and oriented height bounds of E1, in physical units. -/
theorem dimer_unit_ring_bounds (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.UnitSite p) (hpa : ¬ Axial p) :
    M.d / ringChord ≤ ringRadius p ∧
    -Real.sqrt (M.d ^ 2 - (M.d / ringChord) ^ 2) ≤ signedHeight a p ∧
    signedHeight a p ≤ dist a 0 / 2 ∧
    (signedHeight a p = dist a 0 / 2 ↔ dist p a = M.d) := by
  refine ⟨M.ring_radius_ge hp.1 hpa, ?_, M.unit_partner_height h ha hp⟩
  apply (abs_le.mp (show |signedHeight a p| ≤ Real.sqrt (M.d ^ 2 -
      (M.d / ringChord) ^ 2) from ?_)).1
  rw [M.signedHeight_abs ha, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (M.unit_ring_height_sq_le hp.1 hpa hp.2)

theorem paired_iff_top_height (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.UnitSite p) : M.PairedSite p ↔ signedHeight a p = dist a 0 / 2 := by
  rw [signedHeight, (M.unit_partner_height h ha hp).2]
  have he : M.BisectorSite a p ↔ M.PairedSite p :=
    Set.ext_iff.mp (M.dimer_shell_eq h ha) p
  exact he.symm.trans ⟨fun hb => hb.2, fun hd => ⟨hp, hd⟩⟩

theorem unpaired_height_lt (h : M.Dimer) {a p : E} (ha : M.Short a)
    (hp : M.UnitSite p) (hne : ¬ M.PairedSite p) : signedHeight a p < dist a 0 / 2 :=
  lt_of_le_of_ne (M.unit_partner_height h ha hp).1 (mt (M.paired_iff_top_height h ha hp).mpr hne)

/-- Even before ruling out paired rings, a single unpaired unit ring
forces every other unit ring onto the strictly opposite hemisphere. -/
theorem unpaired_opposite {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (hpa : ¬ Axial p) (hqa : ¬ Axial q) (hne : ¬ M.PairedSite p)
    (hd : q ∉ pentagon p) : q 2 * p 2 < 0 := by
  by_contra! hs
  obtain ⟨j, hm, hn, hlt⟩ := M.same_hemisphere_short_pair hq.1 hp.1 hqa hpa hq.2 hp.2 hs
    (fun i e => hd (pentagon_symm ⟨i, e⟩))
  exact hne ⟨hp, _, M.unit_rotate hq j.val, M.linked_symm ⟨hm, hp.1, hn, hlt⟩⟩

theorem unpaired_two_orbits {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (hpa : ¬ Axial p) (hqa : ¬ Axial q)
    (hnp : ¬ M.PairedSite p) (hnq : ¬ M.PairedSite q) (hd : q ∉ pentagon p)
    {r : E} (hr : M.UnitSite r) (hra : ¬ Axial r) :
    r ∈ pentagon p ∪ pentagon q := by
  by_contra he
  have hqp := M.unpaired_opposite hp hq hpa hqa hnp hd
  have hrp := M.unpaired_opposite hp hr hpa hra hnp (fun e => he (Or.inl e))
  have hrq := M.unpaired_opposite hq hr hqa hra hnq (fun e => he (Or.inr e))
  have hpos := mul_pos_of_neg_of_neg hrp hrq
  have hneg := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r 2)) hqp.le
  rw [show r 2 * p 2 * (r 2 * q 2) = r 2 ^ 2 * (q 2 * p 2) by ring] at hpos
  exact hpos.not_ge hneg

/-- A short edge in the physical Delone set. -/
def Partners (x y : E) : Prop := x ∈ M.X ∧ y ∈ M.X ∧ x ≠ y ∧ dist x y < M.d

theorem partners_symm {x y : E} (hxy : M.Partners x y) : M.Partners y x :=
  ⟨hxy.2.1, hxy.1, hxy.2.2.1.symm, by rw [dist_comm]; exact hxy.2.2.2⟩

theorem partners_unique (h : M.Dimer) {x y z : E} (hy : M.Partners x y)
    (hz : M.Partners x z) : y = z := by
  obtain ⟨F, hf, hk⟩ := M.frames x hy.1
  have hs : ∀ u, M.Partners x u → M.Short (F u) := by
    intro u hu
    exact (M.realizes_short hy.1 hf hk u).mpr ⟨hu.2.1, hu.2.2.1.symm,
      by rw [dist_comm]; exact hu.2.2.2⟩
  exact F.injective (h.unique (hs _ hy) (hs _ hz))

theorem partners_length (h : M.Dimer) {a x y : E} (ha : M.Short a)
    (hy : M.Partners x y) : dist x y = dist a 0 := by
  obtain ⟨F, hf, hk⟩ := M.frames y hy.2.1
  have hs := (M.realizes_short hy.2.1 hf hk x).mpr ⟨hy.1, hy.2.2⟩
  rw [← F.dist_eq x y, hf, h.unique hs ha]

def pairCenter (x y : E) : E := (2 : ℝ)⁻¹ • (x + y)

theorem pairCenter_comm (x y : E) : pairCenter x y = pairCenter y x := by
  rw [pairCenter, add_comm, pairCenter]

theorem pairCenter_sq_identity (x y u v : E) :
    4 * dist (pairCenter x y) (pairCenter u v) ^ 2 + dist x y ^ 2 + dist u v ^ 2 =
      dist x u ^ 2 + dist x v ^ 2 + dist y u ^ 2 + dist y v ^ 2 := by
  simp only [pairCenter, dist_sq_xyz, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

theorem partners_cross_distance (h : M.Dimer) {x y u v : E}
    (hxy : M.Partners x y) (huv : M.Partners u v)
    (hne : pairCenter x y ≠ pairCenter u v) : M.d ≤ dist x u := by
  by_contra! hd
  by_cases he : x = u
  · subst u
    exact hne (congrArg (pairCenter x) (M.partners_unique h hxy huv))
  have hxu : M.Partners x u := ⟨hxy.1, huv.1, he, hd⟩
  have hy := M.partners_unique h hxy hxu
  have hv := M.partners_unique h huv (M.partners_symm hxu)
  exact hne (by rw [hy, hv, pairCenter_comm])

/-- The midpoint separation in E3, for actual dimers anywhere in X. -/
theorem pairCenter_separation (h : M.Dimer) {a x y u v : E} (ha : M.Short a)
    (hxy : M.Partners x y) (huv : M.Partners u v)
    (hne : pairCenter x y ≠ pairCenter u v) :
    M.d ^ 2 - dist a 0 ^ 2 / 2 ≤ dist (pairCenter x y) (pairCenter u v) ^ 2 := by
  have h₁ := M.partners_cross_distance h hxy huv hne
  have h₂ := M.partners_cross_distance h hxy (M.partners_symm huv)
    (by rw [pairCenter_comm v u]; exact hne)
  have h₃ := M.partners_cross_distance h (M.partners_symm hxy) huv
    (by rw [pairCenter_comm y x]; exact hne)
  have h₄ := M.partners_cross_distance h (M.partners_symm hxy) (M.partners_symm huv)
    (by rw [pairCenter_comm y x, pairCenter_comm v u]; exact hne)
  have he := pairCenter_sq_identity x y u v
  rw [M.partners_length h ha hxy, M.partners_length h ha huv] at he
  linarith only [he, (sq_le_sq₀ M.positive.le dist_nonneg).mpr h₁,
    (sq_le_sq₀ M.positive.le dist_nonneg).mpr h₂, (sq_le_sq₀ M.positive.le dist_nonneg).mpr h₃,
    (sq_le_sq₀ M.positive.le dist_nonneg).mpr h₄]

theorem paired_unit_midpoint (h : M.Dimer) {a p q : E} (ha : M.Short a)
    (hp : M.UnitSite p) (hq : M.UnitSite q) (hl : M.Linked p q) :
    dist (pairCenter 0 a) (pairCenter p q) ^ 2 = M.d ^ 2 - dist a 0 ^ 2 / 2 := by
  have he : ∀ z, M.PairedSite z → M.BisectorSite a z := by
    intro z hz
    exact (Set.ext_iff.mp (M.dimer_shell_eq h ha) z).mpr hz
  have hb := he p ⟨hp, q, hq, hl⟩
  have hb' := he q ⟨hq, p, hp, M.linked_symm hl⟩
  have hs := pairCenter_sq_identity 0 a p q
  rw [dist_comm 0 a, M.linked_length h ha hl, dist_comm 0 p, hp.2, dist_comm 0 q, hq.2,
    dist_comm a p, hb.2, dist_comm a q, hb'.2] at hs
  linarith only [hs]

end Model
end Fivefold
end
