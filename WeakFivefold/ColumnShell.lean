module

public import WeakFivefold.ColumnHeight

@[expose] public section

/-! A spherical shell on two-sided columns meets at most two off-axis
pentagons. A low site forces all other orbits to pass through a single
neighbor. If every site is high, each hemisphere has only one orbit. -/
noncomputable section
namespace Fivefold.Model

theorem pentagon_transitive {p q r : E} (a : p ∈ pentagon q) (b : q ∈ pentagon r) :
    p ∈ pentagon r := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  change ∃ k : Fin 5, (turn^[k.val]) r = (turn^[i.val]) ((turn^[j.val]) r)
  rw [← Function.iterate_add_apply]
  by_cases h : i.val + j.val < 5
  · exact ⟨⟨_,h⟩,rfl⟩
  · refine ⟨⟨i.val + j.val - 5,by omega⟩,?_⟩
    change (turn^[i.val + j.val - 5]) r = _
    conv => rhs; rw [show i.val+j.val = (i.val+j.val - 5)+5 by omega,
      Function.iterate_add_apply, turn_iterate_five_apply]

variable (M : Model)

private theorem shell_bisect {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (e : M.Linked p q) {T : E ≃ᵢ E} (ht : T p = 0)
    (hm : ∀ z ∈ M.K, dist z p ≤ 2 * coveringRadius M.X → T z ∈ M.K) :
    M.UnitSite (T 0) ∧ Axial (T q) ∧ (T q) 2 = 2 * (T 0) 2 := by
  have ht0 : M.UnitSite (T 0) := by
    refine ⟨hm 0 M.origin ?_, ?_⟩
    · rw [dist_comm, hp.2]; exact M.visible
    · simpa only [ht, dist_comm (0:E) p, hp.2] using T.dist_eq 0 p
  have hq' : M.Short (T q) :=
    ⟨hm _ hq.1 (by rw [dist_comm]; exact e.2.2.2.le.trans M.visible),
     fun w => e.2.2.1 (T.injective (ht.trans w.symm)),
     by rw [← ht, T.dist_eq, dist_comm]; exact e.2.2.2⟩
  have ax := M.short_axis _ hq'.1 hq'.2.2
  refine ⟨ht0,ax,?_⟩
  have he := M.unit_partner_distance_sq hq' ht0
  rw [T.dist_eq, dist_comm, hq.2, axial_norm ax, sq_abs] at he
  have hn := dist_pos.mpr hq'.2.1
  rw [axial_norm ax] at hn
  apply mul_right_cancel₀ (abs_pos.mp hn)
  linarith

theorem shell_link_unique {p q r : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (hr : M.UnitSite r) (e : M.Linked p q) (e' : M.Linked p r) : q = r := by
  obtain ⟨T,ht,hm⟩ := M.recenter hp.1
  obtain ⟨_,aq,h1⟩ := M.shell_bisect hp hq e ht hm
  obtain ⟨_,ar,h2⟩ := M.shell_bisect hp hr e' ht hm
  apply T.injective
  apply dist_eq_zero.mp
  rw [axial_distance aq ar, h1, h2, sub_self, abs_zero]

theorem shell_half_link {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q) (e : M.Linked p q) :
    ∃ z, M.UnitSite z ∧ ¬ Axial z ∧ dist p q = 2 * |z 2| := by
  obtain ⟨T,ht,hm⟩ := M.recenter hp.1
  obtain ⟨hz,aq,h1⟩ := M.shell_bisect hp hq e ht hm
  have he : dist p q = 2 * |T 0 2| := by
    rw [dist_comm, ← T.dist_eq q p, ht, axial_norm aq, h1, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨_,hz,fun az => ?_,he⟩
  rw [← axial_norm az, hz.2] at he
  linarith [e.2.2.2,M.positive]

theorem low_site_orbits (h : M.BothRays) {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (hq' : ¬ Axial q) (ha : |p 2| ≤ 32 / 100 * M.d) (hd : q ∉ pentagon p)
    {r : E} (hr : M.UnitSite r) (hr' : ¬ Axial r) : r ∈ pentagon p ∪ pentagon q := by
  by_cases he : r ∈ pentagon p
  · exact Or.inl he
  obtain ⟨i,hi⟩ := M.low_ring_close h hp hq hq' ha
  obtain ⟨j,hj⟩ := M.low_ring_close h hp hr hr' ha
  have qi := M.unit_rotate hq i.val
  have rj := M.unit_rotate hr j.val
  have eq := M.shell_link_unique hp qi rj
    ⟨hp.1,qi.1,fun e => hd (pentagon_symm ⟨i,e.symm⟩),by rwa [dist_comm]⟩
    ⟨hp.1,rj.1,fun e => he (pentagon_symm ⟨j,e.symm⟩),by rwa [dist_comm]⟩
  exact Or.inr (pentagon_transitive (pentagon_symm ⟨j,eq.symm⟩) ⟨i,rfl⟩)

def TallShell : Prop := ∀ p, M.UnitSite p → ¬ Axial p → 32 / 100 * M.d < |p 2|

private theorem tall_radius (h : M.BothRays) (ht : M.TallShell) {p : E}
    (hp : M.UnitSite p) (hn : ¬ Axial p) :
    866 / 1000 * M.d ≤ ringRadius p ∧ ringRadius p ≤ 948 / 1000 * M.d := by
  have lo := pow_le_pow_left₀ (by have := M.positive; positivity) (ht p hp hn).le 2
  have hi := pow_le_pow_left₀ (abs_nonneg _) (M.shell_height h hp hn).le 2
  rw [sq_abs] at lo hi
  have hr : 0 ≤ ringRadius p := Real.sqrt_nonneg _
  have hd := M.positive
  constructor
  · apply (sq_le_sq₀ (by positivity) hr).mp
    nlinarith only [hi,M.unit_radius_identity hp,sq_nonneg M.d]
  · apply (sq_le_sq₀ hr (by positivity)).mp
    nlinarith only [lo,M.unit_radius_identity hp,sq_nonneg M.d]

private theorem tall_azimuth (h : M.BothRays) (ht : M.TallShell) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (aq : ¬ Axial q)
    (hs : 0 ≤ p 2 * q 2) : ∃ i : Fin 5, dist ((turn^[i.val]) p) q < 64 / 100 * M.d := by
  have hd := M.positive
  obtain ⟨i,hi⟩ := exists_turn_horizontal_dot_ge p q
  have rp := M.tall_radius h ht hp ap
  have rq := M.tall_radius h ht hq aq
  have dz : |p 2 - q 2| ≤ 18 / 100 * M.d := by
    have a := ht p hp ap
    have b := ht q hq aq
    have c := M.shell_height h hp ap
    have d := M.shell_height h hq aq
    rw [abs_lt] at c d
    rw [abs_le]
    rcases mul_nonneg_iff.mp hs with ⟨u,v⟩|⟨u,v⟩
    · rw [abs_of_nonneg u] at a
      rw [abs_of_nonneg v] at b
      constructor <;> linarith
    · rw [abs_of_nonpos u] at a
      rw [abs_of_nonpos v] at b
      constructor <;> linarith
  have dr : |ringRadius p - ringRadius q| ≤ 82 / 1000 * M.d := by
    rw [abs_le]; constructor <;> linarith
  have dr2 := pow_le_pow_left₀ (abs_nonneg _) dr 2
  have dz2 := pow_le_pow_left₀ (abs_nonneg _) dz 2
  rw [sq_abs] at dr2 dz2
  have rp0 : 0 ≤ ringRadius p := Real.sqrt_nonneg _
  have rq0 : 0 ≤ ringRadius q := Real.sqrt_nonneg _
  have prod := mul_le_mul rp.2 rq.2 rq0 (by positivity)
  have dot := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cos36_lower rp0) rq0).trans hi
  let v := (turn^[i.val]) p
  have hv : v 0 ^ 2 + v 1 ^ 2 = ringRadius p ^ 2 := by
    rw [← ringRadius_iterate_turn p i.val,ringRadius_sq]; rfl
  have hu : q 0 ^ 2 + q 1 ^ 2 = ringRadius q ^ 2 := (ringRadius_sq q).symm
  have hvz : v 2 = p 2 := turn_iterate_third p i.val
  have dot' : 809 / 1000 * ringRadius p * ringRadius q ≤ v 0 * q 0 + v 1 * q 1 := dot
  refine ⟨i, (sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ 64 / 100 * M.d)).mp ?_⟩
  change dist v q ^ 2 < _
  rw [dist_sq_xyz, hvz]
  linarith only [dr2,dz2,dot',prod,hv,hu,sq_pos_of_pos hd]

theorem tall_same_orbit (h : M.BothRays) (ht : M.TallShell) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (aq : ¬ Axial q)
    (hs : 0 ≤ p 2 * q 2) : q ∈ pentagon p := by
  obtain ⟨i,hi⟩ := M.tall_azimuth h ht hp hq ap aq hs
  by_contra he
  have hv := M.unit_rotate hp i.val
  obtain ⟨z,hz,ha,hb⟩ := M.shell_half_link hv hq
    ⟨hv.1,hq.1,fun e => he ⟨i,e⟩,by linarith [M.positive]⟩
  linarith [ht z hz ha]

theorem column_two_orbits (h : M.BothRays) :
    ∃ p q, M.UnitSite p ∧ ¬ Axial p ∧ M.UnitSite q ∧ ¬ Axial q ∧
      ∀ r, M.UnitSite r → ¬ Axial r → r ∈ pentagon p ∪ pentagon q := by
  by_cases ht : M.TallShell
  · obtain ⟨p,hpm,ap,hpd⟩ := M.witness
    have hp : M.UnitSite p := ⟨hpm,hpd⟩
    by_cases hex : ∃ q, M.UnitSite q ∧ ¬ Axial q ∧ q ∉ pentagon p
    · obtain ⟨q,hq,aq,hd⟩ := hex
      have pn : p 2 * q 2 < 0 := lt_of_not_ge fun hs => hd (M.tall_same_orbit h ht hp hq ap aq hs)
      refine ⟨p,q,hp,ap,hq,aq,fun r hr ar => ?_⟩
      by_cases u : 0 ≤ p 2 * r 2
      · exact Or.inl (M.tall_same_orbit h ht hp hr ap ar u)
      · have v : 0 ≤ q 2 * r 2 := by
          rcases mul_neg_iff.mp pn with ⟨a,b⟩|⟨a,b⟩ <;>
            rcases mul_neg_iff.mp (lt_of_not_ge u) with ⟨c,d⟩|⟨c,d⟩ <;>
            first | exact mul_nonneg b.le d.le | exact mul_nonneg_of_nonpos_of_nonpos b.le d.le | linarith
        exact Or.inr (M.tall_same_orbit h ht hq hr aq ar v)
    · exact ⟨p,p,hp,ap,hp,ap,fun r hr ar => Or.inl (by by_contra ne; exact hex ⟨r,hr,ar,ne⟩)⟩
  · unfold TallShell at ht
    push Not at ht
    obtain ⟨p,hp,ap,hl⟩ := ht
    by_cases hex : ∃ q, M.UnitSite q ∧ ¬ Axial q ∧ q ∉ pentagon p
    · obtain ⟨q,hq,aq,hd⟩ := hex
      exact ⟨p,q,hp,ap,hq,aq,fun _ hr ar => M.low_site_orbits h hp hq aq hl hd hr ar⟩
    · exact ⟨p,p,hp,ap,hp,ap,fun r hr ar => Or.inl (by by_contra ne; exact hex ⟨r,hr,ar,ne⟩)⟩

end Fivefold.Model
