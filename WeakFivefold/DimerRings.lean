module

public import WeakFivefold.Reciprocity
public import WeakFivefold.ChartCycle
public import WeakFivefold.RingAxial

@[expose] public section

/-! Quantitative two-ring separation for isolated dimers. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

theorem dimer_height_limit {q : E} (hq : M.UnitSite q) (aq : ¬ Axial q) :
    |q 2| ≤ 527 / 1000 * M.d := by
  have hd := M.positive
  have hr := M.radius_floor_085 hq.1 aq
  have hh := radial_pythagoras q
  rw [hq.2] at hh
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  nlinarith only [hh,pow_le_pow_left₀ (by positivity) hr.le 2,sq_nonneg M.d]

theorem dimer_ring_tall (h : M.Dimer) {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (aq : ¬ Axial q) (hne : q ∉ pentagon p) : 29 / 100 * M.d < |p 2| := by
  by_contra! ha
  have hd := M.positive
  have hb := M.dimer_height_limit hq aq
  have rp : 957 / 1000 * M.d ≤ ringRadius p := by
    have hh := radial_pythagoras p
    rw [hp.2] at hh
    have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at he
    apply (sq_le_sq₀ (by positivity) (show 0 ≤ ringRadius p from Real.sqrt_nonneg _)).mp
    nlinarith only [hh,he,sq_nonneg M.d]
  have rq := (M.radius_floor_085 hq.1 aq).le
  obtain ⟨i,hi⟩ := exists_turn_horizontal_dot_ge q p
  have prod := mul_le_mul (mul_le_mul cos36_lower rq (by positivity) cos36_pos.le) rp
      (by positivity) (mul_nonneg cos36_pos.le (Real.sqrt_nonneg _))
  have z := mul_le_mul hb ha (abs_nonneg _) (by positivity)
  rw [← abs_mul] at z
  have hz := (abs_le.mp z).1
  let v := (turn^[i.val]) q
  have eq : v 2 = q 2 := turn_iterate_third q i.val
  have hv := dist_sq_xyz v 0
  have hu := dist_sq_xyz p 0
  rw [(M.unit_rotate hq i.val).2] at hv
  rw [hp.2] at hu
  simp only [PiLp.zero_apply, sub_zero] at hv hu
  have hvp : 809 / 1000 * (85 / 100 * M.d) * (957 / 1000 * M.d) ≤
      v 0 * p 0 + v 1 * p 1 := prod.trans hi
  have hunit : M.UnitSite v := M.unit_rotate hq i.val
  exact M.no_paired_site h v ⟨hunit,p,hp,hunit.1,hp.1,fun he => hne (pentagon_symm ⟨i,he⟩),
    (sq_lt_sq₀ dist_nonneg hd.le).mp (by
      change dist v p ^ 2 < M.d ^ 2
      rw [dist_sq_xyz, eq]
      rw [eq] at hv
      linarith only [hv,hu,hvp,hz,sq_pos_of_pos hd])⟩

theorem dimer_positive_ring {p q a : E} (hs : q 2 * p 2 < 0) :
    0 ≤ signedHeight a p ∨ 0 ≤ signedHeight a q := by
  by_cases hp : 0 ≤ p 2 * a 2
  · exact Or.inl (div_nonneg hp dist_nonneg)
  right
  apply div_nonneg _ dist_nonneg
  rcases mul_neg_iff.mp hs with ⟨u,v⟩|⟨u,v⟩ <;>
    rcases mul_neg_iff.mp (lt_of_not_ge hp) with ⟨w,l⟩|⟨w,l⟩ <;>
    first | exact mul_nonneg u.le l.le | exact mul_nonneg_of_nonpos_of_nonpos u.le l.le | linarith

theorem dimer_distinct_rings (h : M.Dimer) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (aq : ¬ Axial q)
    (hd : q ∉ pentagon p) :
    q 2 * p 2 < 0 ∧ 29 / 100 * M.d < |p 2| ∧ 29 / 100 * M.d < |q 2| ∧
    ∀ a, M.Short a → 58 / 100 * M.d < dist a 0 := by
  have hs := M.dimer_distinct_opposite h hp hq ap aq hd
  have ht := M.dimer_ring_tall h hp hq aq hd
  have hu := M.dimer_ring_tall h hq hp ap (fun e => hd (pentagon_symm e))
  refine ⟨hs,ht,hu,fun a ha => ?_⟩
  rcases dimer_positive_ring (a := a) hs with hpos|hpos
  · rw [← M.signedHeight_abs ha p, abs_of_nonneg hpos] at ht
    linarith only [ht,M.dimer_height_strict h ha hp]
  · rw [← M.signedHeight_abs ha q, abs_of_nonneg hpos] at hu
    linarith only [hu,M.dimer_height_strict h ha hq]

theorem dimer_gap_physical (h : M.Dimer) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (aq : ¬ Axial q)
    (hd : q ∉ pentagon p) : Fivefold.Coordinates.ShortGap M := by
  intro x hx y hy he ht
  obtain ⟨F,hf,hk⟩ := M.frames y hy
  have hs := (M.realizes_short hy hf hk x).mpr ⟨hx,he,ht⟩
  have hh := (M.dimer_distinct_rings h hp hq ap aq hd).2.2.2 _ hs
  rwa [← hf,F.dist_eq] at hh

end Fivefold.Model
