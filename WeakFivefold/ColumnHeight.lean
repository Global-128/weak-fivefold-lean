module

public import WeakFivefold.Dimer
public import WeakFivefold.ChartCycle
public import WeakFivefold.Packing

@[expose] public section

/-! Quantitative separation for unpaired rings in the two-ray case, at
the original scale. Only the last step uses the signed chart coordinates. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

theorem shell_height (h : M.BothRays) {p : E} (hp : M.UnitSite p) (hn : ¬ Axial p) :
    |p 2| < M.d / 2 := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  have hs := (M.realizes_unit hf hk (F.symm p)).mp (by rwa [F.apply_symm_apply])
  have ht := M.column_height h hx hf hk hs.1 (by rwa [F.apply_symm_apply]) hs.2
  rwa [F.apply_symm_apply] at ht

theorem column_short_bound (h : M.BothRays) {p a : E} (hp : M.UnitSite p)
    (hn : ¬ Axial p) (ha : M.Short a) : 2 * (p 2 * a 2) ≤ dist a 0 ^ 2 := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  have hs := (M.realizes_unit hf hk (F.symm p)).mp (by rwa [F.apply_symm_apply])
  have ht := (M.realizes_short hx hf hk (F.symm a)).mp (by rwa [F.apply_symm_apply])
  have hd := M.column_separation h hx hf hk ht.1
    (by rw [F.apply_symm_apply]; exact M.short_axis _ ha.1 ha.2.2)
    hs.1 (by rwa [F.apply_symm_apply])
  rw [F.symm.dist_eq] at hd
  linarith only [M.unit_partner_distance_sq ha hp, pow_le_pow_left₀ M.positive.le hd 2]

theorem unit_radius_identity {p : E} (hp : M.UnitSite p) :
    ringRadius p ^ 2 + p 2 ^ 2 = M.d ^ 2 := by
  rw [ringRadius_sq, ← hp.2, dist_sq_xyz]
  simp [ringRadiusSq]

private theorem radius_floor {p : E} (hp : M.UnitSite p) {a b : ℝ}
    (hb : 0 ≤ b) (hab : a^2 + b^2 ≤ 1) (ha : |p 2| ≤ a * M.d) :
    b * M.d ≤ ringRadius p := by
  apply (sq_le_sq₀ (mul_nonneg hb M.positive.le) (show 0 ≤ ringRadius p from Real.sqrt_nonneg _)).mp
  have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hh
  nlinarith only [hh, M.unit_radius_identity hp, mul_le_mul_of_nonneg_right hab (sq_nonneg M.d)]

theorem low_ring_close (h : M.BothRays) {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (hq' : ¬ Axial q) (ha : |p 2| ≤ 32 / 100 * M.d) :
    ∃ i : Fin 5, dist ((turn^[i.val]) q) p < M.d := by
  have hd := M.positive
  have hb : |q 2| ≤ 1 / 2 * M.d := by linarith [M.shell_height h hq hq']
  have rp := M.radius_floor hp (b := 947/1000) (by norm_num) (by norm_num) ha
  have rq := M.radius_floor hq (b := 866/1000) (by norm_num) (by norm_num) hb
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
  have hvp : 809 / 1000 * (866 / 1000 * M.d) * (947 / 1000 * M.d) ≤
      v 0 * p 0 + v 1 * p 1 := prod.trans hi
  refine ⟨i, (sq_lt_sq₀ dist_nonneg hd.le).mp ?_⟩
  change dist v p ^ 2 < M.d ^ 2
  rw [dist_sq_xyz, eq]
  rw [eq] at hv
  nlinarith only [hv,hu,hvp,hz,sq_pos_of_pos hd]

theorem unpaired_tall (h : M.BothRays) {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (hq' : ¬ Axial q) (hne : ¬ M.PairedSite p) (hd : q ∉ pentagon p) :
    32 / 100 * M.d < |p 2| := by
  by_contra! ha
  obtain ⟨i,hi⟩ := M.low_ring_close h hp hq hq' ha
  have hv := M.unit_rotate hq i.val
  exact hne ⟨hp,_,hv,hp.1,hv.1,fun e => hd (pentagon_symm ⟨i,e.symm⟩),by rwa [dist_comm]⟩

theorem two_ring_short_gap (h : M.BothRays) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (hp' : ¬ Axial p) (hq' : ¬ Axial q)
    (np : ¬ M.PairedSite p) (nq : ¬ M.PairedSite q) (hd : q ∉ pentagon p)
    {a : E} (ha : M.Short a) : 64 / 100 * M.d < dist a 0 := by
  have tallp := M.unpaired_tall h hp hq hq' np hd
  have tallq := M.unpaired_tall h hq hp hp' nq (fun e => hd (pentagon_symm e))
  have prod := M.unpaired_opposite hp hq hp' hq' np hd
  have aux (z : E) (hz : M.UnitSite z) (hn : ¬ Axial z)
      (ht : 32 / 100 * M.d < |z 2|) (hs : 0 ≤ z 2 * a 2) :
      64 / 100 * M.d < dist a 0 := by
    have hm := M.column_short_bound h hz hn ha
    rw [← abs_of_nonneg hs, abs_mul, ← axial_norm (M.short_axis a ha.1 ha.2.2)] at hm
    apply lt_of_mul_lt_mul_right _ (dist_nonneg (x := a) (y := (0:E)))
    nlinarith only [hm, mul_lt_mul_of_pos_right ht (dist_pos.mpr ha.2.1)]
  by_cases e : 0 ≤ p 2 * a 2
  · exact aux p hp hp' tallp e
  · apply aux q hq hq' tallq
    rcases mul_neg_iff.mp prod with ⟨u,v⟩|⟨u,v⟩ <;>
      rcases mul_neg_iff.mp (lt_of_not_ge e) with ⟨w,l⟩|⟨w,l⟩ <;>
      first | exact mul_nonneg u.le l.le | exact mul_nonneg_of_nonpos_of_nonpos u.le l.le | linarith

theorem two_ring_gap_physical (h : M.BothRays) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (hp' : ¬ Axial p) (hq' : ¬ Axial q)
    (np : ¬ M.PairedSite p) (nq : ¬ M.PairedSite q) (hd : q ∉ pentagon p) :
    Fivefold.Coordinates.ShortGap M := by
  intro x hx y hy he ht
  obtain ⟨F,hf,hk⟩ := M.frames y hy
  have hs := (M.realizes_short hy hf hk x).mpr ⟨hx,he,ht⟩
  have hh := M.two_ring_short_gap h hp hq hp' hq' np nq hd hs
  rw [← hf, F.dist_eq] at hh
  linarith [M.positive]

end Fivefold.Model
