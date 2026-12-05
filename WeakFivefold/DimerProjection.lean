module

public import WeakFivefold.DimerAxial

@[expose] public section

/-! The transverse and signed partner estimates for a visible long side.
The last separation inequality concerning the two ends of an active
dimer is deliberately independent of these estimates. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

theorem min_transverse_square : (7236 / 10000 : ℝ) ≤ (1 / ringChord) ^ 2 := by
  have hs : (223606:ℝ) / 100000 < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos ringChord_pos),ringChord_sq,cos72]
  linarith only [hs]

theorem axial_partner_side (h : M.Dimer) {a z : E} (ha : M.Short a) (hz : z ∈ M.K)
    (hd : M.d < dist z 0) : M.d ≤ dist z a := by
  by_contra! he
  have hn : a ≠ z := fun eq => hd.not_ge (eq ▸ ha.2.2.le)
  have hzero := M.linked_unique h
    (show M.Linked a z from ⟨ha.1,hz,hn,by rwa [dist_comm]⟩) ⟨ha.1,M.origin,ha.2.1,ha.2.2⟩
  rw [hzero,dist_self] at hd
  exact hd.not_ge M.positive.le

private theorem dimer_side_project {a w : E} {t k : ℝ}
    (ha : M.Short a) (hd : M.d ≤ dist w a)
    (hw : dist w 0 ^ 2 = M.d ^ 2 * (1+k))
    (he : w 2 * a 2 = M.d * t * dist a 0) :
    2 * (dist a 0 / M.d) * t ≤ k + (dist a 0 / M.d) ^ 2 := by
  have ax := M.short_axis a ha.1 ha.2.2
  have eq : dist w a ^ 2 = dist w 0 ^ 2 + dist a 0 ^ 2 - 2 * (w 2 * a 2) := by
    rw [dist_sq_xyz,dist_sq_xyz,dist_sq_xyz,ax.1,ax.2]
    simp only [PiLp.zero_apply]
    ring
  rw [hw,he] at eq
  have hd' := M.positive
  field_simp
  linarith only [eq,pow_le_pow_left₀ M.positive.le hd 2]

theorem dimer_partner_projection (h : M.Dimer) {a z v : E} {s T U k : ℝ}
    (ha : M.Short a) (hz : z ∈ M.K) (hv : v ∈ M.K) (hd : M.d < dist z 0)
    (hw : dist v 0 = dist z 0) (hsign : s ^ 2 = 1)
    (hz' : z 2 = s * M.d * T) (hv' : v 2 = s * M.d * U)
    (hside : dist z 0 ^ 2 = M.d ^ 2 * (1+k)) :
    let g := dist a 0 / M.d
    2 * g * T ≤ k + g ^ 2 ∨ 2 * g * (-U) ≤ k + g ^ 2 := by
  have he : (s * a 2) ^ 2 = dist a 0 ^ 2 := by
    rw [mul_pow,hsign,one_mul,axial_norm (M.short_axis a ha.1 ha.2.2),sq_abs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hdir|hdir
  · left
    apply M.dimer_side_project ha (M.axial_partner_side h ha hz hd) hside
    rw [hz',← hdir]
    ring
  · right
    apply M.dimer_side_project ha (M.axial_partner_side h ha hv (by rwa [hw])) (by rwa [hw])
    rw [hv']
    linarith only [congrArg (fun t => M.d * U * t) hdir]

theorem dimer_transverse_projection {z : E} {s T k : ℝ}
    (hz : z ∈ M.K) (hn : ¬ Axial z) (hsign : s ^ 2 = 1)
    (hz' : z 2 = s * M.d * T) (hside : dist z 0 ^ 2 = M.d ^ 2 * (1+k)) :
    T ^ 2 ≤ 1 + k - (1 / ringChord) ^ 2 := by
  have hrad : M.d * (1 / ringChord) ≤ ringRadius z := by
    rw [← mul_div_assoc,mul_one]
    exact M.ring_radius_ge hz hn
  have hsq := pow_le_pow_left₀ (mul_nonneg M.positive.le
    (div_nonneg zero_le_one ringChord_pos.le)) hrad 2
  rw [mul_pow] at hsq
  have he := radial_pythagoras z
  rw [hside,hz',mul_pow,mul_pow,hsign,one_mul] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos M.positive)
  linarith only [hsq,he]

/-- G3 and G4, retaining an arbitrary sign for the local axis. -/
theorem dimer_projection_bounds (h : M.Dimer) {r p z v : E} (hr : M.UnitSite r)
    (ar : ¬ Axial r) (least : ∀ w, M.UnitSite w → ¬ Axial w → |r 2| ≤ |w 2|)
    (hp : M.UnitSite p) (ap : ¬ Axial p) (hz : z ∈ M.K) (hv : v ∈ M.K)
    (hs : dist z 0 = dist (turn r) r) (hd : M.d < dist z 0) (hu : dist z p = M.d)
    (hw : dist v 0 = dist z 0) (hc : dist v z ^ 2 = 2 * (1 + cos72) * dist z 0 ^ 2)
    {a : E} {s T U k : ℝ} (ha : M.Short a) (hsign : s ^ 2 = 1)
    (hz' : z 2 = s * M.d * T) (hv' : v 2 = s * M.d * U)
    (hside : dist z 0 ^ 2 = M.d ^ 2 * (1+k)) :
    let g := dist a 0 / M.d
    0 < g ∧ g < 1 ∧ 7236 / 10000 ≤ (1 / ringChord) ^ 2 ∧
      T ^ 2 ≤ 1 + k - (1 / ringChord) ^ 2 ∧
      (2 * g * T ≤ k + g ^ 2 ∨ 2 * g * (-U) ≤ k + g ^ 2) := by
  have hn := M.dimer_axial_exclusion h hr ar least hp ap hz hv hs hd hu hw hc
  exact ⟨div_pos (dist_pos.mpr ha.2.1) M.positive,(div_lt_one M.positive).mpr ha.2.2,
    min_transverse_square,M.dimer_transverse_projection hz hn hsign hz' hside,
    M.dimer_partner_projection h ha hz hv hd hw hsign hz' hv' hside⟩

end Fivefold.Model
