module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Scalar and combinatorial lemmas from Chapters C and G.
* C4–C5: projection means and comparison of reflected azimuths.
* C6: the incompatible axial tilts in the equatorial case.
* C7–C8, G5: signed witnesses, indegree, and the direction of the pentagon.
* C9: the strict negative-root obstruction from cylindrical coordinates.
* C10, G3: the column and dimer projection estimates.
The site labels increase clockwise. The left neighbor of i is prev i,
and the right neighbor is next i. The two projections are measured at i.
-/

namespace Fivefold.Cycle

open Real

def next (i : Fin 5) : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
def prev (i : Fin 5) : Fin 5 := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by decide)⟩

/-- C8. Every vertex sends at least one arrow, and no vertex receives two.
The arrows form one directed five-cycle. -/
theorem directed_pentagon (cw ccw : Fin 5 → Prop)
    (outgoing : ∀ i, cw i ∨ ccw i)
    (incoming : ∀ i, ¬ (cw (prev i) ∧ ccw (next i))) :
    (∀ i, cw i ∧ ¬ ccw i) ∨ (∀ i, ccw i ∧ ¬ cw i) := by
  by_cases h0 : cw 0
  · have n2 : ¬ ccw 2 := fun h => incoming 1 ⟨h0, h⟩
    have h2 := (outgoing 2).resolve_right n2
    have n4 : ¬ ccw 4 := fun h => incoming 3 ⟨h2, h⟩
    have h4 := (outgoing 4).resolve_right n4
    have n1 : ¬ ccw 1 := fun h => incoming 0 ⟨h4, h⟩
    have h1 := (outgoing 1).resolve_right n1
    have n3 : ¬ ccw 3 := fun h => incoming 2 ⟨h1, h⟩
    have h3 := (outgoing 3).resolve_right n3
    have n0 : ¬ ccw 0 := fun h => incoming 4 ⟨h3, h⟩
    left
    intro i
    fin_cases i
    · exact ⟨h0, n0⟩
    · exact ⟨h1, n1⟩
    · exact ⟨h2, n2⟩
    · exact ⟨h3, n3⟩
    · exact ⟨h4, n4⟩
  · have r0 := (outgoing 0).resolve_left h0
    have n3 : ¬ cw 3 := fun h => incoming 4 ⟨h, r0⟩
    have r3 := (outgoing 3).resolve_left n3
    have n1 : ¬ cw 1 := fun h => incoming 2 ⟨h, r3⟩
    have r1 := (outgoing 1).resolve_left n1
    have n4 : ¬ cw 4 := fun h => incoming 0 ⟨h, r1⟩
    have r4 := (outgoing 4).resolve_left n4
    have n2 : ¬ cw 2 := fun h => incoming 3 ⟨h, r4⟩
    have r2 := (outgoing 2).resolve_left n2
    right
    intro i
    fin_cases i
    · exact ⟨r0, h0⟩
    · exact ⟨r1, n1⟩
    · exact ⟨r2, n2⟩
    · exact ⟨r3, n3⟩
    · exact ⟨r4, n4⟩

/-- C4. The mean uses both absolute heights, including the unequal-ring case. -/
theorem projection_mean_bounds {a b ra rb U q t₁ t₂ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hra : 0 < ra)
    (hrb : 0 ≤ rb) (hr : rb ≤ ra) (hu : U ≤ 1)
    (hq : -1 ≤ q ∧ q ≤ 1)
    (mean : (t₁ + t₂) / 2 = (1 - U) * (b + a * rb / ra * q)) :
    0 ≤ (t₁ + t₂) / 2 ∧ (t₁ + t₂) / 2 ≤ b * (1 + (1 - 2 * U)) := by
  have h0 : 0 ≤ a * rb / ra := div_nonneg (mul_nonneg ha hrb) hra.le
  have h1 : a * rb / ra ≤ b :=
    (div_le_iff₀ hra).2 (mul_le_mul hab hr hrb (ha.trans hab))
  have hlo : 0 ≤ b + a * rb / ra * q := by
    linarith [mul_le_mul_of_nonneg_left hq.1 h0]
  have hhi : b + a * rb / ra * q ≤ 2 * b := by
    linarith [mul_le_mul_of_nonneg_left hq.2 h0]
  rw [mean]
  exact ⟨mul_nonneg (sub_nonneg.mpr hu) hlo,
    (mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hu)).trans_eq (by ring)⟩

/-- C5. Squared cross-row distances for two reflected azimuths. -/
theorem azimuth_comparison {ψ φ m : ℝ}
    (hψ : 0 ≤ ψ ∧ ψ ≤ π) (hφ : 0 ≤ φ ∧ φ ≤ π) (hm : 0 ≤ m) (d : ℝ) :
    d - m * cos (ψ - φ) ≤ d - m * cos (ψ + φ) := by
  have h := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hψ.1 hψ.2)
    (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)
  rw [cos_sub, cos_add]
  linarith only [mul_nonneg hm h]

/-- C5. If one cross-row distance is short while its reflected counterpart is
not, the chosen side has strictly larger axial projection. -/
theorem strict_projection_of_asymmetric_hit {ψ φ θ m d radius base : ℝ}
    (hψ : 0 ≤ ψ ∧ ψ ≤ π) (hθ : 0 < θ ∧ θ < π) (hr : 0 < radius)
    (hit : d - m * cos (ψ - φ) < 1)
    (miss : 1 ≤ d - m * cos (ψ + φ)) :
    base + radius * cos (ψ + θ) < base + radius * cos (ψ - θ) := by
  have hsin : 0 < sin ψ := by
    have hne : sin ψ ≠ 0 := by
      intro hz
      rw [cos_sub, hz, zero_mul, add_zero] at hit
      rw [cos_add, hz, zero_mul, sub_zero] at miss
      exact (not_lt_of_ge miss) hit
    exact lt_of_le_of_ne (sin_nonneg_of_nonneg_of_le_pi hψ.1 hψ.2) (Ne.symm hne)
  have hpos := mul_pos hr (mul_pos hsin (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  rw [cos_add, cos_sub]
  linarith only [hpos]

/-- C7. The positive root forces the incoming projection above the mean.
The chord and projection equations are (C.6) with positive sign. -/
theorem positive_above_mean {ℓ c ka kb source other : ℝ}
    (hl : 0 < ℓ) (hl1 : ℓ < 1) (hc : c < 1 / 2)
    (ha : 0 < ka) (hb : 0 ≤ kb)
    (chord : ℓ ^ 2 - 2 * c * ℓ = kb)
    (projection : 2 * ℓ * source = ka + ℓ ^ 2)
    (mean : (source + other) / 2 ≤ c * (1 + ka)) :
    (source + other) / 2 < source := by
  have hs : 0 < 1 - 2 * ℓ * c := by
    linarith only [hl1, mul_lt_mul_of_pos_left hc hl]
  have hgt : c * (1 + ka) < source := by
    by_contra! hle
    linarith only [mul_le_mul_of_nonneg_left hle hl.le, chord, projection,
      mul_pos ha hs, hb]
  exact mean.trans_lt hgt

/-- C6. Orthogonality of the short witness to the radial vector forces a
large absolute cosine c between the two axes. Here S is sin²(72°). -/
theorem equatorial_tilt {u S c : ℝ}
    (hu : 309 / 1000 ≤ u) (hu' : u ≤ 31 / 100)
    (hs : S = 1 - u ^ 2) (dot : u * (1 - 2 * u) + S * (c - 1) = 0) :
    86 / 100 < c := by
  have hsq := mul_self_le_mul_self (show 0 ≤ u by linarith) hu'
  have hs' : 9 / 10 < S := by linarith only [hs, hsq]
  have hprod := mul_le_mul hu' (show 1 - 2 * u ≤ 382 / 1000 by linarith)
    (show 0 ≤ 1 - 2 * u by linarith) (by norm_num)
  by_contra! hn
  linarith only [dot, hs', hprod, mul_le_mul_of_nonneg_left hn
    (show 0 ≤ S by linarith only [hs'])]

/-- C6. At adjacent y and z the radial equations give the same lower
bound, but the vertical component of the first witness violates it at z. -/
theorem equatorial_impossible {u S cy cz : ℝ}
    (hu : 309 / 1000 ≤ u) (hu' : u ≤ 31 / 100)
    (hs : S = 1 - u ^ 2)
    (dotY : u * (1 - 2 * u) + S * (cy - 1) = 0)
    (dotZ : u * (1 - 2 * u) + S * (cz - 1) = 0)
    (vertical : (1 - 2 * u) * cz ^ 2 = S * (1 - cy ^ 2)) : False := by
  have hy := equatorial_tilt hu hu' hs dotY
  have hz := equatorial_tilt hu hu' hs dotZ
  have hy2 : (86 / 100 : ℝ) ^ 2 ≤ cy ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (by norm_num) hy.le
  have hz2 : (86 / 100 : ℝ) ^ 2 ≤ cz ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (by norm_num) hz.le
  have hs0 : 0 ≤ S := by
    linarith only [hs, mul_self_le_mul_self (show 0 ≤ u by linarith) hu']
  have hs1 : S ≤ 1 := by linarith only [hs, sq_nonneg u]
  have hv := mul_le_mul_of_nonneg_right (show 38 / 100 ≤ 1 - 2 * u by linarith)
    (sq_nonneg cz)
  linarith only [vertical, hv, hz2, hs1, mul_le_mul_of_nonneg_left hy2 hs0]

/-- The negative sign cannot occur between the two rings of Chapter G.
The same bounds also cover the larger minimum gap in Chapter C. -/
theorem double_ring_negative_impossible {ℓ c kb : ℝ}
    (hl : 58 / 100 < ℓ) (hc : 29 / 100 < c)
    (hk : kb ≤ 382 / 1000) (chord : ℓ ^ 2 + 2 * c * ℓ = kb) : False := by
  have hp : 0 < ℓ := by linarith
  nlinarith [mul_lt_mul_of_pos_left hc hp, sq_nonneg (ℓ - 58 / 100)]

/-- In the single-ring case an incoming projection has absolute value D.
This statement works for either sign of the witness direction. -/
theorem single_ring_projection {ℓ a k D T : ℝ}
    (hl : 0 < ℓ) (ha : 0 ≤ a) (hk : 0 < k) (hd : 0 ≤ D)
    (hd2 : D ^ 2 = k + a ^ 2)
    (edge : (ℓ ^ 2 - 2 * a * ℓ = k ∧ 2 * ℓ * T = k + ℓ ^ 2) ∨
            (ℓ ^ 2 + 2 * a * ℓ = k ∧ 2 * ℓ * T = -(k + ℓ ^ 2))) :
    T = D ∨ T = -D := by
  rcases edge with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hlt : 0 < ℓ - a := by
      by_contra! h
      nlinarith only [h₁, hk, mul_nonpos_of_nonneg_of_nonpos hl.le h, sq_nonneg ℓ]
    have heq : ℓ - a = D := by
      have hprod : (ℓ - a - D) * (ℓ - a + D) = 0 := by
        linarith only [h₁, hd2]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
        (ne_of_gt (add_pos_of_pos_of_nonneg hlt hd)))
    left
    apply mul_left_cancel₀ hl.ne'
    rw [← heq]
    linarith only [h₁, h₂]
  · have heq : ℓ + a = D := by
      have hprod : (ℓ + a - D) * (ℓ + a + D) = 0 := by
        linarith only [h₁, hd2]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
        (ne_of_gt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hl ha) hd)))
    right
    apply mul_left_cancel₀ hl.ne'
    rw [← heq]
    linarith only [h₁, h₂]

/-- C7. Eliminate all four possible pairs of signs at a single-ring vertex. -/
theorem single_ring_indegree {l r D : ℝ}
    (hd : 0 < D) (hmean : 0 ≤ (l + r) / 2)
    (hzero : (l + r) / 2 = 0 → l = r)
    (leftSign : l = D ∨ l = -D) (rightSign : r = D ∨ r = -D)
    (above : l = D → (l + r) / 2 < l) : False := by
  rcases leftSign with hl | hl <;> rcases rightSign with hr | hr
  · linarith [above hl]
  · linarith [hzero (by linarith)]
  · linarith [hzero (by linarith)]
  · linarith

/-- C7. In the single-ring case, zero mean gives cos ψ = -1.
The two azimuth projections then agree. -/
theorem zero_mean_equal {ψ θ A R l r : ℝ} (ha : 0 < A)
    (hl : l = A + R * cos (ψ - θ)) (hr : r = A + R * cos (ψ + θ))
    (mean : (l + r) / 2 = A * (1 + cos ψ))
    (zero : (l + r) / 2 = 0) : l = r := by
  have hcos : cos ψ = -1 := by
    have hp : A * (1 + cos ψ) = 0 := mean.symm.trans zero
    linarith only [(mul_eq_zero.mp hp).resolve_left ha.ne']
  have hs : sin ψ = 0 := by
    have h := sin_sq_add_cos_sq ψ
    rw [hcos] at h
    exact sq_eq_zero_iff.mp (by linarith only [h])
  rw [hl, hr, cos_sub, cos_add, hs, zero_mul, add_zero, sub_zero]

/-- C8. A single outgoing arrow chooses the larger projection. The incoming
neighbor, on the opposite side, consequently lies strictly below the mean. -/
theorem incoming_below_mean {cw ccw : Fin 5 → Prop} {l r : Fin 5 → ℝ}
    (outgoing : ∀ i, cw i ∨ ccw i)
    (incoming : ∀ i, ¬ (cw (prev i) ∧ ccw (next i)))
    (chooseRight : ∀ i, cw i → ¬ ccw i → l i < r i)
    (chooseLeft : ∀ i, ccw i → ¬ cw i → r i < l i) (i : Fin 5) :
    (cw (prev i) → l i < (l i + r i) / 2) ∧
    (ccw (next i) → r i < (l i + r i) / 2) := by
  rcases directed_pentagon cw ccw outgoing incoming with h | h
  · constructor
    · intro _
      linarith [chooseRight i (h i).1 (h i).2]
    · intro he
      exact ((h (next i)).2 he).elim
  · constructor
    · intro he
      exact ((h (prev i)).2 he).elim
    · intro _
      linarith [chooseLeft i (h i).1 (h i).2]

/-- C8 in the two-ring case. If every source lies above the mean at the
target, the indegree bound follows automatically and no orientation works. -/
theorem positive_cycle_impossible {cw ccw : Fin 5 → Prop} {l r : Fin 5 → ℝ}
    (outgoing : ∀ i, cw i ∨ ccw i)
    (chooseRight : ∀ i, cw i → ¬ ccw i → l i < r i)
    (chooseLeft : ∀ i, ccw i → ¬ cw i → r i < l i)
    (cwAbove : ∀ i, cw (prev i) → (l i + r i) / 2 < l i)
    (ccwAbove : ∀ i, ccw (next i) → (l i + r i) / 2 < r i) : False := by
  have unique : ∀ i, ¬ (cw (prev i) ∧ ccw (next i)) := by
    rintro i ⟨h₁, h₂⟩
    linarith only [cwAbove i h₁, ccwAbove i h₂]
  have below := incoming_below_mean outgoing unique chooseRight chooseLeft
  rcases outgoing 0 with h | h
  · exact (below 1).1 h |>.not_ge (cwAbove 1 h).le
  · exact (below 4).2 h |>.not_ge (ccwAbove 4 h).le

/-- C10. The lower bound from the azimuth gap contradicts the covering
bound along a column, even with two alternating gap lengths. -/
theorem column_projection_impossible {U P T g : ℝ}
    (hu : 309 / 1000 ≤ U) (hu' : U ≤ 1 / 2)
    (hp : 0 ≤ P) (hp2 : P ^ 2 = 1 - U ^ 2)
    (hg : 0 ≤ g) (hg' : g < 1)
    (lower : 849 / 1000 * P ≤ T)
    (upper : T ^ 2 ≤ 1 - 2 * U + g ^ 2 / 4) : False := by
  have hs := mul_self_le_mul_self (show 0 ≤ 849 / 1000 * P by positivity) lower
  have hg2 := mul_self_le_mul_self hg hg'.le
  have hsec := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')
  linarith only [hs, hg2, hsec, upper, hp2, hu]

/-- G3. Squaring the two bounds on T gives the small-height reduction
without differentiating a square-root expression. -/
theorem dimer_small_height {U P T b B : ℝ}
    (hu : 309 / 1000 ≤ U) (hu' : U ≤ 1 / 2)
    (hp : 0 ≤ P) (hp2 : P ^ 2 = 1 - U ^ 2)
    (hb : 7236 / 10000 ≤ B ^ 2)
    (lower : 849 / 1000 * P + 24 / 100 * b ≤ T)
    (upper : T ^ 2 ≤ 2 - 2 * U - B ^ 2) : b < 2 / 100 := by
  have hsec := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')
  have hp' : 85 / 100 ≤ P := by
    by_contra! hl
    have hs := mul_self_le_mul_self hp hl.le
    have hu2 := mul_self_le_mul_self (show 0 ≤ U by linarith) hu'
    linarith only [hp2, hs, hu2]
  by_contra! h
  have hlo : 849 / 1000 * P + 24 / 100 * (2 / 100) ≤ T := by
    linarith only [lower, h]
  have hs := mul_self_le_mul_self (by positivity) hlo
  linarith only [hs, hsec, hp2, hp', hu, hb, upper]

/-- G3. A large projection towards the partner forces a short dimer. -/
theorem dimer_small_gap {h k t : ℝ} (hh : 0 < h) (hh' : h < 1)
    (hk : k ≤ 382 / 1000) (ht : 74 / 100 < t)
    (apart : 2 * h * t ≤ k + h ^ 2) : h < 4 / 10 := by
  by_contra! hmin
  linarith only [apart, hk, hh, mul_lt_mul_of_pos_left ht hh,
    mul_nonneg (sub_nonneg.mpr hmin) (sub_nonneg.mpr hh'.le)]

/-- C9. The strict chord inequality, with q the transverse chord length.
Squaring the positive comparison quantity avoids introducing inverse functions. -/
theorem negative_chord_bound {η a r q : ℝ}
    (hη : 0 < η) (unit : a ^ 2 + r ^ 2 = 1)
    (hl : 0 < η * r - a) (hr : 0 < r - η * a)
    (chord : q ^ 2 = (η * r - a) ^ 2 - ((η * r) ^ 2 - a ^ 2) ^ 2) :
    (1 + η ^ 2) * a * r + q < η := by
  have identity :
      ((η * r - a) * (r - η * a)) ^ 2 - q ^ 2 = ((η * r - a) * η) ^ 2 := by
    rw [chord]
    calc
      _ = (η * r - a) ^ 2 * ((1 + η ^ 2) * (a ^ 2 + r ^ 2) - 1) := by ring
      _ = _ := by rw [unit]; ring
  have hq : q < (η * r - a) * (r - η * a) := by
    by_contra! h
    have hh := mul_pos hl hr
    have hsq := mul_self_le_mul_self hh.le h
    linarith only [identity, hsq, sq_pos_of_pos (mul_pos hl hη)]
  calc
    _ < (1 + η ^ 2) * a * r + (η * r - a) * (r - η * a) :=
      add_lt_add_right hq _
    _ = η * (a ^ 2 + r ^ 2) := by ring
    _ = η := by rw [unit, mul_one]

/-- C9. Bound the two possible phases by a single half-angle expression.
Here λ = π/2 - θ and γ is the smaller unsigned cross-row azimuth. -/
theorem negative_angle_bound {lam γ phase : ℝ}
    (hl : 0 ≤ lam) (hu : lam ≤ π / 8)
    (hg : 0 ≤ γ) (hg' : γ ≤ π)
    (phase_choice : phase = cos (3 * (π / 2 - lam) + γ) ∨
                    phase = cos (3 * (π / 2 - lam) - γ)) :
    -(2 * (sin lam + sin (γ / 2))) ≤ sin lam + phase := by
  have hs : 0 ≤ sin γ := sin_nonneg_of_nonneg_of_le_pi hg hg'
  have hc : 0 ≤ cos (3 * lam) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith [pi_pos])
  have hphase : -sin (3 * lam + γ) ≤ phase := by
    rcases phase_choice with h | h
    · rw [h, show 3 * (π / 2 - lam) + γ = (π / 2 - (3 * lam - γ)) + π by ring,
        cos_add_pi, cos_pi_div_two_sub, sin_sub, sin_add]
      linarith only [mul_nonneg hc hs]
    · rw [h, show 3 * (π / 2 - lam) - γ = (π / 2 - (3 * lam + γ)) + π by ring,
        cos_add_pi, cos_pi_div_two_sub]
  have hsin : 0 ≤ sin (lam + γ / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hsum := sin_add_le_sin_add_sin
    (sin_nonneg_of_nonneg_of_le_pi hl (by linarith [pi_pos]))
    (sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ γ / 2 by linarith) (by linarith [pi_pos]))
  have hdiff : sin (3 * lam + γ) - sin lam ≤ 2 * (sin lam + sin (γ / 2)) := by
    rw [sin_sub_sin, show (3 * lam + γ - lam) / 2 = lam + γ / 2 by ring]
    linarith only [hsum,
      mul_le_mul_of_nonneg_left (cos_le_one ((3 * lam + γ + lam) / 2)) hsin]
  linarith only [hdiff, hphase]

/-- C9, also used in G. Starting with the two lengths, the two azimuth
choices and the latitude relation, the incoming projection exceeds -D. -/
theorem negative_projection_strict {η a r P lam γ phase : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hp : 0 < P)
    (unit : a ^ 2 + r ^ 2 = 1)
    (hl : 0 < η * r - a) (hgap : 0 < r - η * a)
    (hlam : 0 ≤ lam) (hlam' : lam ≤ π / 8)
    (hg : 0 ≤ γ) (hg' : γ ≤ π)
    (phase_choice : phase = cos (3 * (π / 2 - lam) + γ) ∨
                    phase = cos (3 * (π / 2 - lam) - γ))
    (latitude : 2 * P * sin lam = (1 + η ^ 2) * a * r)
    (chord : (2 * P * sin (γ / 2)) ^ 2 =
      (η * r - a) ^ 2 - ((η * r) ^ 2 - a ^ 2) ^ 2) :
    -(η * r) < r * P * (sin lam + phase) := by
  have hsum := negative_chord_bound hη unit hl hgap chord
  rw [← latitude] at hsum
  have hang := negative_angle_bound hlam hlam' hg hg' phase_choice
  linarith only [mul_lt_mul_of_pos_left hsum hr,
    mul_le_mul_of_nonneg_left hang (mul_pos hr hp).le]

/-- C9 with raw coordinate equations. The unsigned angular gap, its range,
the half-chord identity and the sign of the incoming root are derived here. -/
theorem negative_cycle_impossible {η a r P U k θ ψ ℓ T : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (ha : 0 ≤ a) (har : a < r)
    (hp : 0 < P) (unit : a ^ 2 + r ^ 2 = 1)
    (longitudinal : 2 * (1 - U) = (1 + η ^ 2) * r ^ 2)
    (side : k = 1 - 2 * U)
    (ht : 3 * π / 8 ≤ θ ∧ θ ≤ π / 2)
    (hψ : 0 ≤ ψ ∧ ψ ≤ π)
    (azimuth : r * P * cos θ = a * (1 - U))
    (hl : 0 < ℓ)
    (separation : ℓ ^ 2 = k ^ 2 + 2 * P ^ 2 * (1 - cos (ψ - 2 * θ)))
    (source : T = a * (1 - U) + r * P * cos (ψ + θ))
    (witness : ℓ ^ 2 + 2 * a * ℓ = k)
    (incoming : 2 * ℓ * T = -(k + ℓ ^ 2)) : False := by
  have hr := lt_of_le_of_lt ha har
  have hgap : 0 < r - η * a := by
    linarith only [har, mul_le_mul_of_nonneg_right hη1 ha]
  have hk : k = (η * r) ^ 2 - a ^ 2 := by
    linarith only [unit, side, longitudinal]
  have hroot : ℓ + a = η * r := by
    have hprod : (ℓ + a - η * r) * (ℓ + a + η * r) = 0 := by
      linarith only [witness, hk]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
      (ne_of_gt (add_pos (add_pos_of_pos_of_nonneg hl ha) (mul_pos hη hr))))
  have he : ℓ = η * r - a := by linarith only [hroot]
  have hT : T = -(η * r) := by
    apply mul_left_cancel₀ hl.ne'
    rw [← hroot]
    linarith only [incoming, witness]
  let lam := π / 2 - θ
  let γ := |ψ - 2 * θ|
  have ht' : π / 2 - lam = θ := by unfold lam; ring
  have hlam : 0 ≤ lam := sub_nonneg.mpr ht.2
  have hlam' : lam ≤ π / 8 := by unfold lam; linarith [ht.1]
  have hg : 0 ≤ γ := abs_nonneg _
  have hg' : γ ≤ π := by
    apply abs_le.mpr
    constructor <;> linarith [ht.1, ht.2, hψ.1, hψ.2, pi_pos]
  have phase : cos (ψ + θ) = cos (3 * (π / 2 - lam) + γ) ∨
      cos (ψ + θ) = cos (3 * (π / 2 - lam) - γ) := by
    rw [ht']
    unfold γ
    rcases le_total 0 (ψ - 2 * θ) with h | h
    · left
      rw [abs_of_nonneg h]
      congr 1
      ring
    · right
      rw [abs_of_nonpos h]
      congr 1
      ring
  have hsin : sin lam = cos θ := sin_pi_div_two_sub θ
  have latitude : 2 * P * sin lam = (1 + η ^ 2) * a * r := by
    rw [hsin]
    apply mul_left_cancel₀ hr.ne'
    linarith only [azimuth, congrArg (fun t : ℝ => a * t) longitudinal]
  have hcos : cos (ψ - 2 * θ) = 1 - 2 * sin (γ / 2) ^ 2 := by
    have h : cos γ = cos (ψ - 2 * θ) := cos_abs _
    have hc := cos_two_mul' (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at hc
    linarith only [h, hc, sin_sq_add_cos_sq (γ / 2)]
  have chord : (2 * P * sin (γ / 2)) ^ 2 =
      (η * r - a) ^ 2 - ((η * r) ^ 2 - a ^ 2) ^ 2 := by
    rw [← he, ← hk, separation, hcos]
    ring
  have bound := negative_projection_strict hη hr hp unit (he ▸ hl) hgap hlam hlam'
    hg hg' phase latitude chord
  rw [hsin] at bound
  linarith only [bound, azimuth, source, hT]

/-- The cosine comparison for one unwrapped azimuth. -/
theorem azimuth_gap {x δ : ℝ} (hd : δ ≤ π) (hc : cos x ≤ cos δ) : δ ≤ |x| := by
  by_contra! hn
  have h := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) hd hn
  rw [cos_abs] at h
  exact (not_lt_of_ge hc) h

/-- C5. Only the two distances from the positive-azimuth vertex are needed.
The allowed angular ranges prevent escape through the opposite arc. -/
theorem arc_projection {θ β ψ δ : ℝ}
    (ht : 3 * π / 8 ≤ θ ∧ θ ≤ π / 2)
    (hb : 3 * π / 8 ≤ β ∧ β ≤ π / 2) (hp : 0 ≤ ψ ∧ ψ ≤ π)
    (hd : π / 4 < δ ∧ δ ≤ π / 2)
    (h₁ : cos (ψ - (θ - β)) ≤ cos δ)
    (h₂ : cos (ψ - (θ + β)) ≤ cos δ) :
    sin δ ≤ cos (ψ - θ) := by
  have hδ : δ ≤ π := by linarith [hd.2, pi_pos]
  have ha := azimuth_gap hδ h₁
  have hc := azimuth_gap hδ h₂
  have hlow : δ ≤ ψ - (θ - β) := by
    rcases le_abs.mp ha with h | h
    · exact h
    · linarith [hd.1, hp.1, ht.2, hb.1, pi_pos]
  have hhigh : δ ≤ -(ψ - (θ + β)) := by
    rcases le_abs.mp hc with h | h
    · linarith [hd.1, hp.2, ht.1, hb.1, pi_pos]
    · exact h
  have hgap : |ψ - θ| ≤ π / 2 - δ := by
    apply abs_le.mpr
    constructor <;> linarith only [hlow, hhigh, hb.2]
  have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show π / 2 - δ ≤ π by linarith [hd.1, pi_pos]) hgap
  rwa [cos_abs, cos_pi_div_two_sub] at h

/-! A scalar model of the four points in the table of Lemma C4. -/

noncomputable section

/-- Parameters of the base ring at x. The sign of its normal has been
chosen to make a positive. -/
structure Ring where
  a : ℝ
  r : ℝ
  U : ℝ
  P : ℝ
  θ : ℝ
  η : ℝ
  ha : 0 < a
  har : a < r
  hU : U < 1 / 2
  hP : 0 < P
  ht : 3 * π / 8 ≤ θ ∧ θ ≤ π / 2
  hη : 0 < η
  hη1 : η ≤ 1
  unit : a ^ 2 + r ^ 2 = 1
  longitudinal : 2 * (1 - U) = (1 + η ^ 2) * r ^ 2
  latitude : r * P * cos θ = a * (1 - U)

def Ring.k (R : Ring) : ℝ := 1 - 2 * R.U

theorem Ring.k_pos (R : Ring) : 0 < R.k := by
  unfold Ring.k
  linarith [R.hU]

/-- At vertex y, V, Q and β are the longitudinal parameter, transverse
radius and transverse angle of the ring at y through x. The Boolean records
which of the two azimuth labels agrees with the global clockwise order. -/
structure View (R : Ring) where
  b : ℝ
  rb : ℝ
  V : ℝ
  Q : ℝ
  β : ℝ
  ψ : ℝ
  forward : Bool
  hb : R.a ≤ b
  hr : 0 < rb
  hr' : rb ≤ R.r
  hv : V ≤ 1 / 2
  hq : 0 < Q
  hβ : 3 * π / 8 ≤ β ∧ β ≤ R.θ
  hψ : 0 ≤ ψ ∧ ψ ≤ π

namespace View

variable {R : Ring}

def k (v : View R) : ℝ := 1 - 2 * v.V
def sqDist (v : View R) (φ : ℝ) : ℝ :=
  (1 - R.U - v.V) ^ 2 + R.P ^ 2 + v.Q ^ 2 - 2 * R.P * v.Q * cos φ
def posSq (v : View R) : ℝ :=
  min (v.sqDist (v.ψ - (R.θ - v.β))) (v.sqDist (v.ψ - (R.θ + v.β)))
def negSq (v : View R) : ℝ :=
  min (v.sqDist (v.ψ + (R.θ - v.β))) (v.sqDist (v.ψ + (R.θ + v.β)))
def plus (v : View R) : ℝ :=
  v.b * (1 - R.U) + v.rb * R.P * cos (v.ψ - R.θ)
def minus (v : View R) : ℝ :=
  v.b * (1 - R.U) + v.rb * R.P * cos (v.ψ + R.θ)
def cwSq (v : View R) : ℝ := if v.forward then v.posSq else v.negSq
def ccwSq (v : View R) : ℝ := if v.forward then v.negSq else v.posSq
def right (v : View R) : ℝ := if v.forward then v.plus else v.minus
def left (v : View R) : ℝ := if v.forward then v.minus else v.plus

theorem mean (v : View R) :
    (v.left + v.right) / 2 =
      (1 - R.U) * (v.b + R.a * v.rb / R.r * cos v.ψ) := by
  have hr := R.ha.trans R.har
  have aux : R.P * cos R.θ = R.a * (1 - R.U) / R.r := by
    apply (eq_div_iff hr.ne').mpr
    linarith only [R.latitude]
  have hs : v.left + v.right = v.minus + v.plus := by
    unfold left right
    cases v.forward <;> simp [add_comm]
  rw [hs, minus, plus, cos_add, cos_sub]
  calc
    _ = v.b * (1 - R.U) + v.rb * cos v.ψ * (R.P * cos R.θ) := by ring
    _ = _ := by rw [aux]; ring

theorem mean_bounds (v : View R) :
    0 ≤ (v.left + v.right) / 2 ∧
    (v.left + v.right) / 2 ≤ v.b * (1 + R.k) :=
  projection_mean_bounds R.ha.le v.hb (R.ha.trans R.har) v.hr.le v.hr'
    (by linarith [R.hU]) ⟨neg_one_le_cos v.ψ, cos_le_one v.ψ⟩ v.mean

theorem pos_le_neg (v : View R) : v.posSq ≤ v.negSq := by
  have hm : 0 ≤ 2 * R.P * v.Q := mul_nonneg (mul_nonneg zero_le_two R.hP.le) v.hq.le
  apply min_le_min
  · exact azimuth_comparison v.hψ
      ⟨sub_nonneg.mpr v.hβ.2, by linarith [R.ht.2, v.hβ.1, pi_pos]⟩ hm _
  · exact azimuth_comparison v.hψ
      ⟨by linarith [R.ht.1, v.hβ.1, pi_pos], by linarith [v.hβ.2, R.ht.2]⟩ hm _

theorem strict (v : View R) (h : v.posSq < 1) (hn : ¬ v.negSq < 1) :
    v.minus < v.plus := by
  have ht : 0 < R.θ ∧ R.θ < π :=
    ⟨by linarith [R.ht.1, pi_pos], by linarith [R.ht.2, pi_pos]⟩
  have hmiss := le_min_iff.mp (le_of_not_gt hn)
  rcases min_lt_iff.mp h with h₁ | h₂
  · exact strict_projection_of_asymmetric_hit v.hψ ht (mul_pos v.hr R.hP) h₁ hmiss.1
  · exact strict_projection_of_asymmetric_hit v.hψ ht (mul_pos v.hr R.hP) h₂ hmiss.2

theorem right_strict (v : View R) (hc : v.cwSq < 1) (hn : ¬ v.ccwSq < 1) :
    v.left < v.right := by
  unfold cwSq ccwSq left right at *
  cases e : v.forward <;> simp only [e, Bool.false_eq_true, ↓reduceIte] at hc hn ⊢
  · exact (hn (v.pos_le_neg.trans_lt hc)).elim
  · exact v.strict hc hn

theorem left_strict (v : View R) (hc : v.ccwSq < 1) (hn : ¬ v.cwSq < 1) :
    v.right < v.left := by
  unfold cwSq ccwSq left right at *
  cases e : v.forward <;> simp only [e, Bool.false_eq_true, ↓reduceIte] at hc hn ⊢
  · exact v.strict hc hn
  · exact (hn (v.pos_le_neg.trans_lt hc)).elim

/-- Equality of the two ring latitudes gives equality of all the parameters
used in the coordinate table. -/
structure SameRing (v : View R) : Prop where
  height : v.b = R.a
  radius : v.rb = R.r
  longitudinal : v.V = R.U
  transverse : v.Q = R.P
  angle : v.β = R.θ

/-- Geometric separation in the two-ring branch (C3 or G2). -/
structure TwoRings (v : View R) : Prop where
  height : 29 / 100 < v.b
  side : v.k ≤ 382 / 1000
  cwGap : (58 / 100 : ℝ) ^ 2 < v.cwSq
  ccwGap : (58 / 100 : ℝ) ^ 2 < v.ccwSq

/-- The two signed versions of the distance equations at the target.
The witness length is tied to the actual minimum of the two cross distances. -/
def Witness (v w : View R) (sq T : ℝ) : Prop :=
  ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ^ 2 = sq ∧
    ((ℓ ^ 2 - 2 * w.b * ℓ = v.k ∧ 2 * ℓ * T = R.k + ℓ ^ 2) ∨
     (ℓ ^ 2 + 2 * w.b * ℓ = v.k ∧ 2 * ℓ * T = -(R.k + ℓ ^ 2)))

theorem positive (v w : View R) {ℓ T other : ℝ}
    (hl : 0 < ℓ) (hs : ℓ ^ 2 < 1)
    (hc : ℓ ^ 2 - 2 * w.b * ℓ = v.k) (ht : 2 * ℓ * T = R.k + ℓ ^ 2)
    (hm : (T + other) / 2 ≤ w.b * (1 + R.k)) :
    (T + other) / 2 < T := by
  have hl1 : ℓ < 1 := by nlinarith [sq_nonneg (ℓ - 1)]
  have hk : 0 ≤ v.k := by unfold k; linarith [v.hv]
  have hb : w.b < 1 / 2 := by
    by_contra! hn
    linarith only [hc, hk, mul_le_mul_of_nonneg_right hn hl.le,
      mul_lt_mul_of_pos_left hl1 hl]
  exact positive_above_mean hl hl1 hb R.k_pos hk hc ht hm

theorem two_above (v w : View R) {sq T other : ℝ}
    (hs : (58 / 100 : ℝ) ^ 2 < sq) (h : sq < 1)
    (hv : v.TwoRings) (hw : w.TwoRings) (wit : v.Witness w sq T)
    (hm : (T + other) / 2 ≤ w.b * (1 + R.k)) : (T + other) / 2 < T := by
  obtain ⟨ℓ, hl, he, hsign⟩ := wit
  rcases hsign with hc | hc
  · exact v.positive w hl (he.trans_lt h) hc.1 hc.2 hm
  · have hgap : 58 / 100 < ℓ := by
      by_contra! hle
      linarith only [hs, he, mul_self_le_mul_self hl.le hle]
    exact (double_ring_negative_impossible hgap hw.height hv.side hc.1).elim

theorem same_zero_equal (v : View R) (hv : v.SameRing)
    (hz : (v.left + v.right) / 2 = 0) : v.left = v.right := by
  have hr := R.ha.trans R.har
  have hmean := v.mean
  rw [hz, hv.height, hv.radius, mul_div_cancel_right₀ _ hr.ne'] at hmean
  have hu : 0 < 1 - R.U := by linarith [R.hU]
  have hsum := (mul_eq_zero.mp hmean.symm).resolve_left hu.ne'
  have hcos : cos v.ψ = -1 := by
    apply mul_left_cancel₀ R.ha.ne'
    linarith only [hsum]
  have hs : sin v.ψ = 0 := by
    have h := sin_sq_add_cos_sq v.ψ
    rw [hcos] at h
    exact sq_eq_zero_iff.mp (by linarith only [h])
  have heq : v.plus = v.minus := by
    rw [plus, minus, cos_sub, cos_add, hs, zero_mul, add_zero, sub_zero]
  unfold left right
  rw [heq]

/-- For a single ring the witness determines both its length and the
incoming projection. -/
theorem same_witness (v w : View R) {sq T other : ℝ}
    (hv : v.SameRing) (hw : w.SameRing)
    (h : sq < 1) (wit : v.Witness w sq T)
    (hm : (T + other) / 2 ≤ w.b * (1 + R.k)) :
    (T = R.η * R.r ∧ (T + other) / 2 < T) ∨
    (T = -(R.η * R.r) ∧ sq = (R.η * R.r - R.a) ^ 2) := by
  obtain ⟨ℓ, hl, he, hsign⟩ := wit
  have hk : v.k = R.k := by rw [k, hv.longitudinal, Ring.k]
  have hd : R.k = (R.η * R.r) ^ 2 - R.a ^ 2 := by
    unfold Ring.k
    linarith only [R.longitudinal, R.unit]
  have hp := mul_pos R.hη (R.ha.trans R.har)
  rcases hsign with ⟨hc, ht⟩ | ⟨hc, ht⟩
  · have hgt := v.positive w hl (he.trans_lt h) hc ht hm
    rw [hk, hw.height] at hc
    have hla : 0 < ℓ - R.a := by
      by_contra! hn
      linarith only [hc, R.k_pos, mul_nonpos_of_nonneg_of_nonpos hl.le hn, sq_nonneg ℓ]
    have hprod : (ℓ - R.a - R.η * R.r) * (ℓ - R.a + R.η * R.r) = 0 := by
      linarith only [hc, hd]
    have hu := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (add_pos hla hp).ne')
    left
    refine ⟨?_, hgt⟩
    apply mul_left_cancel₀ hl.ne'
    rw [← hu]
    linarith only [hc, ht]
  · rw [hk, hw.height] at hc
    have hprod : (ℓ + R.a - R.η * R.r) * (ℓ + R.a + R.η * R.r) = 0 := by
      linarith only [hc, hd]
    have hu := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
      (add_pos (add_pos hl R.ha) hp).ne')
    right
    constructor
    · apply mul_left_cancel₀ hl.ne'
      rw [← hu]
      linarith only [hc, ht]
    · rw [← he, ← hu]
      ring

theorem same_forbidden (v : View R) (hv : v.SameRing)
    (short : v.posSq < 1) (far : 1 ≤ v.negSq)
    (hlen : v.posSq = (R.η * R.r - R.a) ^ 2) (hproj : v.minus = -(R.η * R.r)) :
    False := by
  have he : v.sqDist (v.ψ - (R.θ - v.β)) = v.sqDist (v.ψ + (R.θ - v.β)) := by
    rw [hv.angle, sub_self, sub_zero, add_zero]
  have hsame := le_min_iff.mp far
  have hnear : v.sqDist (v.ψ - (R.θ + v.β)) < 1 :=
    (min_lt_iff.mp short).resolve_left (not_lt_of_ge (hsame.1.trans_eq he.symm))
  have hcross : v.posSq = v.sqDist (v.ψ - (R.θ + v.β)) :=
    min_eq_right (hnear.le.trans (hsame.1.trans_eq he.symm))
  have hk : R.k = (R.η * R.r) ^ 2 - R.a ^ 2 := by
    unfold Ring.k
    linarith only [R.longitudinal, R.unit]
  have hl : 0 < R.η * R.r - R.a := by
    have hp := mul_pos R.hη (R.ha.trans R.har)
    by_contra! hn
    linarith only [hk, R.k_pos, mul_nonpos_of_nonpos_of_nonneg hn (add_pos hp R.ha).le]
  have sep : (R.η * R.r - R.a) ^ 2 =
      R.k ^ 2 + 2 * R.P ^ 2 * (1 - cos (v.ψ - 2 * R.θ)) := by
    rw [← hlen, hcross, sqDist, hv.angle, hv.longitudinal, hv.transverse, Ring.k, two_mul R.θ]
    ring
  have hsrc : v.minus = R.a * (1 - R.U) + R.r * R.P * cos (v.ψ + R.θ) := by
    rw [minus, hv.height, hv.radius]
  apply negative_cycle_impossible (k := R.k) R.hη R.hη1 R.ha.le R.har R.hP R.unit
    R.longitudinal rfl R.ht v.hψ R.latitude hl sep hsrc
  · rw [hk]
    ring
  · rw [hproj, hk]
    ring

/-- The angle at which the two rows of C4 are exactly one unit apart. -/
structure Cutoff (v : View R) where
  δ : ℝ
  range : π / 4 < δ ∧ δ ≤ π / 2
  sine : 849 / 1000 ≤ sin δ
  unit : v.sqDist δ = 1

theorem miss_cos (v : View R) (cut : v.Cutoff) {φ : ℝ} (hm : 1 ≤ v.sqDist φ) :
    cos φ ≤ cos cut.δ := by
  have hc := cut.unit
  unfold sqDist at hm hc
  by_contra! hn
  linarith only [hm, hc, mul_lt_mul_of_pos_left hn (mul_pos R.hP v.hq)]

theorem lower_of_no_hit (v : View R) (cut : v.Cutoff)
    (miss : 1 ≤ v.posSq)
    (hp : R.P ≤ 1) (loss : 1 - v.rb ≤ 285 / 1000 * v.b) :
    849 / 1000 * R.P + 24 / 100 * v.b ≤ v.plus := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp miss
  have hproj := arc_projection R.ht ⟨v.hβ.1, v.hβ.2.trans R.ht.2⟩ v.hψ
    cut.range (v.miss_cos cut h₁) (v.miss_cos cut h₂)
  have hcos := cut.sine.trans hproj
  have hb := R.ha.trans_le v.hb
  have hPr : R.P * (1 - v.rb) ≤ 285 / 1000 * v.b := by
    have hn := mul_le_mul_of_nonneg_left loss R.hP.le
    linarith only [hn, mul_le_mul_of_nonneg_right hp hb.le]
  unfold plus
  linarith only [hPr, mul_le_mul_of_nonneg_left hcos (mul_pos v.hr R.hP).le,
    mul_lt_mul_of_pos_left R.hU hb, hb]

/-- The two alternatives are a column with gaps at most one, or a dimer.
For dimers the final inequality is the separation of the two endpoint rings
(F3), weakened using the nearest azimuth and the absolute height. -/
def Separation (v : View R) : Prop :=
  v.plus ^ 2 ≤ R.k + 1 / 4 ∨
  ∃ h B : ℝ, 0 < h ∧ h < 1 ∧ 7236 / 10000 ≤ B ^ 2 ∧
    v.plus ^ 2 ≤ 2 - 2 * R.U - B ^ 2 ∧
    (2 * h * v.plus ≤ R.k + h ^ 2 ∨ 2 * h * (-v.minus) ≤ R.k + h ^ 2) ∧
    1 ≤ (h + 2 * v.b) ^ 2 + 382 / 1000

theorem local_hit (v : View R) (cut : v.Cutoff)
    (hu : 309 / 1000 ≤ R.U) (hp : R.P ^ 2 = 1 - R.U ^ 2)
    (loss : 1 - v.rb ≤ 285 / 1000 * v.b)
    (sep : v.Separation) : v.posSq < 1 := by
  by_contra! hn
  have hp1 : R.P ≤ 1 := by nlinarith [sq_nonneg (R.P - 1), sq_nonneg R.U]
  have hl := v.lower_of_no_hit cut hn hp1 loss
  have hb := R.ha.trans_le v.hb
  rcases sep with col | ⟨h, B, hh, hh1, hb2, cap, partner, distinct⟩
  · have hs := mul_self_le_mul_self (show 0 ≤ 849 / 1000 * R.P by
        exact mul_nonneg (by norm_num) R.hP.le)
        (show 849 / 1000 * R.P ≤ v.plus by linarith only [hl, hb])
    have hsec := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr R.hU.le)
    unfold Ring.k at col
    linarith only [hs, hsec, col, hp, hu]
  · have hsmall := dimer_small_height hu R.hU.le R.hP.le hp hb2 hl cap
    have hbase : R.k ≤ 382 / 1000 := by unfold Ring.k; linarith only [hu]
    have hPlo : 945 / 1000 < R.P := by
      have hu' : R.U < 32 / 100 := by
        have hbound := mul_self_le_mul_self
          (show 0 ≤ 849 / 1000 * R.P by exact mul_nonneg (by norm_num) R.hP.le)
          (show 849 / 1000 * R.P ≤ v.plus by linarith only [hl, hb])
        have hsec := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr R.hU.le)
        linarith only [hbound, hsec, cap, hp, hb2]
      by_contra! hP
      linarith only [hp, mul_self_le_mul_self R.hP.le hP,
        mul_self_le_mul_self (show 0 ≤ R.U by linarith) hu'.le]
    have hplus : 80 / 100 < v.plus := by linarith only [hl, hb, hPlo]
    have hminus : 74 / 100 < -v.minus := by
      have hsum : (v.minus + v.plus) / 2 ≤ v.b * (1 + R.k) := by
        have hm := v.mean_bounds.2
        unfold left right at hm
        cases e : v.forward <;> simp only [e, Bool.false_eq_true, ↓reduceIte] at hm <;>
          linarith only [hm]
      linarith only [hsum, hplus, hsmall, mul_le_mul_of_nonneg_left hbase hb.le]
    have hlt : h < 4 / 10 := by
      rcases partner with h₁ | h₂
      · exact dimer_small_gap hh hh1 hbase (by linarith only [hplus]) h₁
      · exact dimer_small_gap hh hh1 hbase hminus h₂
    have hle : h + 2 * v.b ≤ 44 / 100 := by linarith only [hsmall, hlt]
    linarith only [distinct, mul_self_le_mul_self (by linarith only [hh, hb]) hle]

end View

/-- C4–C10 and G3–G5, combined for positive least absolute height.
The inputs are the five local coordinate tables, the unit distance cutoff,
the column or isolated-pair separation constraints, and the two distance
equations for any short cross-row segment. No arrows, sign restrictions,
indegree bounds or azimuth order for the outgoing side are postulated. -/
theorem scalar_cycle_impossible {R : Ring} (v : Fin 5 → View R)
    (cut : ∀ i, (v i).Cutoff)
    (hu : 309 / 1000 ≤ R.U) (hp : R.P ^ 2 = 1 - R.U ^ 2)
    (loss : ∀ i, 1 - (v i).rb ≤ 285 / 1000 * (v i).b)
    (sep : ∀ i, (v i).Separation)
    (rings : (∀ i, (v i).SameRing) ∨ (∀ i, (v i).TwoRings))
    (toRight : ∀ i, (v (prev i)).cwSq < 1 →
      (v (prev i)).Witness (v i) (v (prev i)).cwSq (v i).left)
    (toLeft : ∀ i, (v (next i)).ccwSq < 1 →
      (v (next i)).Witness (v i) (v (next i)).ccwSq (v i).right) : False := by
  let cw := fun i => (v i).cwSq < 1
  let ccw := fun i => (v i).ccwSq < 1
  let l := fun i => (v i).left
  let r := fun i => (v i).right
  have hpos (i : Fin 5) : (v i).posSq < 1 :=
    (v i).local_hit (cut i) hu hp (loss i) (sep i)
  have hout : ∀ i, cw i ∨ ccw i := by
    intro i
    cases he : (v i).forward
    · right
      simpa [ccw, View.ccwSq, he] using hpos i
    · left
      simpa [cw, View.cwSq, he] using hpos i
  have hr : ∀ i, cw i → ¬ ccw i → l i < r i := fun i => (v i).right_strict
  have hl : ∀ i, ccw i → ¬ cw i → r i < l i := fun i => (v i).left_strict
  have mrev (i : Fin 5) : (r i + l i) / 2 ≤ (v i).b * (1 + R.k) := by
    rw [add_comm]
    exact (v i).mean_bounds.2
  rcases rings with same | double
  · let D := R.η * R.r
    have hd : 0 < D := mul_pos R.hη (R.ha.trans R.har)
    have fromLeft (i : Fin 5) (h : cw (prev i)) :
        (l i = D ∧ (l i + r i) / 2 < l i) ∨
        (l i = -D ∧ (v (prev i)).cwSq = (D - R.a) ^ 2) :=
      (v (prev i)).same_witness (v i) (same _) (same i) h
        (toRight i h) (v i).mean_bounds.2
    have fromRight (i : Fin 5) (h : ccw (next i)) :
        (r i = D ∧ (r i + l i) / 2 < r i) ∨
        (r i = -D ∧ (v (next i)).ccwSq = (D - R.a) ^ 2) :=
      (v (next i)).same_witness (v i) (same _) (same i) h
        (toLeft i h) (mrev i)
    have unique : ∀ i, ¬ (cw (prev i) ∧ ccw (next i)) := by
      rintro i ⟨h₁,h₂⟩
      have e₁ := fromLeft i h₁
      have e₂ := fromRight i h₂
      apply single_ring_indegree (l := l i) (r := r i) hd (v i).mean_bounds.1
        ((v i).same_zero_equal (same i))
      · exact e₁.imp And.left And.left
      · exact e₂.imp And.left And.left
      · intro he
        rcases e₁ with h | h
        · exact h.2
        · linarith only [he, h.1, hd]
    have below := incoming_below_mean hout unique hr hl
    have leftNeg (i : Fin 5) (h : cw (prev i)) :
        l i = -D ∧ (v (prev i)).cwSq = (D - R.a) ^ 2 := by
      exact (fromLeft i h).resolve_left fun he => (below i).1 h |>.not_ge he.2.le
    have rightNeg (i : Fin 5) (h : ccw (next i)) :
        r i = -D ∧ (v (next i)).ccwSq = (D - R.a) ^ 2 := by
      apply (fromRight i h).resolve_left
      intro he
      linarith only [he.2, (below i).2 h]
    rcases directed_pentagon cw ccw hout unique with h | h
    · have hf : (v 0).forward = true := by
        by_contra hn
        have hh := (h 0).2
        exact hh (by simpa [ccw, View.ccwSq, hn] using hpos 0)
      have hfar : 1 ≤ (v 0).negSq := by
        simpa [ccw, View.ccwSq, hf] using (h 0).2
      have hlen : (v 0).posSq = (D - R.a) ^ 2 := by
        have he : (v 0).cwSq = (D - R.a) ^ 2 := (leftNeg 1 (h 0).1).2
        simpa [View.cwSq, hf] using he
      have hproj : (v 0).minus = -D := by
        simpa [l, View.left, hf] using (leftNeg 0 (h 4).1).1
      exact (v 0).same_forbidden (same 0) (hpos 0) hfar hlen hproj
    · have hf : (v 0).forward = false := by
        cases he : (v 0).forward
        · rfl
        · exact ((h 0).2 (by simpa [cw, View.cwSq, he] using hpos 0)).elim
      have hfar : 1 ≤ (v 0).negSq := by
        simpa [cw, View.cwSq, hf] using (h 0).2
      have hlen : (v 0).posSq = (D - R.a) ^ 2 := by
        have he : (v 0).ccwSq = (D - R.a) ^ 2 := (rightNeg 4 (h 0).1).2
        simpa [View.ccwSq, hf] using he
      have hproj : (v 0).minus = -D := by
        simpa [r, View.right, hf] using (rightNeg 0 (h 1).1).1
      exact (v 0).same_forbidden (same 0) (hpos 0) hfar hlen hproj
  · apply positive_cycle_impossible hout hr hl
    · intro i h
      exact (v (prev i)).two_above (v i) (double _).cwGap h (double _) (double i)
        (toRight i h) (v i).mean_bounds.2
    · intro i h
      have hn := (v (next i)).two_above (v i) (double _).ccwGap h (double _) (double i)
        (toLeft i h) (mrev i)
      rwa [add_comm] at hn

end

end Fivefold.Cycle
