import Challenge
import WeakFivefold.NoShort
import WeakFivefold.NoDimer
import WeakFivefold.BothRays

/-- Direct assembly from a hypothetical bad point and the three case exclusions. -/
theorem Fivefold.weak_fivefold : Fivefold.WeakFivefold := by
  intro X h hc x hx hb
  obtain ⟨M⟩ := Fivefold.model_of_bad_point h hc hx hb
  rcases M.trichotomy with hn | ht | hd
  · exact M.no_short hn
  · exact M.no_both_rays ht
  · exact M.no_dimer hd

#print axioms Fivefold.weak_fivefold
