module

public import WeakFivefold.DimerEnd
public import WeakFivefold.HubExclusion
public import WeakFivefold.BothRays

@[expose] public section

/-! Exclude the entire dimer branch, then isolate the remaining case. -/
namespace Fivefold

theorem Model.no_dimer (M : Model) : ¬ M.Dimer := by
  intro h
  exact M.dimer_unit_sides_impossible (M.dimer_unit_sides h) h

theorem no_short_equivalence : WeakFivefold ↔ ∀ M : Model, ¬ M.NoShort := by
  rw [two_case_equivalence]
  exact ⟨And.left,fun h => ⟨h,Model.no_dimer⟩⟩

end Fivefold
