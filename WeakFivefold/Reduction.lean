module

public import WeakFivefold.Branches

@[expose] public section

namespace Fivefold

/-- Precisely the three remaining exclusions. This is a reduction, not a proof
of the unconditioned conjecture. -/
theorem branch_equivalence : WeakFivefold ↔
    (∀ M : Model, ¬ M.NoShort) ∧ (∀ M : Model, ¬ M.BothRays) ∧ (∀ M : Model, ¬ M.Dimer) := by
  rw [weakFivefold_iff_no_model]
  constructor
  · exact fun h => ⟨fun M => (h.false M).elim, fun M => (h.false M).elim,
      fun M => (h.false M).elim⟩
  · rintro ⟨a,b,c⟩
    exact ⟨fun M => M.trichotomy.elim (a M) (fun h => h.elim (b M) (c M))⟩

end Fivefold
