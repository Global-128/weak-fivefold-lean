module

public import WeakFivefold

@[expose] public section

/-- Dolbilin's weak fivefold conjecture for closed clusters at twice the covering radius. -/
theorem Fivefold.weak_fivefold : Fivefold.WeakFivefold :=
  Fivefold.no_short_equivalence.mpr Fivefold.Model.no_short
