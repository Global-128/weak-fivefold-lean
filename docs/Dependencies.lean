module

import Lean
-- Import the implementation of every proof module so the traversal sees proof bodies.
import all Challenge
import all WeakFivefold.Active
import all WeakFivefold.Align
import all WeakFivefold.Azimuth
import all WeakFivefold.BothRays
import all WeakFivefold.Branches
import all WeakFivefold.ChartCycle
import all WeakFivefold.ChartLabels
import all WeakFivefold.ColumnCharts
import all WeakFivefold.ColumnHeight
import all WeakFivefold.ColumnMatch
import all WeakFivefold.ColumnPairs
import all WeakFivefold.ColumnRings
import all WeakFivefold.Columns
import all WeakFivefold.ColumnShell
import all WeakFivefold.Cone
import all WeakFivefold.Contact
import all WeakFivefold.Coordinates
import all WeakFivefold.Cover
import all WeakFivefold.Cycle
import all WeakFivefold.Delone
import all WeakFivefold.Dimer
import all WeakFivefold.DimerAxial
import all WeakFivefold.DimerChart
import all WeakFivefold.DimerEnd
import all WeakFivefold.DimerEquator
import all WeakFivefold.DimerProjection
import all WeakFivefold.DimerRings
import all WeakFivefold.EdgeBasis
import all WeakFivefold.Equator
import all WeakFivefold.External
import all WeakFivefold.ExternalBound
import all WeakFivefold.ExternalFive
import all WeakFivefold.ExternalOrbit
import all WeakFivefold.ExternalSide
import all WeakFivefold.FiniteStar
import all WeakFivefold.FlagFrame
import all WeakFivefold.Hub
import all WeakFivefold.HubExclusion
import all WeakFivefold.Icosa
import all WeakFivefold.IcoSupport
import all WeakFivefold.MaxRing
import all WeakFivefold.Model
import all WeakFivefold.NearestFace
import all WeakFivefold.NoDimer
import all WeakFivefold.NoShort
import all WeakFivefold.Packing
import all WeakFivefold.Pairs
import all WeakFivefold.Radial
import all WeakFivefold.Receive
import all WeakFivefold.ReciprocalOrbit
import all WeakFivefold.Reciprocity
import all WeakFivefold.Reduction
import all WeakFivefold.RingAxial
import all WeakFivefold.RingEnd
import all WeakFivefold.RingParameters
import all WeakFivefold.Rotation
import all WeakFivefold.SitePentagon
import all WeakFivefold.Star
import all WeakFivefold.StarExtension
import all WeakFivefold
import all Solution

/-! Read-only audit of the loaded declarations. This file is outside the proof imports. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut work := [``Fivefold.weak_fivefold]
  for _ in [:100000] do
    let n :: rest := work | break
    work := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "missing declaration {n}"
    for c in ci.getUsedConstantsAsSet do
      if (`Fivefold).isPrefixOf c || (`_private.WeakFivefold).isPrefixOf c ||
          (`_private.Solution).isPrefixOf c then
        if !seen.contains c then work := c :: work
  unless work.isEmpty do throwError "unfinished dependency traversal"
  for n in seen do
    if (`Fivefold).isPrefixOf n then IO.println s!"reachable {n}"
