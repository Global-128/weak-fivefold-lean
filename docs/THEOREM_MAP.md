# Manuscript and Lean declarations

The revised [English manuscript](../paper/weak-fivefold.pdf) follows the proof exported by [Solution.lean](../Solution.lean). Names are relative to `Fivefold`. Each row lists declarations in the transitive project dependencies of the main theorem. Several paragraphs can develop a single Lean lemma, and a single paragraph may combine several declarations. The third column explains the correspondence.

For example, A4 isolates the inequalities inside `Model.maximal_low_corner`. That declaration also uses the existence argument in A5. The proof does not assume the finished theorem to discharge any of its cases.

## Statement and assembly

| Manuscript | Lean declarations | Role in the proof |
|---|---|---|
| [SETUP](../paper/Front.md) · Frozen geometric statement | `E`, `Separated`, `RelativelyDense`, `Delone`, `nearestDistance`, `coveringRadius`, `cluster`, `PointedCongruent`, `turn`, `HasFivefold`, `WeakFivefold` | The radius is the supremal distance to X. All clusters are closed and marked. The frame is freely chosen. |
| [SPLIT](../paper/Front.md) · Short-edge trichotomy | `Model.trichotomy`, `branch_equivalence` | The common model has no short edges, short steps on both rays, or a unique short partner. |
| [RESULT](../paper/End.md) · Weak fivefold theorem | `weakFivefold_iff_no_model`, `branch_equivalence`, `Model.no_short`, `Model.no_both_rays`, `Model.no_dimer`, `two_case_equivalence`, `no_short_equivalence`, `weak_fivefold` | The three case exclusions discharge every hypothesis of the reduction. Solution exports the exact frozen type. |

## A. The shortest off-axis distance and its pentagonal rings

| Manuscript | Lean declarations | Role in the proof |
|---|---|---|
| [A1](../paper/A.md) · Normalization and elementary ring bounds | `off_axis_minimum`, `model_of_bad_point`, `turn_isometry`, `turn_iterate_five`, `turn_orbit_injective`, `Model.iterate_turn_mem`, `Model.ring_side_ge`, `Model.ring_radius_ge`, `Model.maxUnit_exists` | A nearest off-axis point is attained within the closed cluster. The scale d stays explicit in Lean. |
| [A2](../paper/A.md) · Visibility of the sides of unit rings | `Delone.four_nearest`, `Model.noShort_cover`, `ringChord_lt_sqrt_three_halves`, `Model.noShort_chord_visible`, `Model.noShort_ring_visible`, `exists_turn_horizontal_dot_ge` | A compact-cell perturbation and four-point centroid estimate make every unit-ring side visible. |
| [A3](../paper/A.md) · Reverse unit contacts are off-axis for sides greater than one | `Model.axial_image_orbit`, `Model.five_force_pole`, `Model.five_force_two_rings`, `Model.noShort_reverse_off_axis` | Five equal distances force a pole and two heights. A side greater than one then excludes an axial return. |
| [A4](../paper/A.md) · The sum of the incident directions selects a low ring | `Model.maximal_low_corner` | The corner estimate inside maximal_low_corner selects a neighbor in the required hemisphere and bounds the new radii. The existence of this corner comes from A5. |
| [A5](../paper/A.md) · A vertex with two off-axis neighbors | `Model.side_axis_reverse`, `Model.no_axial_corner`, `Model.maximal_corner` | Mutual axial incidence would pair an odd number of vertices. A maximizing pentagon therefore supplies a corner for A4. |
| [A6](../paper/A.md) · Every unit ring has side one in the absence of short edges | `Model.maximal_low_corner`, `Model.low_shell_orbit`, `Model.pentagon_chords`, `Model.small_ring_impossible`, `Model.noShort_unit_side` | The low shell has a single relevant orbit. The two possible chord types exclude a larger side. |

## B. Unit-sided rings and icosahedral centers

| Manuscript | Lean declarations | Role in the proof |
|---|---|---|
| [B1](../paper/B.md) · Unit contacts and pentagon continuation | `Model.contact_height_sq`, `Model.contact_iff`, `Model.pentNext`, `Model.pentNext_turn`, `Model.map_pentNext`, `Model.contact_extension` | Two shell points at unit distance are consecutive on one pentagon. Three consecutive points determine the next. |
| [B2](../paper/B.md) · Twelve sites and an intrinsic incident center | `Model.icoVertices_mem`, `Model.icoVertices_card`, `Model.icoVertices_radius`, `Model.icosahedron_at`, `Model.hub_frame`, `Model.hub_all`, `Model.hub_exists`, `Model.hub_double_distance` | Transport the affine continuation twice. The constructed sites share a center determined by an incident triple. |
| [B3](../paper/B.md) · Directional support and center separation | `Model.ico_vertex_bound`, `Model.ico_separation_general`, `Model.hub_separation`, `Icosa.centerSeparation_gt`, `Model.ico_support` | A directional support bound for the twelve vertices gives two successive applications of the distance bound. |
| [B4](../paper/B.md) · Reciprocal radial steps force two close centers | `Model.RadialSteps`, `Model.radial_near`, `Model.reciprocal_radial_distance` | Two reciprocal steps generate distinct centers at separation below 0.57 times the step length. |
| [B5](../paper/B.md) · Uniqueness, radial exclusion and the short-pair contradiction | `Model.noShort_hub_unique`, `Model.radial_exclusion`, `Model.dimer_hub_unique`, `Model.dimer_unit_sides_impossible` | Separate consequences exclude double incidence, reciprocal outward contacts and the unit-sided dimer case. |
| [B6](../paper/B.md) · Nearest exterior contacts | `Model.exterior_exists`, `Model.Exterior.separated`, `Model.Exterior.strict`, `Model.Exterior.shared_nearest_bound`, `Model.Exterior.shared_nearest`, `Model.Exterior.ext_side`, `Model.Exterior.ext_far`, `Model.Exterior.side_projection`, `Model.Exterior.side_upper`, `Model.cover_direction`, `Model.Exterior.offaxis` | A covering direction gives an exterior site. Midpoint bounds for shared centers force the exterior side bound. |
| [B7](../paper/B.md) · Selection of five exterior centers | `Model.sites_growth_step`, `Model.sparse_preimage`, `Model.Exterior.sparse_axis`, `Model.Exterior.five_choice`, `Model.Exterior.five_centers`, `Model.external_five` | Bounded displacement gives a site receiving at most one axial arrow. Five contacts retain the correct reverse orientation. |
| [B8](../paper/B.md) · The five exterior centers violate the separation bound | `Model.five_azimuth_angles`, `Model.five_azimuth`, `Model.external_slice_impossible`, `Model.external_five_impossible`, `Model.no_short` | Two of the five directions have azimuthal separation at most 72 degrees. The one-third projection bound contradicts center separation. |

## C. Short edges in both axial directions

| Manuscript | Lean declarations | Role in the proof |
|---|---|---|
| [C1](../paper/C.md) · Exclusion of two-sided short edges | `Model.column_min_height`, `Coordinates.selected_ring`, `Coordinates.pentagon_sites`, `Coordinates.column_vertex_chart`, `Coordinates.column_chart_obstruction`, `Model.no_both_rays`, `two_case_equivalence` | Select the least positive height and realize the five linked coordinate tables. The cycle argument excludes both short rays. |
| [C2](../paper/C.md) · Covering by sites on a supporting line | `Model.both_rays_at_all_centers`, `Model.column_cover`, `Model.column_complete`, `Model.columns_intersect`, `Model.column_separation`, `Model.column_reciprocal`, `Model.column_height`, `Model.column_near` | Steps toward a target prove the strict half-unit covering bound. This gives reciprocity and the required height estimate. |
| [C3](../paper/C.md) · The number and separation of unit rings | `Model.column_two_orbits`, `Model.column_unpaired`, `Model.column_distinct_rings`, `Model.shell_link_unique`, `Model.shell_half_link`, `Model.shell_matched_height`, `Model.vertical_pair_impossible` | Classify the possible shell links and exclude the horizontal and vertical matches. |
| [C4](../paper/C.md) · Coordinates at a unit edge | `Coordinates.axis_to_edge`, `Coordinates.oriented_axis`, `Coordinates.aligned_edge`, `Coordinates.label_base`, `Coordinates.label_other`, `Coordinates.realize_chart`, `Coordinates.EdgeFrame.row_projection`, `Coordinates.EdgeFrame.cross_distance` | The two orientations give compatible coordinates for actual sites. Reflections can interchange the cyclic labels. |
| [C5](../paper/C.md) · Projection and direction of an outgoing edge | `Coordinates.Chart.cutoff_exists`, `Coordinates.Chart.radius_loss`, `Cycle.arc_projection`, `Cycle.View.lower_of_no_hit`, `Cycle.View.strict`, `Cycle.View.left_strict`, `Cycle.View.right_strict` | The angular cutoff bounds the projection when the positive arrow is absent. A unique outgoing arrow selects the larger projection. |
| [C6](../paper/C.md) · The equatorial case on two-sided lines | `Model.equator_all`, `Model.column_radius_floor`, `Model.equator_step`, `Model.equator_impossible` | Two applications of the equatorial step force an incompatible orthogonal projection. |
| [C7](../paper/C.md) · Projections of incoming edges | `Coordinates.AxisFrame.witness`, `Coordinates.Chart.witness_left`, `Coordinates.Chart.witness_right`, `Cycle.single_ring_indegree`, `Cycle.View.two_above`, `Cycle.View.same_witness` | A short witness determines the two possible signs and the incoming projection. The equal-height case bounds the indegree. |
| [C8](../paper/C.md) · The directed pentagon | `Cycle.directed_pentagon`, `Cycle.incoming_below_mean`, `Cycle.scalar_cycle_impossible`, `Coordinates.chart_cycle_impossible`, `Coordinates.regular_cycle_impossible` | With the stated height alternatives the arrows force a cycle. Incoming projections lie below the mean. |
| [C9](../paper/C.md) · The negative root | `Cycle.negative_chord_bound`, `Cycle.negative_angle_bound`, `Cycle.negative_projection_strict`, `Cycle.negative_cycle_impossible`, `Cycle.View.same_forbidden`, `Cycle.scalar_cycle_impossible` | The strict chord estimate contradicts the remaining negative projection. |
| [C10](../paper/C.md) · The projection bound on a supporting line | `Model.column_cover`, `Model.column_separation`, `Coordinates.Chart.base_nonaxial`, `Coordinates.Chart.column_estimate`, `Cycle.View.local_hit`, `Coordinates.both_rays_cycle_impossible` | The line-cover estimate provides the first separation alternative in the shared local projection argument. |

## D. Visibility of unit-ring sides

| Manuscript | Lean declarations | Role in the proof |
|---|---|---|
| [D1](../paper/D.md) · Three nearest sites from different dimers | `Delone.extra_nearest`, `Model.dimer_three_nearest`, `three_centroid`, `Model.dimer_cover_sq`, `Model.dimer_cover`, `further_tie` | Two compact maximizations give three nearest sites in distinct dimers and a centroid lower bound. |
| [D2](../paper/D.md) · Visibility at the endpoints of a unit-ring side | `Model.dimer_invisible_bounds`, `Model.strict_cone_direction`, `Cone.orientation`, `Cone.hit_exists`, `Cone.opposite_hit_separate`, `Cone.aligned_close`, `Cone.forward_close`, `Cone.other_nearby`, `Model.dimer_ring_visible`, `Delone.covering_sphere`, `Model.cover_direction` | Two directions on the covering sphere would give one site two short neighbors if a unit-ring side were invisible. |

## E. Pairing and reciprocity of the off-axis unit neighbors

| Manuscript | Lean declarations | Role in the proof |
|---|---|---|
| [E1](../paper/E.md) · Unit heights and partners on a common hemisphere | `Model.signedHeight`, `Model.axial_unit_opposite`, `Model.same_hemisphere_short_pair`, `Model.linked_unique`, `Model.unit_partner_distance_sq`, `Model.unit_partner_separation`, `Model.linked_rotate` | Distance to the partner bounds the signed height. The nearest azimuth forces a match on a common hemisphere. |
| [E2](../paper/E.md) · Counting paired sites by expansion of balls | `Model.paired_iff_bisector`, `Model.dimer_population_step`, `Model.sites_cover_bound`, `Model.sites_max`, `Model.sites_growth_obstruction`, `Model.dimer_count_le`, `Model.paired_shell_structure`, `Model.dimer_shell_eq` | Reversing an incidence and iterating a finite doubling bound gives the shell count inequality and then equality of the two sets. |
| [E3](../paper/E.md) · Exclusion of pairs in the unit shell | `Model.pairCenter_separation`, `Model.adjacent_choice`, `Model.star_propagate`, `Model.star_radius`, `Model.propagated_neighbor`, `Model.no_cross`, `Model.no_paired_site`, `Model.no_bisector_site`, `Model.dimer_height_strict`, `Model.dimer_distinct_opposite` | Four unit cross distances propagate two nearby dimer midpoints. Their separation excludes the bisector sites as well. |
| [E4](../paper/E.md) · Reciprocity of off-axis unit contacts | `Model.dimer_five_on_slice`, `Model.reversed_ring_transport`, `Model.reversed_ring_pole`, `Model.pole_latitude`, `Model.pole_second_height`, `Model.opposite_sites_partner_bound`, `Model.dimer_reverse_obstruction`, `Model.dimer_reciprocity`, `Model.pole_reflection` | Five sites in a slice force a pole. The two height signs and horizontal determinants give the return contradiction. |

## F. A finite bound from two matched dimers

| Manuscript | Lean declarations | Role in the proof |
|---|---|---|
| [F1](../paper/F.md) · Two close images of a point | `FiniteStar.jump`, `FiniteStar.jump_twice`, `FiniteStar.near_bounds`, `FiniteStar.far_bounds`, `FiniteStar.near_distance`, `FiniteStar.far_distance`, `FiniteStar.close_centers` | Two explicit pairs of images under a turn and an involution cover both ranges of c. Each squared separation lies strictly between zero and 0.69 times the squared scale. |
| [F2](../paper/F.md) · An obstruction to a matched pair of dimers | `FiniteStar.midpoint_frame`, `FiniteStar.match_shape`, `FiniteStar.Flag`, `FiniteStar.rotate_site`, `FiniteStar.Flag.reverse`, `FiniteStar.Flag.rotate`, `FiniteStar.Flag.center`, `Model.centers_separated`, `FiniteStar.no_small_flag`, `Model.no_small_match` | Two ordered pairs give a coordinate frame. Reversal and separate endpoint rotations preserve the configuration, contradicting midpoint separation for a small gap. |
| [F3](../paper/F.md) · The height bound at a dimer endpoint | `exists_turn_horizontal_dot_ge`, `Model.opposite_near`, `Model.dimer_active_bound` | Transport a unit point at both endpoints and rotate one copy to the nearest azimuth. Violation of the quantitative inequality would produce the match in F2. |

## G. Exclusion of isolated short edges

| Manuscript | Lean declarations | Role in the proof |
|---|---|---|
| [G1](../paper/G.md) · The isolated-dimer case | `Model.dimer_unit_sides`, `Model.dimer_unit_sides_impossible`, `Model.no_dimer` | The shared positive-height obstruction forces unit sides. The dimer exclusion of B5 finishes the case. |
| [G2](../paper/G.md) · Selection of a positive least height | `Model.dimer_distinct_rings`, `Model.dimer_gap_physical`, `Model.dimer_eq_all`, `Model.equatorial_pair_projections`, `Model.equatorial_radius_floor`, `Model.dimer_equator_impossible`, `Model.dimer_positive`, `Model.unit_side_longitude`, `Model.dimer_selected` | F3 at zero bounds the gap from below. A short equatorial match contradicts this bound, so a longer side yields a positive least height. |
| [G3](../paper/G.md) · The nonaxial projection estimate | `Model.dimer_transverse_projection`, `Model.dimer_partner_projection`, `Cycle.dimer_small_height`, `Cycle.dimer_small_gap`, `Cycle.View.local_hit`, `Model.dimer_active_bound` | Under the nonaxial hypothesis a missing positive arrow forces b below 0.02 and h below 0.4, contradicting F3. |
| [G4](../paper/G.md) · An axial side is impossible | `Model.dimer_single_axial_impossible`, `Model.dimer_axial_exclusion`, `Coordinates.Chart.base_diagonal`, `Coordinates.Chart.base_chord`, `Model.dimer_projection_bounds`, `Coordinates.Chart.dimer_separation` | Two rings contradict the partner gap. One ring would have a fixed-point-free involution on five points. Combine with G3. |
| [G5](../paper/G.md) · The two alternatives for incoming edges | `Coordinates.Chart.measured_gap`, `Coordinates.Chart.same_ring`, `Coordinates.Chart.two_rings`, `Cycle.View.two_above`, `Cycle.View.same_witness`, `Model.dimer_vertex_chart`, `Coordinates.dimer_chart_obstruction` | All reverse heights agree with the minimum, or a different ring gives the gap and height bounds that exclude a negative sign. |

## How to check this table

Run `python3 docs/check_map.py` after building the project. It resolves the listed names in Lean and checks that they occur in the dependency traversal from `Fivefold.weak_fivefold`. Name reachability cannot establish that an English sentence expresses a given Lean type. See the [mathematical audit](AUDIT.md) and [revision record](../history/README.md).
