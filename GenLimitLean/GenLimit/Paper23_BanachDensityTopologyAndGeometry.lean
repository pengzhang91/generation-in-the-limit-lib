import GenLimit.Paper23_BanachDensityTopologyAndGeometry.GridGeneration
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.LacunaryRows
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.VolumeBand
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.LogPowerCriterion
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.OverviewFilter
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.AnchorGeneration
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.RadialCounts
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.DyadicRequirements
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.ScaleThresholds
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.MatchingStrips
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.MovingCubes
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.FilteredObstruction
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.FiniteRectangleGame
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.UnitBoxObstruction
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.IdentificationCheck
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.Results.Overview
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.Results.Additional
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.DiscrepancyTiers
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.IntervalLeaks
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.StripPairing
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.WindowObstructionCheck

/-!
# #23 Banach Density, Topology, and Geometry

Includes the unrestricted obstruction in Theorem 2.2 and Corollaries 4.2–4.3,
the ambient-window version of 4.1, sharp Theorem 4.5 and Corollaries 4.6–4.7,
the identification counterexample for Corollary 5.7, the rectangular obstruction 5.1 under
both growth filters, the sharp centered-cube Theorem 5.8, the repaired
size-sensitive coloring theorem with its published constants and the
unit-box counterexample to the geometric-length version of 5.9, the one-dimensional density definitions,
perfect-tower topology, finite ranks, repaired Claim 4.11, finite-tree LCA
Claims 4.18/4.20, and the nice-schedule characterization of Jon Kleinberg and
Fan Wei, *Validity, Sparse Holes, and Breadth in Language Generation: Banach
Density, Topology, and Geometry* (arXiv:2604.02385v2).

`Results/Additional.lean` adds the target-rank counterexample to Theorem 4.1
and, under the later Theorem 8.2 of arXiv:2611.14887v1 as an explicit
hypothesis, the log-power cases of 5.5–5.6 and the corrected Corollary 5.7.
-/
