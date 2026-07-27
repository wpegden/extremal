# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| ActiveLabelCard | definition | definition | closed | - | - | ActiveProfileReindex |
| ActiveLabelFamily | definition | definition | closed | - | - | ActiveProfileReindex, LabelFamily |
| ActiveProfile | definition | definition | closed | - | - | ActiveProfileReindex |
| ActiveProfileExactEquiv | lemma | proof | closed | - | Deleting inactive lists preserves exact profiles | ActiveLabelFamily, ActiveProfile, IsProfile |
| ActiveProfileExtremalEq | lemma | proof | open | - | Inactive-list invariance of the singleton-profile extremal value | ActiveProfileExactEquiv, ProfileExtremal |
| ActiveProfileFormulaTransport | lemma | proof | open | - | Exact-profile formulas under active restriction | ActiveProfileExactEquiv, ExactProfileCount, IsShiftedProfile |
| ActiveProfileIndex | definition | definition | closed | - | - | Preamble |
| ActiveProfileProperties | lemma | proof | open | - | Basic properties of active restriction | ActiveLabelCard, ActiveProfile |
| ActiveProfileReindex | definition | definition | closed | - | - | ActiveProfileIndex |
| ActiveProfileShiftedEquiv | lemma | proof | open | - | Shiftedness under permitted inactive-list deletion | ActiveLabelFamily, ActiveProfile, ActiveProfileProperties, IsShiftedProfile |
| AdjoinColumn | definition | definition | closed | - | - | VectorFamily |
| AffineProfileDefectMonotone | lemma | proof | open | - | Nonnegative and monotone affine defect | AffineProfileShift, FullProfileConstruction, FullProfileFamily, ProfileBaseCount, ProfileCountPascal, ProfileDecrement, ShiftedAffineSliceRecurrence |
| AffineProfileExtremal | definition | definition | closed | - | - | AffineRank, AttainableCardinalities, IsProfileUnion |
| AffineProfileShift | definition | definition | closed | - | - | LabelFamily |
| AffineProfileStrictEquality | lemma | proof | open | - | Strict equality forces the full common support | AffineProfileDefectMonotone, AffineProfileExtremal, AffineProfileShift, AffineRankPivot, CoordinateSlice, DeleteCoordinate, FixedCoordinateSliceDeletion, FullProfileConstruction, ProfileBaseCount, ProfileCountPascal, ProfileDecrement, ProfileSliceDecomposition, ProfileSliceRankBound, SupportRows |
| AffineRank | definition | definition | closed | - | - | VectorFamily |
| AffineRankPivot | lemma | proof | open | - | Affine pivot | AdjoinColumn, AffineRank |
| AffineRankSandwich | lemma | proof | open | - | Linear--affine rank sandwich | AffineRank, LinearRank |
| AttainableCardinalities | definition | definition | closed | - | - | VectorFamily |
| CIdealBound | corollary | proof | open | - | The three ideal bounds | CoWeightIdealEquality, DownSetProfileEquality, IsDownSet, ProfileBoxSum, ProfileCountSum, ProfileMultinomial, WeightIdealEquality |
| CKZero | corollary | proof | open | - | The co-weight-zero extremal number and its rigidity | CoWeightIdealEquality, CoWeightZeroProjectionSaturation, FamilyRow, SparseTorusFunctional |
| CMultipleWeights | corollary | proof | open | - | Finite sets of profiles | FiniteProfileUnionUpperRigidity, FullProfileUnionCount, FullProfileUnionRankBounds, ProfilePartPartition, SupportRowsCharacterization, ZeroProfileIff |
| CoWeight | definition | definition | closed | - | - | Preamble |
| CoWeightExtremal | definition | definition | closed | - | - | AttainableCardinalities, CoWeight, LinearRank |
| CoWeightIdealEquality | lemma | proof | open | - | Co-weight ideal equality | CoWeightExtremal, CoordinateCountProjection, CoordinateRestriction, ExactCoWeightCount, LengthMonotonicity |
| CoWeightLayerEstimates | lemma | proof | open | - | Geometric estimates for co-weight layers | CoWeightLayerSize |
| CoWeightLayerSize | definition | definition | closed | - | - | Preamble |
| CoWeightZeroProjectionSaturation | lemma | proof | open | - | Saturation at equality in the co-weight-zero projection | CoWeight, CoordinateRestriction, ExactCoWeightCount, FamilyRow, LinearRank |
| CoordinateCountProjection | lemma | proof | open | - | Weight and co-weight under restriction | CoWeight, Weight |
| CoordinateHyperplaneBound | lemma | proof | open | - | Coordinate hyperplanes: bound and equality rigidity | CoWeightLayerEstimates, CoWeightLayerSize, ExactCoWeightCount, RowHyperplaneEncoding, WeightedZeroSetLYM |
| CoordinateRestriction | lemma | proof | open | - | Injective coordinate restriction | LinearRank |
| CoordinateSlice | definition | definition | closed | - | - | VectorFamily |
| CoordinateSumZero | definition | definition | closed | - | - | Preamble |
| DeleteCoordinate | definition | definition | closed | - | - | VectorFamily |
| DistinctColumns | lemma | proof | closed | - | Distinct-column semantics | VectorFamily |
| DownSetProfileEquality | lemma | proof | open | - | Down-set profile ideal bound | CoordinateRestriction, ExactProfileCount, IsDownSet, LengthMonotonicity, ProfileCountSum, ProfileExtremal, ProfileProjection |
| DualKernelIndependence | lemma | proof | open | - | Common kernel and dual independence | Preamble |
| EventuallyZeroOfStrictDescent | lemma | proof | closed | - | Stabilization of a strict natural descent | Preamble |
| ExactCoWeightCount | lemma | proof | open | - | Exact co-weight count | CoWeight |
| ExactHyperplaneCoWeightCount | lemma | proof | open | - | Exact co-weight layer count in a hyperplane | CoWeight, CoWeightLayerSize, HyperplaneCorrection, NonzeroDotProductCount |
| ExactProfileCardinalityLe | lemma | proof | open | - | Exact-profile families are bounded by the extremal number | AttainableCardinalities, CoordinateRestriction, ExactProfileCount, ExactProfileUnique, IsProfileUnion, LengthMonotonicity, ProfileBox, ProfileBoxSum, ProfileExtremal, ProfileProjection |
| ExactProfileCount | lemma | proof | open | - | Exact profile count | IsProfile, LabelFamily, LabelProduct, ProfileMultinomial |
| ExactProfileExtremalSandwich | lemma | proof | open | - | Exact-profile affine--linear extremal sandwich | AffineProfileExtremal, AffineRankSandwich, AttainableCardinalities, CIdealBound, CoordinateRestriction, ExactProfileCount, IsProfile, LabelFamily, LengthMonotonicity, ProfileBox, ProfileBoxSum, ProfileExtremal, ProfileProjection |
| ExactProfileSaturation | lemma | proof | open | - | Saturation on the support | FullProfileConstruction, FullProfileSpan, IsProfile, LabelProduct, ProfileMultinomial, SupportRestriction, SupportRowsCharacterization |
| ExactProfileUnique | lemma | proof | closed | - | Uniqueness of exact profiles | IsProfile |
| ExactWeightCount | lemma | proof | open | - | Exact weight count | Weight |
| ExistsRowHyperplaneEncoding | lemma | proof | open | - | Encoding arbitrary original rows by hyperplanes | CoWeight, CoordinateRestriction, DualKernelIndependence, LinearRank, RowHyperplaneEncoding |
| FamilyRow | definition | definition | closed | - | - | VectorFamily |
| FiniteProfileThreshold | lemma | proof | open | - | A common threshold for finitely many nonzero profiles | TMainNonzero |
| FiniteProfileUnionUpperRigidity | lemma | proof | open | - | Finite-profile upper bounds and equality structure | ExactProfileCardinalityLe, ExactProfileSaturation, FiniteProfileThreshold, FinsetSummandEquality, IsShiftedProfile, LabelProduct, ProfilePartPartition, SupportRowsCharacterization, ZeroProfileIff |
| FinsetSummandEquality | lemma | proof | closed | - | Equality in a finite sum of termwise bounds | Preamble |
| FixedCoordinateSliceDeletion | lemma | proof | closed | - | Deleting a fixed coordinate | AffineRank, CoordinateSlice, DeleteCoordinate |
| FullProfileConstruction | lemma | proof | open | - | Full-profile lower constructions | AffineRank, ExactProfileCount, FullProfileFamily, IsProfile, LabelFamily, LabelProduct, ProfileMultinomial, SupportRows |
| FullProfileFamily | definition | definition | closed | - | - | IsProfile, VectorFamily |
| FullProfileLinearRankBound | lemma | proof | closed | - | Ambient rank bound for a full profile family | FullProfileFamily, LinearRank |
| FullProfileSpan | lemma | proof | open | - | Span of a full nonzero profile | CoordinateSumZero, FullProfileFamily, IsProfile, IsShiftedProfile, LabelFamily, LinearRank |
| FullProfileUnionCount | lemma | proof | open | - | Counting a full finite profile union | ExactProfileCount, ExactProfileUnique, FullProfileFamily, FullProfileUnionFamily, IsProfileUnion, ZeroProfileContribution |
| FullProfileUnionFamily | definition | definition | closed | - | - | FullProfileFamily |
| FullProfileUnionRankBounds | lemma | proof | open | - | Common-support rank bounds for finite profile unions | FullProfileUnionFamily, IsShiftedProfile, LinearRank, ShiftedFullProfileRankBound, ZeroProfileContribution |
| HyperplaneAltTerm | definition | definition | closed | - | - | Preamble |
| HyperplaneAlternatingShape | lemma | proof | open | - | Shape of the hyperplane alternating sequence | HyperplaneAltTerm |
| HyperplaneAlternatingTermBound | lemma | proof | open | - | Uniform bound for the alternating summands | HyperplaneAltTerm |
| HyperplaneCoWeightLowerBound | lemma | proof | open | - | The \(l.\mathrm{spacecount}\) lower bound | CoWeightLayerSize, ExactHyperplaneCoWeightCount, HyperplaneAlternatingShape, HyperplaneAlternatingTermBound, UnimodalAlternatingSumBound |
| HyperplaneCorrection | definition | definition | closed | - | - | Preamble |
| IsDownSet | definition | definition | closed | - | - | Preamble |
| IsProfile | definition | definition | closed | - | - | LabelFamily |
| IsProfileUnion | definition | definition | closed | - | - | IsProfile |
| IsShiftedProfile | definition | definition | closed | - | - | LabelFamily |
| LabelFamily | definition | definition | closed | - | - | Preamble |
| LabelProduct | definition | definition | closed | - | - | LabelFamily |
| LengthMonotonicity | lemma | proof | open | - | Monotonicity under adjoining a coordinate | CoWeight, IsProfile, IsProfileUnion, LabelFamily, Weight |
| LinearRank | definition | definition | closed | - | - | VectorFamily |
| NoncoordinateHyperplaneDeficit | lemma | proof | open | - | A noncoordinate hyperplane forces a strict deficit | CoWeightLayerEstimates, CoWeightLayerSize, HyperplaneCoWeightLowerBound, RowHyperplaneEncoding |
| NonzeroDotProductCount | lemma | proof | open | - | Nonzero dot-product count | Preamble |
| NonzeroLabelFamily | definition | definition | closed | - | - | LabelFamily |
| NonzeroLabelShiftedIff | lemma | proof | open | - | Shiftedness for all nonzero field labels | IsShiftedProfile, NonzeroLabelFamily, NonzeroLabelSpecializationIdentities |
| NonzeroLabelSpecializationIdentities | lemma | proof | open | - | One-list cardinality and counting identities | LabelProduct, NonzeroLabelFamily, ProfileMultinomial |
| NonzeroProfileExtremalEquality | lemma | proof | open | - | The one-list profile extremal problem is the weight problem | IsProfileUnion, NonzeroProfileWeightEquivalence, ProfileExtremal, WeightExtremal |
| NonzeroProfileWeightEquivalence | lemma | proof | closed | - | Exact profile equals exact weight | IsProfile, NonzeroLabelFamily, Weight |
| OrdinaryOneListNonsingletonCase | lemma | proof | open | - | The nonsingleton one-list case | AffineRankSandwich, AttainableCardinalities, ExactProfileExtremalSandwich, FullProfileConstruction, FullProfileLinearRankBound, IsProfile, ProfileExtremal, SupportRows, TEven |
| OrdinaryShiftedSingletonCase | lemma | proof | open | - | The shifted singleton-label case | AffineRankSandwich, AttainableCardinalities, ExactProfileExtremalSandwich, FullProfileConstruction, IsProfile, IsShiftedProfile, LabelProduct, ProfileExtremal, ShiftedFullProfileRankBound, SupportRows, TEven |
| OrdinarySingletonNonshiftedCase | lemma | proof | open | - | The nonshifted singleton-label case | AffineProfileExtremal, AttainableCardinalities, IsProfile, LabelProduct, ProfileExtremal, SingletonProfileRankEquality, SupportRows, TEven |
| PositiveWeightSpecialization | lemma | proof | open | - | Positive exact weights | NonzeroLabelFamily, NonzeroLabelShiftedIff, NonzeroLabelSpecializationIdentities, NonzeroProfileExtremalEquality, TMain |
| Preamble | preamble | preamble | closed | - | - | - |
| ProfileBaseCount | definition | definition | closed | - | - | LabelProduct, ProfileMultinomial |
| ProfileBox | definition | definition | closed | - | - | Preamble |
| ProfileBoxSum | definition | definition | closed | - | - | LabelProduct, ProfileBox, ProfileMultinomial |
| ProfileCountPascal | lemma | proof | open | - | Guarded profile Pascal recurrence | ExactProfileCount, FixedCoordinateSliceDeletion, LabelFamily, LabelProduct, ProfileDecrement, ProfileMultinomial, ProfileSliceDecomposition |
| ProfileCountSum | definition | definition | closed | - | - | LabelProduct, ProfileMultinomial, TruncatedProfiles |
| ProfileDecrement | definition | definition | closed | - | - | Preamble |
| ProfileExtremal | definition | definition | closed | - | - | AttainableCardinalities, IsProfileUnion, LinearRank |
| ProfileMultinomial | definition | definition | closed | - | - | Preamble |
| ProfilePart | definition | definition | closed | - | - | IsProfile, VectorFamily |
| ProfilePartPartition | lemma | proof | open | - | Partition into exact-profile parts | ExactProfileUnique, IsProfileUnion, LinearRank, ProfilePart |
| ProfileProjection | lemma | proof | open | - | Profiles under coordinate restriction | IsProfile, LabelFamily |
| ProfileSliceDecomposition | lemma | proof | open | - | Exact-profile slice decomposition | CoordinateSlice, DeleteCoordinate, IsProfile, LabelFamily, ProfileDecrement |
| ProfileSliceRankBound | lemma | proof | open | - | One-step rank bound for a slice | AffineRankPivot, FixedCoordinateSliceDeletion |
| RankDeficientCoWeightDeficit | lemma | proof | open | - | Rank-deficient families have a strict deficit | AttainableCardinalities, CoWeightExtremal, CoWeightIdealEquality, CoWeightLayerEstimates, CoWeightLayerSize, ExactCoWeightCount, LengthMonotonicity, LinearRank |
| RowHyperplaneEncoding | definition | definition | closed | - | - | CoWeight, VectorFamily |
| ShiftedAffineSliceRecurrence | lemma | proof | open | - | Shifted affine slice recurrence | AffineProfileExtremal, AffineProfileShift, AffineRankSandwich, CIdealBound, FixedCoordinateSliceDeletion, FullProfileConstruction, IsProfile, ProfileBaseCount, ProfileDecrement, ProfileSliceDecomposition, ProfileSliceRankBound |
| ShiftedFullProfileRankBound | lemma | proof | open | - | Shifted full profiles lie in the sum-zero hyperplane | FullProfileFamily, IsProfile, IsShiftedProfile, LabelFamily, LinearRank |
| SingletonProfileRankEquality | lemma | proof | open | - | Affine rank equals rank in the nonshifted singleton case | AffineRank, AffineRankSandwich, IsProfile, LabelFamily, LinearRank |
| SparseTorusFunctional | lemma | proof | open | - | A functional nonvanishing on the torus is one-sparse | Preamble |
| SupportRestriction | definition | definition | closed | - | - | SupportRows, VectorFamily |
| SupportRows | definition | definition | closed | - | - | VectorFamily |
| SupportRowsCharacterization | lemma | proof | closed | - | Nonzero-row semantics | SupportRows |
| TCo | theorem | proof | closed | - | The eventual co-weight theorem | CKZero, CoWeightLayerSize, TCoNonzero |
| TCoNonzero | theorem | proof | open | - | The positive co-weight theorem | CoWeight, CoWeightExtremal, CoWeightLayerSize, CoordinateHyperplaneBound, ExactCoWeightCount, ExistsRowHyperplaneEncoding, LinearRank, NoncoordinateHyperplaneDeficit, RankDeficientCoWeightDeficit, VectorFamily |
| TEven | theorem | proof | open | - | The eventual affine profile theorem | AffineProfileDefectMonotone, AffineProfileExtremal, AffineProfileShift, AffineProfileStrictEquality, AffineRank, AffineRankPivot, CIdealBound, EventuallyZeroOfStrictDescent, FullProfileConstruction, IsProfile, ProfileBaseCount, ProfileCountPascal, ProfileDecrement, ShiftedAffineSliceRecurrence, SupportRows |
| TMain | theorem | proof | closed | - | The eventual ordinary profile theorem | IsShiftedProfile, OrdinaryOneListNonsingletonCase, OrdinaryShiftedSingletonCase, OrdinarySingletonNonshiftedCase |
| TMainNonzero | theorem | proof | open | - | The eventual nonzero-profile theorem | ActiveLabelCard, ActiveProfileExtremalEq, ActiveProfileFormulaTransport, ActiveProfileProperties, ActiveProfileShiftedEquiv, SupportRows, TMain |
| TMainSpecial | theorem | proof | open | - | The eventual exact-weight theorem | PositiveWeightSpecialization, WeightZeroSpecialization |
| TruncatedProfiles | definition | definition | closed | - | - | Preamble |
| UnimodalAlternatingSumBound | lemma | proof | open | - | Alternating sum of a unimodal sequence | Preamble |
| VectorFamily | definition | definition | closed | - | - | Preamble |
| Weight | definition | definition | closed | - | - | Preamble |
| WeightExtremal | definition | definition | closed | - | - | AttainableCardinalities, LinearRank, Weight |
| WeightIdealEquality | lemma | proof | open | - | Weight ideal equality | CoordinateCountProjection, CoordinateRestriction, ExactWeightCount, LengthMonotonicity, WeightExtremal |
| WeightZeroSpecialization | lemma | proof | open | - | Exact weight zero | WeightExtremal, WeightIdealEquality |
| WeightedZeroSetLYM | lemma | proof | open | - | Weighted zero-set LYM inequality | Preamble, Weight |
| ZeroProfileContribution | lemma | proof | open | - | Contribution of the zero profile | ExactProfileUnique, FullProfileFamily, FullProfileUnionFamily, ProfilePart, ZeroProfileIff |
| ZeroProfileIff | lemma | proof | closed | - | The zero profile | IsProfile, LabelFamily |

**Total:** 121 nodes | **Closed:** 56 | **Open:** 65
