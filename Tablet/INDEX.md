# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| ActiveLabelCard | definition | definition | closed | - | - | ActiveProfileReindex |
| ActiveLabelFamily | definition | definition | closed | - | - | ActiveProfileReindex, LabelFamily |
| ActiveProfile | definition | definition | closed | - | - | ActiveProfileReindex |
| ActiveProfileExactEquiv | lemma | proof | closed | - | Deleting inactive lists preserves exact profiles | ActiveLabelFamily, ActiveProfile, IsProfile |
| ActiveProfileIndex | definition | definition | closed | - | - | Preamble |
| ActiveProfileProperties | lemma | proof | closed | - | Basic properties of active restriction | ActiveLabelCard, ActiveProfile |
| ActiveProfileReindex | definition | definition | closed | - | - | ActiveProfileIndex |
| ActiveProfileShiftedEquiv | lemma | proof | closed | - | Shiftedness under permitted inactive-list deletion | ActiveLabelFamily, ActiveProfile, ActiveProfileProperties, IsShiftedProfile |
| AffineProfileDefectMonotone | lemma | proof | closed | - | Nonnegative and monotone affine defect | AffineProfileExtremal, AffineProfileShift, AffineRankSandwich, AttainableCardinalities, CIdealBound, ExactProfileCardinalityLe, FullProfileConstruction, FullProfileFamily, IsProfileUnion, LabelFamily, ProfileBaseCount, ProfileCountPascal, ProfileDecrement, ShiftedAffineSliceRecurrence |
| AffineProfileExtremal | definition | definition | closed | - | - | AffineRank, AttainableCardinalities, IsProfileUnion |
| AffineProfileShift | definition | definition | closed | - | - | LabelFamily |
| AffineProfileStrictEquality | lemma | proof | closed | - | Strict equality forces the full common support | AffineProfileDefectMonotone, AffineProfileExtremal, AffineProfileShift, AffineRankPivot, CoordinateSlice, DeleteCoordinate, FixedCoordinateSliceDeletion, FullProfileConstruction, IsProfile, LabelFamily, ProfileBaseCount, ProfileCountPascal, ProfileDecrement, ProfileSliceDecomposition, ProfileSliceRankBound, ShiftedAffineSliceRecurrence, SupportRows |
| AffineProfileWeightOneOneListCase | lemma | proof | closed | - | The nonsingleton one-list weight-one case | AffineProfileExtremal, AffineRank, AttainableCardinalities, FullProfileConstruction, FullProfileFamily, IsProfile, IsProfileUnion, LabelProduct, OneListWeightOneAffineGeometry, ProfileBaseCount, ProfileMultinomial, SupportRows |
| AffineProfileWeightOneSingletonCase | lemma | proof | closed | - | The singleton-label weight-one case | AffineProfileExtremal, AffineRank, AttainableCardinalities, FullProfileConstruction, FullProfileFamily, IsProfile, IsProfileUnion, LabelProduct, ProfileMultinomial, SingletonWeightOneAffineGeometry, SupportRows |
| AffineProfileZeroCase | lemma | proof | closed | - | The zero-profile affine extremal number | AffineProfileExtremal, AffineRank, AffineRankSandwich, AttainableCardinalities, CIdealBound, ExactProfileCardinalityLe, IsProfile, IsProfileUnion, ProfileBoxSum, ProfileExtremal |
| AffineRank | definition | definition | closed | - | - | VectorFamily |
| AffineRankPivot | lemma | proof | closed | - | Affine pivot | AffineRank |
| AffineRankSandwich | lemma | proof | closed | - | Linear--affine rank sandwich | AffineRank, LinearRank |
| AttainableCardinalities | definition | definition | closed | - | - | VectorFamily |
| CIdealBound | corollary | proof | closed | - | The three ideal bounds | CoWeightExtremal, CoWeightIdealEquality, DownSetProfileEquality, IsProfileUnion, ProfileBoxSum, ProfileCountSum, ProfileExtremal, ProfileMultinomial, WeightExtremal, WeightIdealEquality |
| CKZero | corollary | proof | closed | - | The co-weight-zero extremal number and its rigidity | CoWeightIdealEquality, CoWeightZeroProjectionSaturation, FamilyRow, LinearRank, SparseTorusFunctional |
| CMultipleWeights | corollary | proof | closed | - | Finite sets of profiles | FiniteProfileUnionUpperRigidity, FullProfileUnionCount, FullProfileUnionRankBounds, ProfilePartPartition, SupportRows, ZeroProfileIff |
| CoWeight | definition | definition | closed | - | - | Preamble |
| CoWeightExtremal | definition | definition | closed | - | - | AttainableCardinalities, CoWeight, LinearRank |
| CoWeightIdealEquality | lemma | proof | closed | - | Co-weight ideal equality | CoWeightExtremal, CoordinateCountProjection, CoordinateRestriction, ExactCoWeightCount, LengthMonotonicity, LinearRank |
| CoWeightLayerEstimates | lemma | proof | closed | - | Geometric estimates for co-weight layers | CoWeightLayerSize |
| CoWeightLayerSize | definition | definition | closed | - | - | Preamble |
| CoWeightZeroProjectionSaturation | lemma | proof | closed | - | Saturation at equality in the co-weight-zero projection | CoWeight, CoordinateRestriction, ExactCoWeightCount, FamilyRow, LinearRank |
| CoordinateCountProjection | lemma | proof | closed | - | Weight and co-weight under restriction | CoWeight |
| CoordinateHyperplaneBound | lemma | proof | closed | - | Coordinate hyperplanes: bound and equality rigidity | CoWeight, CoWeightLayerEstimates, CoWeightLayerSize, ExactCoWeightCount, RowHyperplaneEncoding, WeightedZeroSetLYM |
| CoordinateRestriction | lemma | proof | closed | - | Injective coordinate restriction | LinearRank |
| CoordinateSlice | definition | definition | closed | - | - | VectorFamily |
| CoordinateSumZero | definition | definition | closed | - | - | Preamble |
| DeleteCoordinate | definition | definition | closed | - | - | VectorFamily |
| DependentFunctionFiberCount | helper | proof | closed | - | Dependent function fiber count | Preamble |
| DownSetProfileEquality | lemma | proof | closed | - | Down-set profile ideal bound | CoordinateRestriction, ExactProfileCount, ExactProfileUnique, IsProfile, IsProfileUnion, LabelFamily, LengthMonotonicity, LinearRank, ProfileCountSum, ProfileExtremal, ProfileProjection |
| DualKernelIndependence | lemma | proof | closed | - | Common kernel and dual independence | Preamble |
| EventuallyZeroOfStrictDescent | lemma | proof | closed | - | Stabilization of a strict natural descent | Preamble |
| ExactCoWeightCount | lemma | proof | closed | - | Exact co-weight count | CoWeight |
| ExactHyperplaneCoWeightCount | lemma | proof | closed | - | Exact co-weight layer count in a hyperplane | CoWeight, CoWeightLayerSize, HyperplaneCorrection, NonzeroDotProductCount |
| ExactProfileCardinalityLe | lemma | proof | closed | - | Exact-profile families are bounded by the extremal number | AttainableCardinalities, CoordinateRestriction, ExactProfileCount, ExactProfileUnique, IsProfileUnion, LengthMonotonicity, ProfileBoxSum, ProfileExtremal, ProfileProjection |
| ExactProfileCount | lemma | proof | closed | - | Exact profile count | DependentFunctionFiberCount, IsProfile, LabelFamily, LabelProduct, ProfileMultinomial |
| ExactProfileExtremalSandwich | lemma | proof | closed | - | Exact-profile affine--linear extremal sandwich | AffineProfileExtremal, AffineRankSandwich, AttainableCardinalities, CIdealBound, CoordinateRestriction, ExactProfileCardinalityLe, ExactProfileCount, IsProfile, LabelFamily, LengthMonotonicity, ProfileBoxSum, ProfileExtremal, ProfileProjection |
| ExactProfileSaturation | lemma | proof | closed | - | Saturation on the support | FullProfileConstruction, FullProfileSpan, IsProfile, LabelProduct, ProfileMultinomial, SupportRestriction, SupportRows |
| ExactProfileUnique | lemma | proof | closed | - | Uniqueness of exact profiles | IsProfile |
| ExactWeightCount | lemma | proof | closed | - | Exact weight count | Preamble |
| ExistsRowHyperplaneEncoding | lemma | proof | closed | - | Encoding arbitrary original rows by hyperplanes | CoWeight, CoordinateRestriction, DualKernelIndependence, LinearRank, RowHyperplaneEncoding |
| FamilyRow | definition | definition | closed | - | - | VectorFamily |
| FiniteProfileThreshold | lemma | proof | closed | - | A common threshold for finitely many nonzero profiles | TMainNonzero |
| FiniteProfileUnionUpperRigidity | lemma | proof | closed | - | Finite-profile upper bounds and equality structure | ExactProfileCardinalityLe, ExactProfileSaturation, FiniteProfileThreshold, FinsetSummandEquality, IsShiftedProfile, LabelProduct, LinearRank, ProfilePartPartition, SupportRows, ZeroProfileIff |
| FinsetSummandEquality | lemma | proof | closed | - | Equality in a finite sum of termwise bounds | Preamble |
| FixedCoordinateSliceDeletion | lemma | proof | closed | - | Deleting a fixed coordinate | AffineRank, CoordinateSlice, DeleteCoordinate |
| FullProfileConstruction | lemma | proof | closed | - | Full-profile lower constructions | AffineRank, ExactProfileCount, FullProfileFamily, IsProfile, LabelFamily, LabelProduct, ProfileMultinomial, SupportRows |
| FullProfileFamily | definition | definition | closed | - | - | IsProfile, VectorFamily |
| FullProfileLinearRankBound | lemma | proof | closed | - | Ambient rank bound for a full profile family | FullProfileFamily, LinearRank |
| FullProfileSpan | lemma | proof | closed | - | Span of a full nonzero profile | CoordinateSumZero, FullProfileFamily, IsProfile, IsShiftedProfile, LabelFamily, LinearRank |
| FullProfileUnionCount | lemma | proof | closed | - | Counting a full finite profile union | ExactProfileCount, ExactProfileUnique, FullProfileFamily, FullProfileUnionFamily, IsProfileUnion |
| FullProfileUnionFamily | definition | definition | closed | - | - | FullProfileFamily |
| FullProfileUnionRankBounds | lemma | proof | closed | - | Common-support rank bounds for finite profile unions | FullProfileFamily, FullProfileUnionFamily, IsShiftedProfile, LinearRank, ShiftedFullProfileRankBound, ZeroProfileIff |
| HyperplaneAltTerm | definition | definition | closed | - | - | Preamble |
| HyperplaneAlternatingShape | lemma | proof | closed | - | Shape of the hyperplane alternating sequence | HyperplaneAltTerm |
| HyperplaneAlternatingTermBound | lemma | proof | closed | - | Uniform bound for the alternating summands | HyperplaneAltTerm |
| HyperplaneCoWeightLowerBound | lemma | proof | closed | - | The \(l.\mathrm{spacecount}\) lower bound | CoWeightLayerSize, ExactHyperplaneCoWeightCount, HyperplaneAlternatingShape, HyperplaneAlternatingTermBound, UnimodalAlternatingSumBound |
| HyperplaneCorrection | definition | definition | closed | - | - | Preamble |
| IsProfile | definition | definition | closed | - | - | LabelFamily |
| IsProfileUnion | definition | definition | closed | - | - | IsProfile |
| IsShiftedProfile | definition | definition | closed | - | - | LabelFamily |
| LabelFamily | definition | definition | closed | - | - | Preamble |
| LabelProduct | definition | definition | closed | - | - | LabelFamily |
| LengthMonotonicity | lemma | proof | closed | - | Monotonicity under adjoining a coordinate | CoWeight, IsProfile, IsProfileUnion, LabelFamily |
| LinearRank | definition | definition | closed | - | - | VectorFamily |
| NoncoordinateHyperplaneDeficit | lemma | proof | closed | - | A noncoordinate hyperplane forces a strict deficit | CoWeight, CoWeightLayerEstimates, CoWeightLayerSize, HyperplaneCoWeightLowerBound, RowHyperplaneEncoding |
| NonzeroDotProductCount | lemma | proof | closed | - | Nonzero dot-product count | Preamble |
| NonzeroLabelFamily | definition | definition | closed | - | - | LabelFamily |
| NonzeroLabelShiftedIff | lemma | proof | closed | - | Shiftedness for all nonzero field labels | IsShiftedProfile, NonzeroLabelFamily, NonzeroLabelSpecializationIdentities |
| NonzeroLabelSpecializationIdentities | lemma | proof | closed | - | One-list cardinality and counting identities | LabelProduct, NonzeroLabelFamily, ProfileMultinomial |
| NonzeroProfileWeightEquivalence | lemma | proof | closed | - | Exact profile equals exact weight | IsProfile, NonzeroLabelFamily |
| OneListWeightOneAffineGeometry | lemma | proof | closed | - | One-list weight-one affine geometry | AffineRank, IsProfile, LabelFamily, SupportRows |
| OrdinaryOneListNonsingletonCase | lemma | proof | closed | - | The nonsingleton one-list case | AffineProfileExtremal, AffineRankSandwich, AttainableCardinalities, ExactProfileCardinalityLe, ExactProfileExtremalSandwich, FullProfileConstruction, FullProfileLinearRankBound, IsProfile, IsProfileUnion, LabelProduct, ProfileExtremal, ProfileMultinomial, SupportRows, TEven |
| OrdinaryShiftedSingletonCase | lemma | proof | closed | - | The shifted singleton-label case | AffineProfileExtremal, AffineRankSandwich, AttainableCardinalities, ExactProfileCardinalityLe, ExactProfileExtremalSandwich, FullProfileConstruction, IsProfile, IsProfileUnion, IsShiftedProfile, LabelProduct, ProfileExtremal, ShiftedFullProfileRankBound, SupportRows, TEven |
| OrdinarySingletonNonshiftedCase | lemma | proof | closed | - | The nonshifted singleton-label case | AffineProfileExtremal, AttainableCardinalities, IsProfile, IsProfileUnion, LabelProduct, ProfileExtremal, SingletonProfileRankEquality, SupportRows, TEven |
| PositiveWeightSpecialization | lemma | proof | closed | - | Positive exact weights | AttainableCardinalities, IsProfileUnion, NonzeroLabelFamily, NonzeroLabelShiftedIff, NonzeroLabelSpecializationIdentities, NonzeroProfileWeightEquivalence, ProfileExtremal, TMain, WeightExtremal |
| Preamble | preamble | preamble | closed | - | - | - |
| ProfileBaseCount | definition | definition | closed | - | - | LabelProduct, ProfileMultinomial |
| ProfileBoxSum | definition | definition | closed | - | - | LabelProduct, ProfileMultinomial |
| ProfileCountPascal | lemma | proof | closed | - | Guarded profile Pascal recurrence | ExactProfileCount, FixedCoordinateSliceDeletion, IsProfile, LabelFamily, LabelProduct, ProfileDecrement, ProfileMultinomial, ProfileSliceDecomposition |
| ProfileCountSum | definition | definition | closed | - | - | LabelProduct, ProfileMultinomial, TruncatedProfiles |
| ProfileDecrement | definition | definition | closed | - | - | Preamble |
| ProfileExtremal | definition | definition | closed | - | - | AttainableCardinalities, IsProfileUnion, LinearRank |
| ProfileMultinomial | definition | definition | closed | - | - | Preamble |
| ProfilePart | definition | definition | closed | - | - | IsProfile, VectorFamily |
| ProfilePartPartition | lemma | proof | closed | - | Partition into exact-profile parts | ExactProfileUnique, IsProfileUnion, LinearRank, ProfilePart |
| ProfileProjection | lemma | proof | closed | - | Profiles under coordinate restriction | IsProfile, LabelFamily |
| ProfileSliceDecomposition | lemma | proof | closed | - | Exact-profile slice decomposition | CoordinateSlice, DeleteCoordinate, IsProfile, LabelFamily, ProfileDecrement |
| ProfileSliceRankBound | lemma | proof | closed | - | One-step rank bound for a slice | AffineRank, AffineRankPivot, CoordinateSlice, FixedCoordinateSliceDeletion |
| RankDeficientCoWeightDeficit | lemma | proof | closed | - | Rank-deficient families have a strict deficit | AttainableCardinalities, CoWeightExtremal, CoWeightIdealEquality, CoWeightLayerEstimates, CoWeightLayerSize, ExactCoWeightCount, LengthMonotonicity, LinearRank |
| RowHyperplaneEncoding | definition | definition | closed | - | - | CoWeight, VectorFamily |
| ShiftedAffineSliceRecurrence | lemma | proof | closed | - | Shifted affine slice recurrence | AffineProfileExtremal, AffineProfileShift, AffineRankSandwich, CIdealBound, ExactProfileCardinalityLe, ExactProfileCount, FixedCoordinateSliceDeletion, FullProfileConstruction, FullProfileFamily, IsProfile, IsProfileUnion, LabelFamily, LengthMonotonicity, ProfileBaseCount, ProfileBoxSum, ProfileDecrement, ProfileExtremal, ProfileSliceDecomposition, ProfileSliceRankBound, SupportRows |
| ShiftedFullProfileRankBound | lemma | proof | closed | - | Shifted full profiles lie in the sum-zero hyperplane | FullProfileFamily, IsProfile, IsShiftedProfile, LabelFamily, LinearRank |
| SingletonProfileRankEquality | lemma | proof | closed | - | Affine rank equals rank in the nonshifted singleton case | AffineRank, AffineRankSandwich, IsProfile, LabelFamily, LinearRank |
| SingletonWeightOneAffineGeometry | lemma | proof | closed | - | Singleton-label weight-one affine geometry | AffineRank, IsProfile, LabelFamily, SupportRows |
| SparseTorusFunctional | lemma | proof | closed | - | A functional nonvanishing on the torus is one-sparse | Preamble |
| SupportRestriction | definition | definition | closed | - | - | SupportRows, VectorFamily |
| SupportRows | definition | definition | closed | - | - | VectorFamily |
| TCo | theorem | proof | closed | - | The eventual co-weight theorem | CKZero, CoWeightLayerSize, TCoNonzero |
| TCoNonzero | theorem | proof | closed | - | The positive co-weight theorem | CoWeight, CoWeightExtremal, CoWeightLayerSize, CoordinateHyperplaneBound, ExactCoWeightCount, ExistsRowHyperplaneEncoding, LinearRank, NoncoordinateHyperplaneDeficit, RankDeficientCoWeightDeficit, VectorFamily |
| TEven | theorem | proof | closed | - | The eventual affine profile theorem | AffineProfileDefectMonotone, AffineProfileExtremal, AffineProfileShift, AffineProfileStrictEquality, AffineProfileWeightOneOneListCase, AffineProfileWeightOneSingletonCase, AffineProfileZeroCase, AffineRank, AffineRankPivot, AffineRankSandwich, CIdealBound, EventuallyZeroOfStrictDescent, FullProfileConstruction, IsProfile, IsProfileUnion, LabelFamily, LabelProduct, ProfileBaseCount, ProfileCountPascal, ProfileDecrement, ProfileMultinomial, ShiftedAffineSliceRecurrence, SupportRows |
| TMain | theorem | proof | closed | - | The eventual ordinary profile theorem | IsShiftedProfile, OrdinaryOneListNonsingletonCase, OrdinaryShiftedSingletonCase, OrdinarySingletonNonshiftedCase |
| TMainNonzero | theorem | proof | closed | - | The eventual nonzero-profile theorem | ActiveLabelCard, ActiveLabelFamily, ActiveProfile, ActiveProfileExactEquiv, ActiveProfileProperties, ActiveProfileShiftedEquiv, ExactProfileCount, ProfileExtremal, SupportRows, TMain |
| TMainSpecial | theorem | proof | closed | - | The eventual exact-weight theorem | PositiveWeightSpecialization, WeightExtremal, WeightIdealEquality |
| TruncatedProfiles | definition | definition | closed | - | - | Preamble |
| UnimodalAlternatingSumBound | lemma | proof | closed | - | Alternating sum of a unimodal sequence | Preamble |
| VectorFamily | definition | definition | closed | - | - | Preamble |
| WeightExtremal | definition | definition | closed | - | - | AttainableCardinalities, LinearRank |
| WeightIdealEquality | lemma | proof | closed | - | Weight ideal equality | CoordinateCountProjection, CoordinateRestriction, ExactWeightCount, LengthMonotonicity, LinearRank, WeightExtremal |
| WeightedZeroSetLYM | lemma | proof | closed | - | Weighted zero-set LYM inequality | Preamble |
| ZeroProfileIff | lemma | proof | closed | - | The zero profile | IsProfile, LabelFamily |

**Total:** 116 nodes | **Closed:** 116 | **Open:** 0
