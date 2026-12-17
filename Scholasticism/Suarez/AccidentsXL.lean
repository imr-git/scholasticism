import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XL.1 §§5–6, 12–16. A continuous magnitude has parts that could be separated and counted. Prior to
    separation adjacent parts share a boundary. With already distinct objects, counting divides the
    collection by selecting its members. These are two different grounds for divisibility. -/
theorem dm_40_1_divisibility_of_magnitude {Entity : Type u}
    (magnitude potentialParts divisible discreteMultitude separateUnits countable divisibleByDesignation
        physicalMagnitude hasPartsThatCouldBeSeparate divisibleBySelection partsOnlyImplicit : Entity → Prop)
    (sharesBoundary : Entity → Entity → Prop)
    (body left right number q : Entity)
    (contiguous_parts : magnitude body → sharesBoundary left right ∧ potentialParts body)
    (parts_allow_division : potentialParts body → divisible body)
    (units_are_distinct : discreteMultitude number → separateUnits number ∧ countable number)
    (counting_partitions : countable number → divisibleByDesignation number)
    (quantity_criterion : physicalMagnitude q ↔ hasPartsThatCouldBeSeparate q ∧ divisibleBySelection q)
    (merely_virtual_parts : partsOnlyImplicit q → ¬ hasPartsThatCouldBeSeparate q)
    : ((magnitude body → divisible body ∧ sharesBoundary left right) ∧ (discreteMultitude number →
        separateUnits number ∧ divisibleByDesignation number)) ∧ (partsOnlyImplicit q → ¬ physicalMagnitude
        q) := by
  classical
  aesop

/-- DM XL.2 §§7–8, 14, 19. Suárez takes the Eucharist as a case in which the bread ceases to exist and
    its particular quantity persists. Identical items could not differ in persistence, and a dependent
    mode could not outlast the thing it modifies. He extends the argument to independently preservable
    qualities and distinguishes having dimensions from currently occupying an extended region. -/
theorem dm_40_2_quantity_survives_substance {Entity : Type u}
    (persistsAfterConversion separableQuality quantityInSacrament remainsQuantity occupiesExtendedRegion :
        Entity → Prop)
    (dependentModeOf retainsOwnQuantityWithoutQuality : Entity → Entity → Prop)
    (quantity bread quality q : Entity)
    (quantity_persists : persistsAfterConversion quantity)
    (bread_ceases : ¬ persistsAfterConversion bread)
    (modes_require_bearers : dependentModeOf quantity bread → (persistsAfterConversion quantity →
        persistsAfterConversion bread))
    (separability_implies_distinction : retainsOwnQuantityWithoutQuality quantity quality → (quantity ≠
        quality))
    (quality_can_be_removed : separableQuality quality → retainsOwnQuantityWithoutQuality quantity quality)
    (exceptional_spatial_presence : quantityInSacrament q → remainsQuantity q ∧ ¬ occupiesExtendedRegion q)
    : ((quantity ≠ bread) ∧ ¬ dependentModeOf quantity bread) ∧ ((separableQuality quality → (quantity ≠
        quality)) ∧ (quantityInSacrament q → remainsQuantity q ∧ ¬ occupiesExtendedRegion q)) := by
  classical
  aesop

/-- DM XL.3 §§9–13. A length is measurable because it has extension. Using that length as a standard
    requires someone to select it and compare something with it. The selection changes what the length
    is used for while leaving its extension intact. -/
theorem dm_40_3_measurement_as_attribute {Magnitude : Type u}
    (actuallyUsedToMeasure comparisonDependentRole essentialToBeingExtended extended measurable
        usedAsStandard chosen suitableAsStandard presupposesExtension constitutesExtension : Magnitude →
        Prop)
    (q : Magnitude)
    (actual_comparison : actuallyUsedToMeasure q → comparisonDependentRole q)
    (relational_status : comparisonDependentRole q → ¬ essentialToBeingExtended q)
    (extension_allows_measurement : extended q → measurable q)
    (adoption_required : usedAsStandard q → chosen q)
    (extension_presupposed : suitableAsStandard q → presupposesExtension q)
    (no_self_presupposition : constitutesExtension q → ¬ presupposesExtension q)
    : ((actuallyUsedToMeasure q → ¬ essentialToBeingExtended q) ∧ (extended q ∧ ¬ chosen q → measurable q ∧ ¬
        usedAsStandard q)) ∧ (suitableAsStandard q → ¬ constitutesExtension q) := by
  classical
  aesop

/-- DM XL.4 §§7–17, 25–28. A body’s parts are already distinct. What quantity explains is their capacity
    to occupy different places. Suárez allows that supernatural intervention could suspend their spatial
    spread while leaving that capacity intact. The capacity also explains the body’s physical
    divisibility. -/
theorem dm_40_4_aptitudinal_extension {Entity : Type u}
    (hasQuantity canOccupyDistinctPlaces spatiallySpread spreadIsNecessary hasMaterialParts
        hasNumericallyDistinctParts bearsQuantitativeExtension hasCapacityForDistinctLocations
        physicalDivisibility : Entity → Prop)
    (body m : Entity)
    (quantity_gives_capacity : hasQuantity body → canOccupyDistinctPlaces body)
    (extended_body : hasQuantity body)
    (spatial_separation_suspended : ¬ spatiallySpread body)
    (necessity_test : spreadIsNecessary body → (canOccupyDistinctPlaces body → spatiallySpread body))
    (material_parts_are_distinct : hasMaterialParts m → hasNumericallyDistinctParts m)
    (capacity_for_distinct_places : bearsQuantitativeExtension m ↔ hasCapacityForDistinctLocations m)
    (divisibility_requires_capacity : physicalDivisibility m → hasCapacityForDistinctLocations m)
    : (canOccupyDistinctPlaces body ∧ ¬ spreadIsNecessary body) ∧ ((hasMaterialParts m →
        hasNumericallyDistinctParts m) ∧ (physicalDivisibility m → bearsQuantitativeExtension m)) := by
  classical
  aesop

/-- DM XL.5 §§28–36, 40–48. Suárez favors a view on which a finite magnitude has actual boundaries, both
    at its ends and where adjacent parts meet. A shared boundary belongs equally to either side and
    cannot be identical to both distinct parts. The continuum requires boundaries and extended parts to
    have the structure it has. -/
theorem dm_40_5_boundary_distinct_from_parts {Entity : Type u}
    (finiteContinuousMagnitude extendedFromParts needsBoundary hasJoinedParts indivisibleLimit
        consistsSolelyOfBoundaries : Entity → Prop)
    (terminates joinsAdjacentParts : Entity → Entity → Prop)
    (m left right : Entity)
    (finite_magnitude : finiteContinuousMagnitude m)
    (structure_of_magnitude : finiteContinuousMagnitude m → extendedFromParts m ∧ needsBoundary m ∧
        hasJoinedParts m)
    (terminal_boundary : needsBoundary m → (∃ t, indivisibleLimit t ∧ terminates t m))
    (internal_boundary : hasJoinedParts m → (∃ t, indivisibleLimit t ∧ joinsAdjacentParts t m))
    (extension_requires_parts : extendedFromParts m → ¬ consistsSolelyOfBoundaries m)
    (distinct_parts : (left ≠ right))
    (symmetry_of_boundary : ∀ t, joinsAdjacentParts t m → ((t = left) ↔ (t = right)))
    : (∃ t, indivisibleLimit t ∧ terminates t m) ∧ (∃ t, indivisibleLimit t ∧ joinsAdjacentParts t m ∧ (t ≠
        left) ∧ (t ≠ right)) ∧ ¬ consistsSolelyOfBoundaries m := by
  classical
  obtain ⟨parts, bounded, joined⟩ := structure_of_magnitude finite_magnitude
  obtain ⟨limit, indivisible, joins⟩ := internal_boundary joined
  have symmetric := symmetry_of_boundary limit joins
  have outsideLeft : limit ≠ left := fun same => distinct_parts (same.symm.trans (symmetric.mp same))
  have outsideRight : limit ≠ right := fun same => outsideLeft (symmetric.mpr same)
  exact ⟨terminal_boundary bounded, ⟨limit, indivisible, joins, outsideLeft, outsideRight⟩, extension_requires_parts parts⟩

/-- DM XL.6 §§1, 5–6, 9–11. A line, a surface and a solid are different kinds of continuous magnitude. A
    line extends lengthwise, a surface has breadth as well, and a solid also has depth. A point bounds a
    line but has no extension of its own. The dimensional differences concern the manner in which an
    item extends. -/
theorem dm_40_6_dimensional_species {Entity : Type u}
    (hasBreadth hasDepth extendedMagnitude continuousQuantity : Entity → Prop)
    (sameSpecies : Entity → Entity → Prop)
    (line surface solid tip : Entity)
    (dimensional_invariance : ∀ a b, sameSpecies a b → (hasBreadth a ↔ hasBreadth b) ∧ (hasDepth a ↔ hasDepth
        b))
    (breadth_conditions : ¬ hasBreadth line ∧ hasBreadth surface ∧ hasBreadth solid)
    (depth_conditions : ¬ hasDepth surface ∧ hasDepth solid)
    (extended_examples : extendedMagnitude line ∧ extendedMagnitude surface ∧ extendedMagnitude solid)
    (quantity_criterion : ∀ z, continuousQuantity z ↔ extendedMagnitude z)
    (point_has_no_extension : ¬ extendedMagnitude tip)
    : (continuousQuantity line ∧ continuousQuantity surface ∧ continuousQuantity solid ∧ ¬ continuousQuantity
        tip) ∧ ¬ sameSpecies line surface ∧ ¬ sameSpecies line solid ∧ ¬ sameSpecies surface solid := by
  classical
  refine ⟨⟨(quantity_criterion line).mpr extended_examples.1, (quantity_criterion surface).mpr extended_examples.2.1, (quantity_criterion solid).mpr extended_examples.2.2, ?_⟩, ?_, ?_, ?_⟩
  · exact fun claim => point_has_no_extension ((quantity_criterion tip).mp claim)
  · exact fun claim => breadth_conditions.1 ((dimensional_invariance line surface claim).1.mpr breadth_conditions.2.1)
  · exact fun claim => breadth_conditions.1 ((dimensional_invariance line solid claim).1.mpr breadth_conditions.2.2)
  · exact fun claim => depth_conditions.1 ((dimensional_invariance surface solid claim).2.mpr depth_conditions.2)

/-- DM XL.7 §§8–12. A surface capable of enclosing a body already has its dimensions. Actually enclosing
    the body requires the two to stand in a particular spatial relation. Suárez therefore finds no
    additional kind of quantity in being a place. -/
theorem dm_40_7_place_as_surface {Surface : Type u}
    (surfaceAsPlace capableOfEnclosing actuallyEncloses newExtension furtherKindOfQuantity : Surface → Prop)
    (p : Surface)
    (two_senses_of_place : surfaceAsPlace p → capableOfEnclosing p ∨ actuallyEncloses p)
    (enclosure_capacity : capableOfEnclosing p → ¬ newExtension p)
    (actual_enclosure : actuallyEncloses p → ¬ newExtension p)
    (novelty_requires_extension : furtherKindOfQuantity p → newExtension p)
    : surfaceAsPlace p → ¬ furtherKindOfQuantity p := by
  classical
  aesop

/-- DM XL.8 §§3–8, 11–16. Motion can have a magnitude because the moving body is extended or because the
    change proceeds through successive stages. Neither explanation introduces another spatial dimension.
    In Suárez’s account a spirit can change position successively without itself having bodily
    extension. -/
theorem dm_40_8_motion_derivative_quantity {Change : Type u}
    (extentOfChange fromMovingSubject fromSuccessiveStages extentIsDerivative independentKindOfQuantity :
        Change → Prop)
    (e : Change)
    (sources_of_extent : extentOfChange e → fromMovingSubject e ∨ fromSuccessiveStages e)
    (inherited_from_body : fromMovingSubject e → extentIsDerivative e)
    (inherited_from_succession : fromSuccessiveStages e → extentIsDerivative e)
    (independence_requirement : independentKindOfQuantity e → ¬ extentIsDerivative e)
    : extentOfChange e → ¬ independentKindOfQuantity e := by
  classical
  aesop

/-- DM XL.9 §§6–12. Continuous time inherits its divisibility from change. Its parts can be counted, and
    an act of counting yields a determinate number. This explains the attribution of both continuity and
    number to time within the existing kinds of quantity. -/
theorem dm_40_9_time_adds_no_quantity {Duration : Type u}
    (continuousTime inheritsDivisibility hasCountableParts independentKindOfMagnitude intrinsicallyDiscrete
        durationOfMotion enumerated measuresSuccession : Duration → Prop)
    (t : Duration)
    (temporal_divisibility : continuousTime t → inheritsDivisibility t ∧ hasCountableParts t)
    (borrowed_continuity : inheritsDivisibility t → ¬ independentKindOfMagnitude t)
    (countability_discrete_distinction : hasCountableParts t → ¬ intrinsicallyDiscrete t)
    (time_of_change : continuousTime t → durationOfMotion t)
    (enumeration_measures : durationOfMotion t ∧ enumerated t → measuresSuccession t)
    : (continuousTime t → ¬ independentKindOfMagnitude t ∧ ¬ intrinsicallyDiscrete t) ∧ (continuousTime t ∧
        enumerated t → measuresSuccession t) := by
  classical
  aesop

end Suarez.Accidents
