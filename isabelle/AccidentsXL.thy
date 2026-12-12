theory AccidentsXL
  imports Main
begin

text \<open>DM XL.1, paragraphs 5–6, 12–16. A continuous magnitude has parts that could be separated and
    counted. Prior to separation adjacent parts share a boundary. With already distinct objects,
    counting divides the collection by selecting its members. These are two different grounds for
    divisibility.\<close>
lemma dm_40_1_divisibility_of_magnitude:
  fixes magnitude potentialParts divisible discreteMultitude separateUnits countable divisibleByDesignation
        physicalMagnitude hasPartsThatCouldBeSeparate divisibleBySelection partsOnlyImplicit :: "'a \<Rightarrow> bool"
    and sharesBoundary :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and body left right number q :: "'a"
  assumes contiguous_parts: "magnitude body \<longrightarrow> sharesBoundary left right \<and> potentialParts body"
    and parts_allow_division: "potentialParts body \<longrightarrow> divisible body"
    and units_are_distinct: "discreteMultitude number \<longrightarrow> separateUnits number \<and> countable number"
    and counting_partitions: "countable number \<longrightarrow> divisibleByDesignation number"
    and quantity_criterion: "physicalMagnitude q \<longleftrightarrow> hasPartsThatCouldBeSeparate q \<and> divisibleBySelection q"
    and merely_virtual_parts: "partsOnlyImplicit q \<longrightarrow> \<not> hasPartsThatCouldBeSeparate q"
  shows "((magnitude body \<longrightarrow> divisible body \<and> sharesBoundary left right) \<and> (discreteMultitude number \<longrightarrow>
        separateUnits number \<and> divisibleByDesignation number)) \<and> (partsOnlyImplicit q \<longrightarrow> \<not> physicalMagnitude
        q)"
  using assms by blast

text \<open>DM XL.2, paragraphs 7–8, 14, 19. Suárez takes the Eucharist as a case in which the bread
    ceases to exist and its particular quantity persists. Identical items could not differ in
    persistence, and a dependent mode could not outlast the thing it modifies. He extends the argument
    to independently preservable qualities and distinguishes having dimensions from currently occupying
    an extended region.\<close>
lemma dm_40_2_quantity_survives_substance:
  fixes persistsAfterConversion separableQuality quantityInSacrament remainsQuantity occupiesExtendedRegion
        :: "'a \<Rightarrow> bool"
    and dependentModeOf retainsOwnQuantityWithoutQuality :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and quantity bread quality q :: "'a"
  assumes quantity_persists: "persistsAfterConversion quantity"
    and bread_ceases: "\<not> persistsAfterConversion bread"
    and modes_require_bearers: "dependentModeOf quantity bread \<longrightarrow> (persistsAfterConversion quantity \<longrightarrow>
        persistsAfterConversion bread)"
    and separability_implies_distinction: "retainsOwnQuantityWithoutQuality quantity quality \<longrightarrow> (quantity \<noteq>
        quality)"
    and quality_can_be_removed: "separableQuality quality \<longrightarrow> retainsOwnQuantityWithoutQuality quantity quality"
    and exceptional_spatial_presence: "quantityInSacrament q \<longrightarrow> remainsQuantity q \<and> \<not> occupiesExtendedRegion q"
  shows "((quantity \<noteq> bread) \<and> \<not> dependentModeOf quantity bread) \<and> ((separableQuality quality \<longrightarrow> (quantity \<noteq>
        quality)) \<and> (quantityInSacrament q \<longrightarrow> remainsQuantity q \<and> \<not> occupiesExtendedRegion q))"
  using assms by blast

text \<open>DM XL.3, paragraphs 9–13. A length is measurable because it has extension. Using that length
    as a standard requires someone to select it and compare something with it. The selection changes
    what the length is used for while leaving its extension intact.\<close>
lemma dm_40_3_measurement_as_attribute:
  fixes actuallyUsedToMeasure comparisonDependentRole essentialToBeingExtended extended measurable
        usedAsStandard chosen suitableAsStandard presupposesExtension constitutesExtension :: "'magnitude \<Rightarrow>
        bool"
    and q :: "'magnitude"
  assumes actual_comparison: "actuallyUsedToMeasure q \<longrightarrow> comparisonDependentRole q"
    and relational_status: "comparisonDependentRole q \<longrightarrow> \<not> essentialToBeingExtended q"
    and extension_allows_measurement: "extended q \<longrightarrow> measurable q"
    and adoption_required: "usedAsStandard q \<longrightarrow> chosen q"
    and extension_presupposed: "suitableAsStandard q \<longrightarrow> presupposesExtension q"
    and no_self_presupposition: "constitutesExtension q \<longrightarrow> \<not> presupposesExtension q"
  shows "((actuallyUsedToMeasure q \<longrightarrow> \<not> essentialToBeingExtended q) \<and> (extended q \<and> \<not> chosen q \<longrightarrow> measurable q
        \<and> \<not> usedAsStandard q)) \<and> (suitableAsStandard q \<longrightarrow> \<not> constitutesExtension q)"
  using assms by blast

text \<open>DM XL.4, paragraphs 7–17, 25–28. A body’s parts are already distinct. What quantity explains
    is their capacity to occupy different places. Suárez allows that supernatural intervention could
    suspend their spatial spread while leaving that capacity intact. The capacity also explains the
    body’s physical divisibility.\<close>
lemma dm_40_4_aptitudinal_extension:
  fixes hasQuantity canOccupyDistinctPlaces spatiallySpread spreadIsNecessary hasMaterialParts
        hasNumericallyDistinctParts bearsQuantitativeExtension hasCapacityForDistinctLocations
        physicalDivisibility :: "'a \<Rightarrow> bool"
    and body m :: "'a"
  assumes quantity_gives_capacity: "hasQuantity body \<longrightarrow> canOccupyDistinctPlaces body"
    and extended_body: "hasQuantity body"
    and spatial_separation_suspended: "\<not> spatiallySpread body"
    and necessity_test: "spreadIsNecessary body \<longrightarrow> (canOccupyDistinctPlaces body \<longrightarrow> spatiallySpread body)"
    and material_parts_are_distinct: "hasMaterialParts m \<longrightarrow> hasNumericallyDistinctParts m"
    and capacity_for_distinct_places: "bearsQuantitativeExtension m \<longleftrightarrow> hasCapacityForDistinctLocations m"
    and divisibility_requires_capacity: "physicalDivisibility m \<longrightarrow> hasCapacityForDistinctLocations m"
  shows "(canOccupyDistinctPlaces body \<and> \<not> spreadIsNecessary body) \<and> ((hasMaterialParts m \<longrightarrow>
        hasNumericallyDistinctParts m) \<and> (physicalDivisibility m \<longrightarrow> bearsQuantitativeExtension m))"
  using assms by blast

text \<open>DM XL.5, paragraphs 28–36, 40–48. Suárez favors a view on which a finite magnitude has
    actual boundaries, both at its ends and where adjacent parts meet. A shared boundary belongs equally
    to either side and cannot be identical to both distinct parts. The continuum requires boundaries and
    extended parts to have the structure it has.\<close>
lemma dm_40_5_boundary_distinct_from_parts:
  fixes finiteContinuousMagnitude extendedFromParts needsBoundary hasJoinedParts indivisibleLimit
        consistsSolelyOfBoundaries :: "'a \<Rightarrow> bool"
    and terminates joinsAdjacentParts :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and m left right :: "'a"
  assumes finite_magnitude: "finiteContinuousMagnitude m"
    and structure_of_magnitude: "finiteContinuousMagnitude m \<longrightarrow> extendedFromParts m \<and> needsBoundary m \<and>
        hasJoinedParts m"
    and terminal_boundary: "needsBoundary m \<longrightarrow> (\<exists>t. indivisibleLimit t \<and> terminates t m)"
    and internal_boundary: "hasJoinedParts m \<longrightarrow> (\<exists>t. indivisibleLimit t \<and> joinsAdjacentParts t m)"
    and extension_requires_parts: "extendedFromParts m \<longrightarrow> \<not> consistsSolelyOfBoundaries m"
    and distinct_parts: "(left \<noteq> right)"
    and symmetry_of_boundary: "\<forall>t. joinsAdjacentParts t m \<longrightarrow> ((t = left) \<longleftrightarrow> (t = right))"
  shows "(\<exists>t. indivisibleLimit t \<and> terminates t m) \<and> (\<exists>t. indivisibleLimit t \<and> joinsAdjacentParts t m \<and> (t \<noteq>
        left) \<and> (t \<noteq> right)) \<and> \<not> consistsSolelyOfBoundaries m"
  using assms by blast

text \<open>DM XL.6, paragraphs 1, 5–6, 9–11. A line, a surface and a solid are different kinds of
    continuous magnitude. A line extends lengthwise, a surface has breadth as well, and a solid also has
    depth. A point bounds a line but has no extension of its own. The dimensional differences concern
    the manner in which an item extends.\<close>
lemma dm_40_6_dimensional_species:
  fixes hasBreadth hasDepth extendedMagnitude continuousQuantity :: "'a \<Rightarrow> bool"
    and sameSpecies :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and line surface solid tip :: "'a"
  assumes dimensional_invariance: "\<forall>a b. sameSpecies a b \<longrightarrow> (hasBreadth a \<longleftrightarrow> hasBreadth b) \<and> (hasDepth a \<longleftrightarrow>
        hasDepth b)"
    and breadth_conditions: "\<not> hasBreadth line \<and> hasBreadth surface \<and> hasBreadth solid"
    and depth_conditions: "\<not> hasDepth surface \<and> hasDepth solid"
    and extended_examples: "extendedMagnitude line \<and> extendedMagnitude surface \<and> extendedMagnitude solid"
    and quantity_criterion: "\<forall>z. continuousQuantity z \<longleftrightarrow> extendedMagnitude z"
    and point_has_no_extension: "\<not> extendedMagnitude tip"
  shows "(continuousQuantity line \<and> continuousQuantity surface \<and> continuousQuantity solid \<and> \<not>
        continuousQuantity tip) \<and> \<not> sameSpecies line surface \<and> \<not> sameSpecies line solid \<and> \<not> sameSpecies
        surface solid"
  using assms by blast

text \<open>DM XL.7, paragraphs 8–12. A surface capable of enclosing a body already has its dimensions.
    Actually enclosing the body requires the two to stand in a particular spatial relation. Suárez
    therefore finds no additional kind of quantity in being a place.\<close>
lemma dm_40_7_place_as_surface:
  fixes surfaceAsPlace capableOfEnclosing actuallyEncloses newExtension furtherKindOfQuantity :: "'surface \<Rightarrow>
        bool"
    and p :: "'surface"
  assumes two_senses_of_place: "surfaceAsPlace p \<longrightarrow> capableOfEnclosing p \<or> actuallyEncloses p"
    and enclosure_capacity: "capableOfEnclosing p \<longrightarrow> \<not> newExtension p"
    and actual_enclosure: "actuallyEncloses p \<longrightarrow> \<not> newExtension p"
    and novelty_requires_extension: "furtherKindOfQuantity p \<longrightarrow> newExtension p"
  shows "surfaceAsPlace p \<longrightarrow> \<not> furtherKindOfQuantity p"
  using assms by blast

text \<open>DM XL.8, paragraphs 3–8, 11–16. Motion can have a magnitude because the moving body is
    extended or because the change proceeds through successive stages. Neither explanation introduces
    another spatial dimension. In Suárez’s account a spirit can change position successively without
    itself having bodily extension.\<close>
lemma dm_40_8_motion_derivative_quantity:
  fixes extentOfChange fromMovingSubject fromSuccessiveStages extentIsDerivative independentKindOfQuantity ::
        "'change \<Rightarrow> bool"
    and e :: "'change"
  assumes sources_of_extent: "extentOfChange e \<longrightarrow> fromMovingSubject e \<or> fromSuccessiveStages e"
    and inherited_from_body: "fromMovingSubject e \<longrightarrow> extentIsDerivative e"
    and inherited_from_succession: "fromSuccessiveStages e \<longrightarrow> extentIsDerivative e"
    and independence_requirement: "independentKindOfQuantity e \<longrightarrow> \<not> extentIsDerivative e"
  shows "extentOfChange e \<longrightarrow> \<not> independentKindOfQuantity e"
  using assms by blast

text \<open>DM XL.9, paragraphs 6–12. Continuous time inherits its divisibility from change. Its parts
    can be counted, and an act of counting yields a determinate number. This explains the attribution of
    both continuity and number to time within the existing kinds of quantity.\<close>
lemma dm_40_9_time_adds_no_quantity:
  fixes continuousTime inheritsDivisibility hasCountableParts independentKindOfMagnitude
        intrinsicallyDiscrete durationOfMotion enumerated measuresSuccession :: "'duration \<Rightarrow> bool"
    and t :: "'duration"
  assumes temporal_divisibility: "continuousTime t \<longrightarrow> inheritsDivisibility t \<and> hasCountableParts t"
    and borrowed_continuity: "inheritsDivisibility t \<longrightarrow> \<not> independentKindOfMagnitude t"
    and countability_discrete_distinction: "hasCountableParts t \<longrightarrow> \<not> intrinsicallyDiscrete t"
    and time_of_change: "continuousTime t \<longrightarrow> durationOfMotion t"
    and enumeration_measures: "durationOfMotion t \<and> enumerated t \<longrightarrow> measuresSuccession t"
  shows "(continuousTime t \<longrightarrow> \<not> independentKindOfMagnitude t \<and> \<not> intrinsicallyDiscrete t) \<and> (continuousTime t
        \<and> enumerated t \<longrightarrow> measuresSuccession t)"
  using assms by blast

end
