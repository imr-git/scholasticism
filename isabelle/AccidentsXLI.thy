theory AccidentsXLI
  imports Main
begin

text \<open>DM XLI.1, paragraphs 9–17, 20. When two objects coexist, counting them yields one answer
    about the pair. Suárez takes the unity of the count to come from considering precisely those objects
    together. Counting introduces no further entity alongside them.\<close>
lemma dm_41_1_unity_of_number:
  fixes coexistingUnits additionalConcreteEntity hasDefiniteCardinality consideredAsOneCollection ::
        "'collection \<Rightarrow> bool"
    and n :: "'collection"
  assumes coexisting_units: "coexistingUnits n \<longrightarrow> \<not> additionalConcreteEntity n"
    and counting_unifies: "hasDefiniteCardinality n \<longrightarrow> consideredAsOneCollection n"
    and determinate_collection: "coexistingUnits n \<and> hasDefiniteCardinality n"
  shows "consideredAsOneCollection n \<and> \<not> additionalConcreteEntity n"
  using assms by blast

text \<open>DM XLI.2, paragraphs 5–6. Angels can be counted because one angel is distinct from another.
    Suárez restricts the metaphysical category of discrete quantity to collections of spatially extended
    units. Numerical predication therefore applies more widely than that category.\<close>
lemma dm_41_2_countable_spirits:
  fixes collectionOfSpirits countable hasExtendedMembers discreteBodilyQuantity :: "'collection \<Rightarrow> bool"
    and multitude :: "'collection"
  assumes countability_of_spirits: "collectionOfSpirits multitude \<longrightarrow> countable multitude \<and> \<not>
        hasExtendedMembers multitude"
    and extension_requirement: "discreteBodilyQuantity multitude \<longrightarrow> hasExtendedMembers multitude"
  shows "collectionOfSpirits multitude \<longrightarrow> countable multitude \<and> \<not> discreteBodilyQuantity multitude"
  using assms by blast

text \<open>DM XLI.3, paragraphs 1–3. One can ask how many syllables were spoken and how long the
    utterance took. These questions concern the number of syllables and their temporal succession.
    Linguistic order gives no reason to add another kind of quantity.\<close>
lemma dm_41_3_counting_syllables:
  fixes speech successivelyCounted measuredByDurationAndCount independentKindOfQuantity :: "'utterance \<Rightarrow> bool"
    and s :: "'utterance"
  assumes sequence_of_syllables: "speech s \<longrightarrow> successivelyCounted s \<and> measuredByDurationAndCount s"
    and independent_quantity_test: "independentKindOfQuantity s \<longrightarrow> \<not> measuredByDurationAndCount s"
  shows "speech s \<longrightarrow> successivelyCounted s \<and> \<not> independentKindOfQuantity s"
  using assms by blast

text \<open>DM XLI.4, paragraphs 4–6, 9–14. Lengths of different sizes belong to the same dimensional
    kind. A count of two and a count of three differ precisely in how many units are taken together.
    Suárez uses this difference to distinguish continuous magnitude from discrete number.\<close>
lemma dm_41_4_coordination_of_quantities:
  fixes quantity continuous discrete line surface body determinedByUnitCount :: "'a \<Rightarrow> bool"
    and differentLengthsOnly sameDimension sameContinuousSpecies differentUnitCounts sameNumericSpecies ::
        "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and q a b c d :: "'a"
  assumes division_of_quantity: "quantity q \<longrightarrow> continuous q \<or> discrete q"
    and dimensions_of_magnitude: "continuous q \<longrightarrow> line q \<or> surface q \<or> body q"
    and count_fixes_number: "discrete q \<longrightarrow> determinedByUnitCount q"
    and length_preserves_dimension: "differentLengthsOnly a b \<longrightarrow> sameDimension a b"
    and dimension_fixes_kind: "sameDimension a b \<longrightarrow> sameContinuousSpecies a b"
    and unequal_unit_counts: "differentUnitCounts c d \<longrightarrow> \<not> sameNumericSpecies c d"
  shows "(quantity q \<longrightarrow> (line q \<or> surface q \<or> body q) \<or> determinedByUnitCount q) \<and> ((differentLengthsOnly a b
        \<longrightarrow> sameContinuousSpecies a b) \<and> (differentUnitCounts c d \<longrightarrow> \<not> sameNumericSpecies c d))"
  using assms by blast

text \<open>DM XLI.5, paragraphs 2–7, 10–14. A magnitude has a size even if there is nothing else
    present to compare it with. Actual equality and inequality each require a second quantity. Greater
    and lesser lengths differ in extent. Differences in length do not make one quantity a contrary that
    expels another from its bearer.\<close>
lemma dm_41_5_equality_needs_comparator:
  fixes quantity canBeCompared hasDegreesOfIntensity actualComparison availableOtherQuantity :: "'a \<Rightarrow> bool"
    and strictContraries mutuallyDisplace differentKinds quantitativeForms :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and q a b :: "'a"
  assumes extent_and_comparability: "quantity q \<longrightarrow> canBeCompared q \<and> \<not> hasDegreesOfIntensity q"
    and comparison_requires_counterpart: "actualComparison q \<longrightarrow> availableOtherQuantity q"
    and no_counterpart: "\<not> availableOtherQuantity q"
    and contrary_conditions: "strictContraries a b \<longrightarrow> mutuallyDisplace a b \<and> differentKinds a b"
    and distinct_sizes_coexist: "quantitativeForms a b \<and> differentKinds a b \<longrightarrow> \<not> mutuallyDisplace a b"
  shows "(quantity q \<longrightarrow> canBeCompared q \<and> \<not> hasDegreesOfIntensity q \<and> \<not> actualComparison q) \<and>
        (quantitativeForms a b \<longrightarrow> \<not> strictContraries a b)"
  using assms by blast

end
