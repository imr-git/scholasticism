import Scholasticism.Aquinas.TheAttractivenessOfAnEndAndGregorysKindsOfConsequentDisorderDisputed

namespace Aquinas.SobrietyOfJudgmentAndTheObjectThatCanImpedeTheExerciseOfReasonDisputed

/-- II-II.149.1, arg. 1. The objection cites Romans 12 on measured judgment. A measured intellectual act supplies the same kind of counterexample to an unrestricted equation of a generic name and specific matter as in the earlier account of temperance. -/
theorem pauls_use_of_sobriety_for_judgment_establishes_a_general_use_beyond_beverages
    {A : Type}
    (measured concernsIntoxicants strictSobriety : A → Prop)
    (judgment : A)
    (paul : measured judgment)
    (difference : ¬ concernsIntoxicants judgment)
    (matter : ∀ a, strictSobriety a → concernsIntoxicants a) :
    ∃ a, measured a ∧ ¬ strictSobriety a := Aquinas.TemperanceAndMeasure.moderation_in_general_outreaches_temperance_in_its_strict_matter measured strictSobriety concernsIntoxicants judgment paul difference matter

/-- II-II.149.1, arg. 2. The objection identifies sobriety in Wisdom 8 with temperance among the cardinal virtues. If the name there covers the broader virtue, an instance of moderation of food falls under that use although it does not concern an intoxicating drink. -/
theorem wisdom_eights_cardinal_list_can_use_sobriety_for_temperance_generally
    {A : Type}
    (underTemperance calledSober concernsDrink : A → Prop)
    (foodChoice : A)
    (matter : underTemperance foodChoice ∧ ¬ concernsDrink foodChoice)
    (wisdom : ∀ a, underTemperance a → calledSober a) :
    ∃ a, calledSober a ∧ ¬ concernsDrink a := ⟨foodChoice,wisdom foodChoice matter.1,matter.2⟩

/-- II-II.149.1, arg. 3. The objection brings Titus 2 and 1 Timothy 2 together. The gloss considers interior conduct and the latter passage has an exterior application in dress. These cases establish the range of the general word. -/
theorem the_admonitions_to_live_and_dress_soberly_show_that_the_word_for_measure_is_used_in_many_kinds_of_conduct
    {A : Type}
    (calledSober exterior : A → Prop)
    (inward outward : A)
    (titus : calledSober inward ∧ ¬ exterior inward)
    (timothy : calledSober outward ∧ exterior outward) :
    (∃ a, calledSober a ∧ ¬ exterior a) ∧ (∃ a, calledSober a ∧ exterior a) := ⟨⟨inward,titus⟩,⟨outward,timothy⟩⟩

/-- II-II.149.1, s. c.. Aquinas reads Sirach 31 as an instance concerning wine. The narrow description depends on its potential to impair reason. The earlier argument supplies the contrast with a beverage lacking that particular property. -/
theorem sirachs_reference_to_a_measured_drink_does_not_require_every_beverage_to_be_the_proper_matter_of_special_sobriety
    {G : Type}
    (beverage canIntoxicate strictMatter : G → Prop)
    (water : G)
    (drink : beverage water)
    (limit : ¬ canIntoxicate water)
    (restriction : ∀ g, strictMatter g → canIntoxicate g) :
    ∃ g, beverage g ∧ ¬ strictMatter g := Aquinas.SobrietyAndReason.sobriety_in_its_special_sense_is_limited_by_the_drinks_capacity_to_impair beverage canIntoxicate strictMatter water drink limit restriction

/-- II-II.149.1, ad 1. The reply interprets the psalm’s overflowing cup by the appeal of contemplation. A metaphor can relate an intellectual activity and a bodily example without equating their subjects. -/
theorem the_psalms_figurative_cup_can_illuminate_sobriety_in_wisdom_without_identifying_it_as_a_material_drink
    {A : Type}
    (analogousInAttraction : A → A → Prop)
    (wisdom drink : A)
    (psalm : analogousInAttraction wisdom drink)
    (distinction : wisdom ≠ drink) :
    ¬ (∀ x y, analogousInAttraction x y → x = y) := fun h => distinction (h wisdom drink psalm)

/-- II-II.149.1, ad 2. The reply assigns the duty of preserving measure to all of temperance while reserving a particular office where intoxication impedes reason. The earlier argument on the specific impediment supplies the latter inference. -/
theorem a_common_need_for_measure_can_give_temperance_the_wider_name_while_impairment_of_reason_makes_one_matter_special
    {G : Type}
    (intoxicates impedesReason specialMeasure : G → Prop)
    (wine : G)
    (object : intoxicates wine)
    (effect : ∀ g, intoxicates g → impedesReason g)
    (standard : ∀ g, impedesReason g → specialMeasure g) :
    specialMeasure wine := Aquinas.SobrietyAndReason.an_impediment_to_reason_distinguishes_the_office_of_sobriety intoxicates impedesReason specialMeasure wine object effect standard

/-- II-II.149.1, ad 3. The reply distinguishes a property found everywhere from its particularly demanding application. An object requiring ordinary measure yet lacking the particular impediment supplies the boundary of the strict name. -/
theorem universal_need_for_measure_does_not_make_every_object_one_in_which_measure_is_distinctively_necessary
    {G : Type}
    (needsMeasure speciallyObstructs strictMatter : G → Prop)
    (neutralCase : G)
    (general : ∀ g, needsMeasure g)
    (limit : ¬ speciallyObstructs neutralCase)
    (office : ∀ g, strictMatter g → speciallyObstructs g) :
    ∃ g, needsMeasure g ∧ ¬ strictMatter g := ⟨neutralCase,general neutralCase,fun h => limit (office neutralCase h)⟩

/-- II-II.149.2, arg. 1. The objector notes the broader scope of abstinence and denies a separate virtue of food. It needs an exclusion of every additional formal ground for treating a drink separately. -/
theorem the_shared_scope_of_abstinence_over_food_and_drink_excludes_a_further_virtue_only_if_the_same_matter_cannot_receive_a_further_formal_description
    {G : Type}
    (governedGenerally governedSpecially : G → Prop)
    (drink : G)
    (common : governedGenerally drink)
    (excludes : ∀ g, governedGenerally g → ¬ governedSpecially g) :
    ¬ governedSpecially drink := excludes drink common

/-- II-II.149.2, arg. 2. The objection appeals to the need for both moist and dry nourishment in Aquinas’s natural philosophy. An instance with a further power of impairment can share the nutritional function of a different instance. -/
theorem the_common_role_of_food_and_drink_in_nutrition_leaves_their_relations_to_judgment_distinguishable
    {G : Type}
    (nourishes impedesJudgment : G → Prop)
    (food intoxicant : G)
    (common : nourishes food ∧ nourishes intoxicant)
    (different : ¬ impedesJudgment food ∧ impedesJudgment intoxicant) :
    (∃ g, nourishes g ∧ ¬ impedesJudgment g) ∧ (∃ g, nourishes g ∧ impedesJudgment g) := ⟨⟨food,common.1,different.1⟩,⟨intoxicant,common.2,different.2⟩⟩

/-- II-II.149.2, arg. 3. The objection extends the proposed distinction all the way to every food and drink. Different material kinds can share one moral criterion, supplying a counterexample to that extension. -/
theorem physical_variety_would_multiply_virtues_for_every_beverage_only_if_moral_classification_were_injective_in_physical_kind
    {G M : Type}
    (moralGround : G → M)
    (first second : G)
    (differentKinds : first ≠ second)
    (commonGround : moralGround first = moralGround second) :
    ¬ (∀ x y, moralGround x = moralGround y → x = y) := fun h => differentKinds (h first second commonGround)

theorem macrobiuss_specific_part_is_sobriety_under_the_earlier_classification_of_temperance : Aquinas.PartsOfTemperance.Part.sobriety ≠ .abstinence ∧ Aquinas.PartsOfTemperance.relation .sobriety = .species ∧ Aquinas.PartsOfTemperance.relation .abstinence = .species := by decide

/-- II-II.149.2, ad 1. The reply grants that food and drink can both draw attention into enjoyment. The special office arises from a further obstacle to the use of reason attributed to an intoxicant. Aquinas’s explanation involving vapors belongs to his historical physiology. -/
theorem common_absorption_in_pleasure_and_the_special_impediment_of_intoxication_are_distinct_grounds_for_regulating_a_drink
    {G : Type}
    (attractsAttention intoxicates impedesReason callsForSpecialMeasure : G → Prop)
    (drink : G)
    (common : attractsAttention drink)
    (specific : intoxicates drink)
    (effect : ∀ g, intoxicates g → impedesReason g)
    (office : ∀ g, impedesReason g → callsForSpecialMeasure g) :
    attractsAttention drink ∧ callsForSpecialMeasure drink := ⟨common,Aquinas.SobrietyAndReason.an_impediment_to_reason_distinguishes_the_office_of_sobriety intoxicates impedesReason callsForSpecialMeasure drink specific effect office⟩

/-- II-II.149.2, ad 2. The reply states that the virtue judges these objects insofar as they impede reason. A shared antecedent description does not require that distinct effects on judgment receive the same formal description. -/
theorem a_shared_nutritional_role_does_not_settle_a_distinction_that_is_specified_by_a_moral_impediment
    {G M : Type}
    (nutritionalClass : G → M)
    (obstacleToReason : G → M)
    (food drink : G)
    (nutrition : nutritionalClass food = nutritionalClass drink)
    (obstacle : obstacleToReason food ≠ obstacleToReason drink) :
    ¬ (∀ x y, nutritionalClass x = nutritionalClass y → obstacleToReason x = obstacleToReason y) := fun h => obstacle (h food drink nutrition)

/-- II-II.149.2, ad 3. The reply holds the particular impediment constant over distinct drinks. Composition with the classification by formal impediment then yields the same virtue without requiring distinct virtues for each variety. -/
theorem different_beverages_with_the_same_relevant_impediment_have_the_same_moral_class_by_that_ground
    {G M V : Type}
    (impediment : G → M)
    (governingVirtue : M → V)
    (first second : G)
    (common : impediment first = impediment second) :
    governingVirtue (impediment first) = governingVirtue (impediment second) := congrArg governingVirtue common

end Aquinas.SobrietyOfJudgmentAndTheObjectThatCanImpedeTheExerciseOfReasonDisputed
