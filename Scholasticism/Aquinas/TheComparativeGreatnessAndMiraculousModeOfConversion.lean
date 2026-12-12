import Scholasticism.Aquinas.TheInstantOfJustificationAndTheOrderOfItsFourElements

namespace Aquinas.TheComparativeGreatnessAndMiraculousModeOfConversion

/-- I-II.113.9, arg. 1. The first objection measures the two works by the absolute greatness of their gifts. -/
theorem a_comparison_confined_to_the_gift_received_places_glorification_above_wayfaring_justification
    {W G : Type}
    (justification glorification : W)
    (resultOf : W → G)
    (greaterGift : G → G → Prop)
    (greaterWork : W → W → Prop)
    (gifts : greaterGift (resultOf glorification) (resultOf justification))
    (measure : ∀ x y, greaterGift (resultOf x) (resultOf y) → greaterWork x y) :
    greaterWork glorification justification := measure glorification justification gifts

/-- I-II.113.9, arg. 2. The objection contrasts the good of the whole cosmos with the good of one person and applies a common scale. -/
theorem priority_of_a_universal_good_would_rank_creation_above_justification_if_the_comparison_crossed_every_kind_of_good
    {W : Type}
    (creation conversion : W)
    (commonGood personalGood : W → Prop)
    (greater : W → W → Prop)
    (scope : commonGood creation ∧ personalGood conversion)
    (unrestricted : ∀ x y, commonGood x → personalGood y → greater x y) :
    greater creation conversion := unrestricted creation conversion scope.1 scope.2

/-- I-II.113.9, ad 2. Aquinas restricts the political comparison to goods in the same genus. He ranks the good of grace in one person above the universe’s purely natural good on his theological premise. -/
theorem the_rule_for_whole_and_part_within_a_genus_does_not_decide_a_comparison_across_grace_and_nature
    {G : Type}
    (graceOfOne naturalWhole : G)
    (grace natural : G → Prop)
    (higher : G → G → Prop)
    (goods : grace graceOfOne ∧ natural naturalWhole)
    (kinds : ∀ g, grace g → ¬ natural g)
    (scale : ∀ x y, grace x → natural y → higher x y) :
    higher graceOfOne naturalWhole ∧ graceOfOne ≠ naturalWhole := ⟨scale graceOfOne naturalWhole goods.1 goods.2,fun eq => kinds naturalWhole (eq ▸ goods.1) goods.2⟩

/-- I-II.113.9, arg. 3. The objection accurately distinguishes making from nothing and transforming an existing person with voluntary cooperation. -/
theorem creation_and_justification_receive_different_rankings_if_the_measure_is_independence_from_existing_matter_and_its_cooperation
    {W : Type}
    (creation conversion : W)
    (fromNothing cooperative : W → Prop)
    (greaterInMode : W → W → Prop)
    (modes : fromNothing creation ∧ cooperative conversion)
    (comparison : ∀ x y, fromNothing x → cooperative y → greaterInMode x y) :
    greaterInMode creation conversion := comparison creation conversion modes.1 modes.2

/-- I-II.113.9, ad 3. Aquinas grants the conclusion under the measure actually used. It leaves room for the opposite ranking under another measure. -/
theorem the_primacy_of_creation_in_its_manner_of_operation_does_not_entail_its_primacy_in_the_value_of_the_good_attained
    {W : Type}
    (creation conversion : W)
    (greaterInMode greaterInGood : W → W → Prop)
    (mode : greaterInMode creation conversion)
    (effect : greaterInGood conversion creation)
    (directional : ∀ x y, greaterInGood x y → ¬ greaterInGood y x) :
    greaterInMode creation conversion ∧ ¬ (∀ x y, greaterInMode x y → greaterInGood x y) := ⟨mode,fun all => directional conversion creation effect (all creation conversion mode)⟩

/-- I-II.113.9, s. c.. Alongside Psalm 144 and the collect, the counterauthority invokes Augustine on John 14. His explicit contrast is between what passes and the abiding salvation of the predestined. -/
theorem augustines_comparison_of_a_passing_cosmos_with_an_abiding_salvation_gives_the_criterion_of_greatness_in_the_effect
    {W : Type}
    (salvation world : W)
    (abides passes : W → Prop)
    (greaterInGood : W → W → Prop)
    (texts : abides salvation ∧ passes world)
    (measure : ∀ x y, abides x → passes y → greaterInGood x y) :
    greaterInGood salvation world := measure salvation world texts.1 texts.2

/-- I-II.113.9, co.. Glory surpasses wayfaring grace as gift. Given the distance between the prior desert of an offender and the gift, the comparison of mercy runs the other way. -/
theorem the_larger_absolute_gift_and_the_greater_manifestation_of_mercy_can_fall_on_opposite_sides_of_the_same_comparison
    {G : Type}
    (justification glorification : G)
    (greaterAbsolutely exceedsDesert greaterMercy : G → G → Prop)
    (absolute : greaterAbsolutely glorification justification)
    (relative : exceedsDesert justification glorification)
    (mercy : ∀ x y, exceedsDesert x y → greaterMercy x y)
    (asymmetric : ∀ x y, greaterAbsolutely x y → ¬ greaterAbsolutely y x) :
    (greaterAbsolutely glorification justification ∧ greaterMercy justification glorification) ∧ ¬ (∀ x y, greaterMercy x y → greaterAbsolutely x y) := by
  have relativeMercy := Aquinas.MoralJustification.the_measure_of_mercy_depends_on_the_gift_relative_to_the_recipient exceedsDesert greaterMercy justification glorification relative mercy
  exact ⟨⟨absolute,relativeMercy⟩,fun all => asymmetric glorification justification absolute (all justification glorification relativeMercy)⟩

/-- I-II.113.10, arg. 1. The objection supposes that greater worth of an effect suffices to inherit the miraculous character of a lesser effect. -/
theorem an_ordering_of_all_wonders_by_their_good_effect_would_transfer_miraculousness_to_justification
    {W : Type}
    (justification wonder : W)
    (miracle : W → Prop)
    (greaterGood : W → W → Prop)
    (witness : miracle wonder)
    (value : greaterGood justification wonder)
    (transfer : ∀ x y, greaterGood x y → miracle y → miracle x) :
    miracle justification := transfer justification wonder value witness

/-- I-II.113.10, ad 1. The recurrence or rarity of a type of effect and the worth of what is produced supply independent criteria. -/
theorem a_lesser_good_can_be_more_extraordinary_in_its_manner_of_production
    {W : Type}
    (conversion bodilyWonder : W)
    (greaterGood : W → W → Prop)
    (unusual : W → Prop)
    (value : greaterGood conversion bodilyWonder)
    (how : unusual bodilyWonder ∧ ¬ unusual conversion) :
    greaterGood conversion bodilyWonder ∧ ¬ (∀ x y, greaterGood x y → unusual y → unusual x) := ⟨value,fun all => how.2 (all conversion bodilyWonder value how.1)⟩

/-- I-II.113.10, arg. 2. The objection uses an analogy between the will and natural inclinations. It adds a universal rule about the contrary movement. -/
theorem treating_every_change_against_a_present_inclination_as_a_miracle_would_include_the_conversion_of_an_evil_will
    {W : Type}
    (conversion : W)
    (againstInclination miracle : W → Prop)
    (formerDirection : againstInclination conversion)
    (unrestricted : ∀ w, againstInclination w → miracle w) :
    miracle conversion := unrestricted conversion formerDirection

/-- I-II.113.10, ad 2. Aquinas asks whether the result lies outside the order of an appropriate cause. An ordinary heating gives the contrary-to-inclination condition without the extraordinary cause. -/
theorem heating_water_tests_the_rule_that_any_departure_from_an_inclination_is_miraculous
    {W : Type}
    (heating : W)
    (againstInclination withinCausalOrder unusual : W → Prop)
    (witness : againstInclination heating ∧ withinCausalOrder heating)
    (standard : ∀ w, unusual w → ¬ withinCausalOrder w) :
    ¬ unusual heating ∧ ¬ (∀ w, againstInclination w → unusual w) := by
  have n : ¬ unusual heating := fun h => standard heating h witness.2
  exact ⟨n,fun all => n (all heating witness.1)⟩

/-- I-II.113.10, arg. 3. The objection moves from a case of extraordinary learning to an attribution about the acquisition of justice. -/
theorem the_analogy_with_sudden_wisdom_without_study_requires_the_two_gifts_to_have_the_same_customary_means
    {G : Type}
    (wisdom justice : G)
    (givenWithoutStudy miraculous : G → Prop)
    (cases : givenWithoutStudy wisdom ∧ givenWithoutStudy justice)
    (analogy : ∀ g h, givenWithoutStudy g → givenWithoutStudy h → miraculous g → miraculous h)
    (wisdomCase : miraculous wisdom) :
    miraculous justice := analogy wisdom justice cases.1 cases.2 wisdomCase

/-- I-II.113.10, ad 3. Aquinas distinguishes what ordinarily comes through human study and what by its nature comes from God’s operation. -/
theorem bypassing_study_is_exceptional_for_learning_but_the_same_absence_of_study_need_not_bypass_the_proper_cause_of_grace
    {G : Type}
    (wisdom grace : G)
    (ordinaryStudy withoutStudy bypassed : G → Prop)
    (modes : ordinaryStudy wisdom ∧ ¬ ordinaryStudy grace)
    (witness : withoutStudy wisdom ∧ withoutStudy grace)
    (rule : ∀ g, bypassed g ↔ ordinaryStudy g ∧ withoutStudy g) :
    (bypassed wisdom ∧ ¬ bypassed grace) ∧ ¬ (∀ g, withoutStudy g → bypassed g) := by
  have w := (rule wisdom).2 ⟨modes.1,witness.1⟩
  have n : ¬ bypassed grace := fun h => modes.2 ((rule grace).1 h).1
  exact ⟨⟨w,n⟩,fun all => n (all grace witness.2)⟩

/-- I-II.113.10, s. c.. The cited argument concerns the human soul’s receptivity. Possession is attributed to grace. Receptivity cannot itself supply possession. -/
theorem augustines_distinction_of_the_natural_capacity_for_faith_from_its_actual_presence_preserves_both_capacity_and_gift
    {P : Type}
    (believer unbeliever : P)
    (capable believes received : P → Prop)
    (human : ∀ p, capable p)
    (diversity : believes believer ∧ ¬ believes unbeliever)
    (gift : ∀ p, believes p → received p) :
    (capable believer ∧ received believer) ∧ ¬ (∀ p, capable p → believes p) := ⟨⟨human believer,gift believer diversity.1⟩,fun all => diversity.2 (all unbeliever (human unbeliever))⟩

/-- I-II.113.10, co.. Three comparisons concern the sole divine cause, the receptive capacity of the soul as image, and departure from the usual course. Only the last sets Paul’s conversion apart from the ordinary case. -/
theorem pauls_sudden_conversion_and_an_ordinary_conversion_share_the_divine_cause_while_differing_in_the_way_perfection_arrives
    {P : Type}
    (paul ordinary : P)
    (divinelyMoved capable extraordinary miraculousMode : P → Prop)
    (cause : divinelyMoved paul ∧ divinelyMoved ordinary)
    (reception : capable paul ∧ capable ordinary)
    (modes : extraordinary paul ∧ ¬ extraordinary ordinary)
    (marvel : ∀ p, extraordinary p → miraculousMode p) :
    (capable paul ∧ capable ordinary) ∧ miraculousMode paul ∧ ¬ (∀ p, divinelyMoved p → extraordinary p) := ⟨reception,Aquinas.MoralJustification.divine_agency_alone_does_not_make_every_conversion_an_extraordinary_miracle divinelyMoved extraordinary miraculousMode paul ordinary cause modes marvel⟩

end Aquinas.TheComparativeGreatnessAndMiraculousModeOfConversion
