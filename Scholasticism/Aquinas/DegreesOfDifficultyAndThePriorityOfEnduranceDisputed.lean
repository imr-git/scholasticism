import Scholasticism.Aquinas.TheHabitOfFortitudeAndItsProperMatterDisputed

namespace Aquinas.DegreesOfDifficultyAndThePriorityOfEnduranceDisputed

/-- II-II.123.4, arg. 1. The objector cites Augustine’s descriptions in On the Morals of the Church and On Music. A nonmortal adversity is included if love endures every adversity for the beloved, a premise about the broad reach of endurance. -/
theorem augustines_description_of_love_enduring_every_adversity_applies_beyond_the_case_of_mortal_danger
    {D : Type}
    (adverse mortal enduredForBeloved : D → Prop)
    (lesser : D)
    (lesserCase : adverse lesser ∧ ¬ mortal lesser)
    (augustine : ∀ d, adverse d → enduredForBeloved d) :
    ∃ d, enduredForBeloved d ∧ ¬ mortal d := ⟨lesser,augustine lesser lesserCase.1,lesserCase.2⟩

/-- II-II.123.4, arg. 2. The objector supposes every passion has a virtue that moderates it and that no other virtue governs a given lesser fear. Those two premises suffice to assign the fear to fortitude. The reply challenges the exclusivity premise. -/
theorem if_no_other_virtue_moderates_a_particular_fear_the_general_requirement_of_a_mean_assigns_it_to_fortitude
    {V F : Type}
    (moderates : V → F → Prop)
    (fortitude : V)
    (lesserFear : F)
    (measure : ∃ v, moderates v lesserFear)
    (exclusive : ∀ v, moderates v lesserFear → v = fortitude) :
    moderates fortitude lesserFear := by
  obtain ⟨v,h⟩ := measure
  exact exclusive v h ▸ h

/-- II-II.123.4, arg. 3. The objection moves from death as the most fearsome object to the exclusion of an extreme from virtue. That inference depends on using the same measure for magnitude of the object and departure from reasonable response. -/
theorem excluding_the_greatest_fear_from_virtue_requires_treating_an_extreme_object_as_an_extreme_response
    {D : Type}
    (extremeObject disorderedResponse fitting : D → Prop)
    (caseOfFear : D)
    (greatest : extremeObject caseOfFear)
    (transfer : ∀ d, extremeObject d → disorderedResponse d)
    (mean : ∀ d, disorderedResponse d → ¬ fitting d) :
    ¬ fitting caseOfFear := mean caseOfFear (transfer caseOfFear greatest)

/-- II-II.123.4, s. c.. Andronicus describes fortitude as steadfast under fear of death. The answer reasons that death takes away bodily life itself. Under Aquinas’s ranking of bodily goods, this supplies the greatest bodily loss against which reason’s good might need to be maintained. -/
theorem the_loss_of_all_bodily_goods_makes_mortal_danger_a_proper_test_under_andronicuss_description
    {E : Type}
    (destroysBodilyLife gravestLoss properTest : E → Prop)
    (death : E)
    (loss : destroysBodilyLife death)
    (completeness : ∀ e, destroysBodilyLife e → gravestLoss e)
    (firmness : ∀ e, gravestLoss e → properTest e) :
    properTest death := Aquinas.CourageAndReason.the_threat_of_death_falls_under_fortitudes_defense_of_rational_good destroysBodilyLife gravestLoss properTest death loss completeness firmness

/-- II-II.123.4, ad 1. Aquinas distinguishes the unqualified attribution from fortitude in a given respect. Transfer from the greater difficulty to the lesser uses the preceding argument about Ambrose. The additional witness shows why success at a lesser level alone cannot establish success at the greater. -/
theorem firmness_in_the_greatest_trials_includes_a_lesser_ability_without_the_converse_following
    {P D : Type}
    (canBear : P → D → Prop)
    (noHarderThan : D → D → Prop)
    (exemplar novice : P)
    (lesser greater : D)
    (order : noHarderThan lesser greater)
    (strongest : canBear exemplar greater)
    (transfer : ∀ a b, noHarderThan a b → canBear exemplar b → canBear exemplar a)
    (limited : canBear novice lesser ∧ ¬ canBear novice greater) :
    canBear exemplar lesser ∧ ¬ (∀ p, canBear p lesser → canBear p greater) := ⟨(Aquinas.TheHabitOfFortitudeAndItsProperMatterDisputed.ability_to_hold_firm_at_the_greater_difficulty_can_assist_under_a_lesser_one noHarderThan (canBear exemplar) lesser greater order strongest transfer).1,fun h => limited.2 (h novice limited.1)⟩

/-- II-II.123.4, ad 2. Aquinas recalls the causal analysis of fear. As a virtue orders love of a given good, it can thereby concern fear of that good’s loss. The proof instantiates the earlier causal result for the possible loss of wealth, the example he assigns to liberality. -/
theorem love_of_wealth_can_dispose_someone_to_fear_its_loss_and_thus_gives_liberality_relevant_matter
    {P G E : Type}
    (loves : P → G → Prop)
    (deprives : E → G → Prop)
    (appearsHarmful fears : P → E → Prop)
    (impending : E → Prop)
    (person : P)
    (wealth : G)
    (lossOfWealth : E)
    (attachment : loves person wealth)
    (deprivation : deprives lossOfWealth wealth)
    (impendingLoss : impending lossOfWealth)
    (appearance : ∀ p g e, loves p g → deprives e g → appearsHarmful p e)
    (threat : ∀ p e, appearsHarmful p e → impending e → fears p e) :
    fears person lossOfWealth := Aquinas.MoralFearCauses.love_disposes_agent_to_fear_loss loves deprives appearsHarmful fears impending person wealth lossOfWealth attachment deprivation impendingLoss appearance threat

/-- II-II.123.4, ad 3. The reply locates excess in relation to right reason. In an ordered illustrative scale, even in the stipulated greatest danger a response equal to the due measure exceeds it in neither direction. The scale models the comparison without assigning a number to an actual person’s courage. -/
theorem great_danger_does_not_make_a_response_excessive_when_the_response_matches_its_rational_measure
    {D : Type}
    (greatest : D → Prop)
    (danger : D)
    (actual due : Nat)
    (gravity : greatest danger)
    (agreement : actual = due) :
    greatest danger ∧ (¬ actual < due ∧ ¬ due < actual) := ⟨gravity,(Aquinas.MoralVirtueMean.agreement_with_measure actual due).mp agreement⟩

/-- II-II.123.5, arg. 1. The objection points to martyrs as praised instances of courage whose acts are not acts of public war. The inference targets the restrictive reading of the disputed expression. -/
theorem a_martyrs_constancy_poses_a_counterexample_to_restricting_courage_to_public_war
    {A : Type}
    (praisedCourage publicWar : A → Prop)
    (witness : A)
    (constancy : praisedCourage witness)
    (privateWitness : ¬ publicWar witness) :
    ¬ (∀ a, praisedCourage a → publicWar a) := fun h => privateWitness (h witness constancy)

/-- II-II.123.5, arg. 2. The objector uses Ambrose’s distinction between civil and military affairs and Cicero’s assessment of certain civic deeds. If courage tracks greatness in the comparison, the civic instance outranks the one with which it is compared. -/
theorem a_great_civic_act_can_outweigh_a_public_wartime_act_under_the_objections_comparison
    {A : Type}
    (greaterDeed greaterCourage : A → A → Prop)
    (civic publicAct : A)
    (comparison : greaterDeed civic publicAct)
    (ranking : ∀ a b, greaterDeed a b → greaterCourage a b) :
    greaterCourage civic publicAct := ranking civic publicAct comparison

/-- II-II.123.5, arg. 3. The objector grants Augustine’s account of public peace as an end, but appeals to opportunities for vice. To infer that peace lacks worth requires the additional rule that a good misused by some is unworthy in itself. -/
theorem the_inference_from_misuse_of_peace_to_its_lack_of_value_requires_a_rule_about_the_good_itself
    {G : Type}
    (sometimesMisused worthyEnd : G → Prop)
    (peace : G)
    (misuse : sometimesMisused peace)
    (disqualifies : ∀ g, sometimesMisused g → ¬ worthyEnd g) :
    ¬ worthyEnd peace := disqualifies peace misuse

/-- II-II.123.5, s. c.. The contrary attributes a paradigmatic case to Ethics III. The answer’s own example of care given to a sick friend brings out the relationship between an independently worthy end and the risk encountered in its pursuit. -/
theorem aristotles_paradigm_of_courage_leaves_room_for_faithful_service_to_a_sick_friend
    {A : Type}
    (servesFriend facesDanger forVirtuousEnd exemplifiesCourage : A → Prop)
    (care : A)
    (service : servesFriend care)
    (risk : facesDanger care)
    (friendship : ∀ a, servesFriend a → forVirtuousEnd a)
    (virtue : ∀ a, forVirtuousEnd a → facesDanger a → exemplifiesCourage a) :
    exemplifiesCourage care := Aquinas.CourageAndReason.care_for_an_ill_friend_can_exemplify_courage_outside_war servesFriend facesDanger forVirtuousEnd exemplifiesCourage care service risk friendship virtue

/-- II-II.123.5, ad 1. Aquinas calls God the highest good and reads the martyrs’ steadfastness under personal opposition by the end for which they endure. His broader sense of conflict encompasses the witness described. -/
theorem endurance_for_god_places_the_martyrs_witness_under_the_same_kind_of_moral_constancy
    {A : Type}
    (witnessForGod enduresOpposition steadfastForGood : A → Prop)
    (deed : A)
    (witness : witnessForGod deed)
    (adversity : enduresOpposition deed)
    (worth : ∀ a, witnessForGod a → enduresOpposition a → steadfastForGood a) :
    steadfastForGood deed := worth deed witness adversity

/-- II-II.123.5, ad 2. The reply allows personal opposition to occur in civil affairs. The answer’s example of a judge who adheres to a just ruling shows how the good preserved can ground fortitude in a civic act. -/
theorem a_civic_office_can_furnish_a_case_of_courage_by_steadfast_adherence_to_a_just_judgment
    {A : Type}
    (civic preservesJustice seriousOpposition courageous : A → Prop)
    (ruling : A)
    (office : civic ruling)
    (judgmentAndDanger : preservesJustice ruling ∧ seriousOpposition ruling)
    (constancy : ∀ a, preservesJustice a → seriousOpposition a → courageous a) :
    ∃ a, civic a ∧ courageous a := ⟨ruling,office,constancy ruling judgmentAndDanger.1 judgmentAndDanger.2⟩

/-- II-II.123.5, ad 3. Aquinas affirms the intrinsic goodness of peace and points both to good users and to wrongs prevented by peace. The user-level counterexample dismantles the inference from some misuse to the impossibility of good use. -/
theorem misuse_of_public_peace_by_one_person_does_not_cancel_the_good_use_made_by_another
    {P : Type}
    (misusesPeace usesPeaceWell : P → Prop)
    (first second : P)
    (misuse : misusesPeace first)
    (goodUse : usesPeaceWell second) :
    (∃ p, misusesPeace p) ∧ ¬ (∀ p, ¬ usesPeaceWell p) := ⟨⟨first,misuse⟩,fun h => h second goodUse⟩

/-- II-II.123.6, arg. 1. The objection accepts a principle ranking acts by their difficulty and treats initiative as harder than endurance. Aquinas contests the second premise. The proof isolates it in the comparison. -/
theorem giving_priority_to_the_harder_act_supports_the_objection_only_given_its_comparison_of_the_two_acts
    {A : Type}
    (harder prior : A → A → Prop)
    (initiative endurance : A)
    (assessment : harder initiative endurance)
    (priority : ∀ a b, harder a b → prior a b) :
    prior initiative endurance := priority initiative endurance assessment

/-- II-II.123.6, arg. 2. The objection contrasts changing another with remaining unmoved. The proposed ranking follows if the capacity to act externally is the relevant measure of perfection for both acts. -/
theorem ranking_courage_by_external_change_presupposes_that_perfection_of_power_tracks_its_effect_on_another
    {A : Type}
    (moreExternal morePerfect : A → A → Prop)
    (initiative endurance : A)
    (effect : moreExternal initiative endurance)
    (measure : ∀ a b, moreExternal a b → morePerfect a b) :
    morePerfect initiative endurance := measure initiative endurance effect

/-- II-II.123.6, arg. 3. The objector distinguishes a movement contrary to recoil from simple absence of recoil and treats the former as farther away. The argument depends on identifying priority in fortitude with that single comparison. -/
theorem a_comparison_by_opposition_to_fear_requires_an_additional_link_from_greater_opposition_to_priority
    {A : Type}
    (moreOpposed prior : A → A → Prop)
    (initiative endurance : A)
    (opposition : moreOpposed initiative endurance)
    (criterion : ∀ a b, moreOpposed a b → prior a b) :
    prior initiative endurance := criterion initiative endurance opposition

/-- II-II.123.6, s. c.. The contrary cites Aristotle’s account of enduring difficult things. Aquinas compares the two passions under the same pressure. Danger increases the fear that has to be checked even as it can curtail daring. -/
theorem the_pressure_which_intensifies_fear_accounts_for_the_priority_of_endurance_in_aristotles_comparison
    {A : Type}
    (checksFear intensifiedUnderDanger principalAct : A → Prop)
    (endurance : A)
    (object : checksFear endurance)
    (pressure : intensifiedUnderDanger endurance)
    (comparison : ∀ a, checksFear a → intensifiedUnderDanger a → principalAct a) :
    principalAct endurance := Aquinas.CourageAndReason.the_pressure_of_danger_explains_the_priority_of_endurance checksFear intensifiedUnderDanger principalAct endurance object pressure comparison

/-- II-II.123.6, ad 1. Aquinas gives three reasons for the greater difficulty of endurance, relative weakness, an already present burden, and the duration of the response. In the ordinal example, adding duration to an already higher present burden preserves the strict ordering. The numbers illustrate the argument and do not quantify suffering. -/
theorem present_and_prolonged_difficulty_supply_distinct_grounds_for_the_comparison_with_a_sudden_impulse
    (sudden present sustained : Nat)
    (presence : sudden < present)
    (duration : present ≤ sustained) :
    sudden < sustained := by omega

/-- II-II.123.6, ad 2. Aquinas assigns the passive description to the body and the active description to the soul’s adherence. The earlier result about pain and rational choice refutes their alleged incompatibility in an instance of endurance. -/
theorem a_person_can_undergo_a_bodily_affection_while_actively_maintaining_the_good_of_reason
    {A : Type}
    (suffersBodilyPain choosesReasonedGood : A → Prop)
    (endurance : A)
    (pain : suffersBodilyPain endurance)
    (choice : choosesReasonedGood endurance) :
    ¬ (∀ a, suffersBodilyPain a → ¬ choosesReasonedGood a) := Aquinas.CourageAndReason.bodily_pain_can_coexist_with_adherence_to_a_virtuous_good suffersBodilyPain choosesReasonedGood endurance pain choice

/-- II-II.123.6, ad 3. The reply compares the temporal position of the subject against what occasions fear. Identical absence of fear is compatible with a different relation to its present cause, defeating the objection’s treatment of the two cases as interchangeable. -/
theorem the_absence_of_fear_under_a_present_burden_differs_from_its_absence_in_anticipation
    {A : Type}
    (fears presentCause : A → Prop)
    (endurance anticipation : A)
    (composure : ¬ fears endurance ∧ ¬ fears anticipation)
    (present : presentCause endurance)
    (future : ¬ presentCause anticipation) :
    (¬ fears endurance ∧ ¬ fears anticipation) ∧ endurance ≠ anticipation := ⟨composure,fun h => future (h ▸ present)⟩

end Aquinas.DegreesOfDifficultyAndThePriorityOfEnduranceDisputed
