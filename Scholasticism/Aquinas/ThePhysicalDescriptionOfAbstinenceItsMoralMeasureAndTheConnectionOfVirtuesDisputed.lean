import Scholasticism.Aquinas.TheUsefulThePleasantAndTheHonorableAsDifferentRespectsOfOneGoodDisputed

namespace Aquinas.ThePhysicalDescriptionOfAbstinenceItsMoralMeasureAndTheConnectionOfVirtuesDisputed

/-- II-II.146.1, arg. 1. The objection joins 1 Corinthians 4 and Romans 14 with the gloss denying that justice consists in eating or refraining. The established counterexample to reduction as a sufficient condition explains the material sense of the exclusion. -/
theorem pauls_exclusion_of_food_as_the_measure_of_the_kingdom_excludes_a_purely_material_criterion_of_virtue
    {A : Type}
    (reducesFood suitsNeed virtuousAbstinence : A → Prop)
    (choice : A)
    (materialAct : reducesFood choice)
    (mismatch : ¬ suitsNeed choice)
    (reason : ∀ a, virtuousAbstinence a → suitsNeed a) :
    ¬ (∀ a, reducesFood a → virtuousAbstinence a) := Aquinas.AbstinenceAndFood.reducing_food_is_insufficient_for_abstinence_as_a_virtue reducesFood suitsNeed virtuousAbstinence choice materialAct mismatch reason

/-- II-II.146.1, arg. 2. The objection invokes Augustine’s comparison of receiving food with receiving medicine. An art’s competence about bodily health excludes moral assessment of an act only on the assumption that judgments with the two distinct ends cannot coincide. -/
theorem augustines_comparison_of_food_and_medicine_excludes_a_moral_assessment_only_if_technical_and_moral_assessments_are_exclusive
    {A : Type}
    (admitsTechnicalEvaluation admitsMoralEvaluation : A → Prop)
    (act : A)
    (augustine : admitsTechnicalEvaluation act)
    (exclusive : ∀ a, admitsTechnicalEvaluation a → ¬ admitsMoralEvaluation a) :
    ¬ admitsMoralEvaluation act := exclusive act augustine

theorem the_etymology_of_taking_away_excludes_the_mean_only_if_every_decrease_is_a_defect_of_reason : ∃ before after due : Nat, after < before ∧ after = due ∧ ¬ after < due := ⟨4,3,3,by decide⟩

/-- II-II.146.1, arg. 4. The objector cites Gregory’s reports of impatience and pride. A person who follows the external practice and lacks patience can refute its sufficiency for perfected virtue under an explicit connection premise. -/
theorem gregorys_observation_of_pride_or_impatience_among_abstainers_challenges_only_an_identification_by_external_practice_alone
    {P : Type}
    (followsPractice perfectlyAbstinent patient : P → Prop)
    (impatient : P)
    (observance : followsPractice impatient)
    (disturbance : ¬ patient impatient)
    (connection : ∀ p, perfectlyAbstinent p → patient p) :
    ¬ (∀ p, followsPractice p → perfectlyAbstinent p) := fun h => disturbance (connection impatient (h impatient observance))

/-- II-II.146.1, s. c.. The contrary invokes the list in 2 Peter 1. Aquinas reads the reference to knowledge as directing abstinence through an appropriate measure. Membership in the list supplies a scriptural witness to this qualified sense. -/
theorem second_peters_sequence_including_knowledge_qualifies_the_abstinence_it_commends
    {A : Type}
    (commendedInPeter informedByKnowledge qualifiedObservance : A → Prop)
    (abstinence : A)
    (epistle : commendedInPeter abstinence ∧ informedByKnowledge abstinence)
    (reading : ∀ a, commendedInPeter a → informedByKnowledge a → qualifiedObservance a) :
    qualifiedObservance abstinence := reading abstinence epistle.1 epistle.2

/-- II-II.146.1, ad 1. The reply reads 1 Corinthians 8 with Romans 14. The material opposition of eating and abstaining leaves both able to be ordered by reason, faith and love of God. -/
theorem both_eating_and_refraining_can_belong_to_the_kingdom_under_the_same_principles_of_reason_faith_and_charity
    {A : Type}
    (reasonable fromFaith fromCharity belongsToKingdom : A → Prop)
    (eating refraining : A)
    (eats : reasonable eating ∧ fromFaith eating ∧ fromCharity eating)
    (abstains : reasonable refraining ∧ fromFaith refraining ∧ fromCharity refraining)
    (principle : ∀ a, reasonable a → fromFaith a → fromCharity a → belongsToKingdom a) :
    belongsToKingdom eating ∧ belongsToKingdom refraining := ⟨principle eating eats.1 eats.2.1 eats.2.2,principle refraining abstains.1 abstains.2.1 abstains.2.2⟩

/-- II-II.146.1, ad 2. The reply distinguishes quantity and quality in relation to health from the interior affection’s order to reason. The same event can be assessed under two ends without identifying those ends. -/
theorem a_technical_and_a_moral_judgment_can_have_the_same_action_for_their_subject_and_distinct_formal_ends
    {A E : Type}
    (evaluatedFor : A → E → Prop)
    (act : A)
    (health goodOfReason : E)
    (medical : evaluatedFor act health)
    (moral : evaluatedFor act goodOfReason)
    (distinction : health ≠ goodOfReason) :
    ∃ a e f, e ≠ f ∧ evaluatedFor a e ∧ evaluatedFor a f := ⟨act,health,goodOfReason,distinction,medical,moral⟩

theorem direction_toward_less_can_terminate_at_the_rational_mean : ∃ before after due : Nat, after < before ∧ after = due ∧ ¬ after < due :=
  the_etymology_of_taking_away_excludes_the_mean_only_if_every_decrease_is_a_defect_of_reason

/-- II-II.146.1, ad 4. The reply interprets the impatience and pride Gregory describes as qualifications of the external practice. Aquinas requires a fitting manner and the end of divine glory. A practice pursued for personal glory alone fails the latter criterion. -/
theorem gregorys_proud_abstainer_fails_the_end_required_for_the_virtue
    {A : Type}
    (externalPractice seeksOnlyOwnGlory orderedToGod virtuous : A → Prop)
    (act : A)
    (practice : externalPractice act)
    (vanity : seeksOnlyOwnGlory act)
    (ends : ∀ a, seeksOnlyOwnGlory a → ¬ orderedToGod a)
    (measure : ∀ a, virtuous a → orderedToGod a) :
    externalPractice act ∧ ¬ virtuous act := ⟨practice,fun h => ends act vanity (measure act h)⟩

/-- II-II.146.2, arg. 1. The objector assumes a special virtue must be praiseworthy on its own in the sense of requiring nothing from another virtue. That exclusion turns dependence on other virtues into a reason against distinctness. -/
theorem gregorys_claim_that_other_virtues_commend_abstinence_rules_out_distinctness_only_if_distinctness_requires_complete_independence
    {V : Type}
    (needsHelp distinctVirtue : V → Prop)
    (abstinence : V)
    (gregory : needsHelp abstinence)
    (independence : ∀ v, distinctVirtue v → ¬ needsHelp v) :
    ¬ distinctVirtue abstinence := fun h => independence abstinence h gregory

/-- II-II.146.2, arg. 2. The objection cites a work Aquinas attributes to Augustine about discipline and the goodness of creatures. If two practices serve one end while differing in proper matter, service to that same end is insufficient to make them identical. -/
theorem a_common_end_of_bodily_discipline_does_not_alone_establish_identity_of_abstinence_and_chastity
    {V E : Type}
    (serves : V → E → Prop)
    (abstinence chastity : V)
    (discipline : E)
    (abstinenceEnd : serves abstinence discipline)
    (chastityEnd : serves chastity discipline)
    (distinctMatter : abstinence ≠ chastity) :
    ¬ (∀ x y e, serves x e → serves y e → x = y) := fun h => distinctMatter (h abstinence chastity discipline abstinenceEnd chastityEnd)

/-- II-II.146.2, arg. 3. The objection brings food and clothing under 1 Timothy 6 and transfers a judgment about specific virtue from one to the other. Sharing the injunction to contentment does not alone establish that both present a special difficulty of the same sort. -/
theorem first_timothys_joint_admonition_of_contentment_does_not_make_food_and_clothing_identical_objects_of_moral_assessment
    {A : Type}
    (contentmentRequired specialDifficulty : A → Prop)
    (food clothing : A)
    (pastoral : contentmentRequired food ∧ contentmentRequired clothing)
    (distinctive : specialDifficulty food)
    (contrast : ¬ specialDifficulty clothing) :
    (∃ x, contentmentRequired x ∧ specialDifficulty x) ∧ (∃ y, contentmentRequired y ∧ ¬ specialDifficulty y) := ⟨⟨food,pastoral.1,distinctive⟩,⟨clothing,pastoral.2,contrast⟩⟩

/-- II-II.146.2, s. c.. The contrary cites Macrobius. Aquinas’s body gives two grounds for treating food as a special matter. Its natural necessity and the associated pleasure combine in a distinct difficulty of moderation. -/
theorem the_natural_necessity_and_pleasure_of_food_supply_the_special_difficulty_behind_macrobiuss_classification
    {G : Type}
    (necessary attractive distinctDifficulty : G → Prop)
    (food : G)
    (nature : necessary food)
    (pleasure : attractive food)
    (answer : ∀ g, necessary g → attractive g → distinctDifficulty g) :
    distinctDifficulty food := Aquinas.AbstinenceAndFood.necessity_and_pleasure_of_food_ground_a_distinct_problem_of_moderation necessary attractive distinctDifficulty food nature pleasure answer

/-- II-II.146.2, ad 1. Aquinas recalls the connection of the virtues, giving fortitude and justice as an example. The earlier result about common prudence gives the possession of a further virtue under the explicit conditions of perfection, ends and formation. -/
theorem the_connection_of_perfect_virtues_through_prudence_allows_one_to_support_another
    {P V : Type}
    (hasPerfect rightEnd : P → V → Prop)
    (prudent : P → Prop)
    (agent : P)
    (abstinence otherVirtue : V)
    (possesses : hasPerfect agent abstinence)
    (choice : ∀ p v, hasPerfect p v → prudent p)
    (ends : ∀ p, prudent p → ∀ v, rightEnd p v)
    (formation : ∀ p v, prudent p → rightEnd p v → hasPerfect p v) :
    hasPerfect agent otherVirtue := Aquinas.MoralVirtueConnection.perfect_moral_virtues_are_connected_through_prudence hasPerfect rightEnd prudent agent abstinence possesses choice ends formation otherVirtue

/-- II-II.146.2, ad 2. Aquinas identifies an additional object of abstinence in the appetite for food, recalling the strengthening of excessive desire through repeated indulgence. This accounts for the case of gluttony independently of its further relation to chastity. -/
theorem a_habit_that_supports_chastity_can_also_address_the_growth_of_disordered_desire_for_food_in_its_own_matter
    {A : Type}
    (unmeasured stronger needsDirection : A → Prop)
    (desire : A)
    (practice : unmeasured desire)
    (habit : ∀ a, unmeasured a → stronger a)
    (guidance : ∀ a, stronger a → needsDirection a) :
    needsDirection desire := Aquinas.FailuresOfTemperance.unchecked_desire_can_grow_by_being_indulged unmeasured stronger needsDirection desire practice habit guidance

/-- II-II.146.2, ad 3. The reply distinguishes food’s role in natural preservation from the art of making clothing. The distinction provides a ground for refusing to transfer every property of one matter to the other even under the common admonition. -/
theorem a_natural_need_and_an_artificial_provision_can_both_call_for_contentment_without_having_the_same_origin
    {A : Type}
    (arisesFromNature suppliedByArt : A → Prop)
    (food garment : A)
    (sustenance : arisesFromNature food)
    (craft : suppliedByArt garment)
    (distinctOrigin : ¬ arisesFromNature garment) :
    food ≠ garment ∧ suppliedByArt garment := ⟨fun h => distinctOrigin (h ▸ sustenance),craft⟩

end Aquinas.ThePhysicalDescriptionOfAbstinenceItsMoralMeasureAndTheConnectionOfVirtuesDisputed
