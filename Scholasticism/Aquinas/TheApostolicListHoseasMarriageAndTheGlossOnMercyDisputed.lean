import Scholasticism.Aquinas.CanonsPaulineListsAndTheFormalGroundOfMoralDivisionDisputed

namespace Aquinas.TheApostolicListHoseasMarriageAndTheGlossOnMercyDisputed

/-- II-II.154.2, arg. 1. The objection compares the apostolic dietary prohibitions with the prohibited conduct on the list, citing 1 Timothy on food. Membership in one directive can coexist with different grounds for its several items. -/
theorem joint_enumeration_in_acts_fifteen_does_not_imply_identity_of_every_ground_of_prohibition
    {A K : Type}
    (listed : A → Prop)
    (ground : A → K)
    (food conduct : A)
    (acts : listed food ∧ listed conduct)
    (difference : ground food ≠ ground conduct) :
    ¬ (∀ x y, listed x → listed y → ground x = ground y) := fun h => difference (h food conduct acts.1 acts.2)

/-- II-II.154.2, arg. 2. The objection cites Hosea 1. Its universal conclusion needs a genuinely commanded instance that bears the disputed moral description in exactly its strict sense. Aquinas disputes that premise about the instance. -/
theorem hoseas_divine_command_challenges_a_general_classification_only_if_the_narrated_act_remains_within_the_same_class
    {A : Type}
    (commanded strictlyDisordered : A → Prop)
    (hosea : A)
    (narrative : commanded hosea)
    (incompatible : ∀ a, commanded a → ¬ strictlyDisordered a) :
    commanded hosea ∧ ¬ strictlyDisordered hosea := ⟨narrative,incompatible hosea narrative⟩

/-- II-II.154.2, arg. 3. The objection compares episodes involving Abraham, Jacob and Judah. The earlier distinction between a narrative’s report and authorization of what it reports applies directly to the attempted inference. -/
theorem the_absence_of_an_explicit_rebuke_for_a_deed_in_genesis_is_not_a_universal_rule_of_approval
    {A : Type}
    (narratedWithoutComment morallyApproved : A → Prop)
    (caseAtIssue : A)
    (reported : narratedWithoutComment caseAtIssue)
    (criticalReading : ¬ morallyApproved caseAtIssue) :
    ¬ (∀ a, narratedWithoutComment a → morallyApproved a) := Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed.the_narrative_of_sauls_request_would_authorize_it_only_if_the_response_established_approval narratedWithoutComment morallyApproved caseAtIssue reported criticalReading

/-- II-II.154.2, arg. 4. The objection denies an injury to God or neighbor. Aquinas’s answer names the prospective child’s good as an additional consideration. If that good is harmed, the absence of a different sort of injury is insufficient. -/
theorem the_argument_from_no_injury_requires_excluding_every_good_of_a_neighbor_that_might_be_involved
    {A : Type}
    (directOffenseAgainstGod harmsNeighborsGood againstNeighborLove : A → Prop)
    (act : A)
    (first : ¬ directOffenseAgainstGod act)
    (disputed : harmsNeighborsGood act)
    (charity : ∀ a, harmsNeighborsGood a → againstNeighborLove a) :
    ¬ directOffenseAgainstGod act ∧ againstNeighborLove act := ⟨first,charity act disputed⟩

/-- II-II.154.2, arg. 5. The objection reads a gloss on 1 Timothy 4 as allowing a person who practices mercy to avoid final loss despite a fall. Aquinas replies that mercy may dispose to grace and repentance. A promise with that condition cannot be instantiated from works of mercy alone. -/
theorem the_objection_from_the_gloss_on_mercy_requires_the_promise_to_hold_without_repentance
    {P : Type}
    (mercy repents : P → Prop)
    (person : P)
    (works : mercy person)
    (impenitent : ¬ repents person) :
    ¬ (∀ p, mercy p → (mercy p ∧ repents p)) := fun h => impenitent (h person works).2

/-- II-II.154.2, arg. 6. The objection moves from a shared relation to preservation to a shared gravity in each instance. The comparison still requires the particular acts to affect the relevant goods to the same extent. -/
theorem augustines_analogy_between_nutrition_and_generation_does_not_make_the_consequences_of_each_individual_act_equal
    {A : Type}
    (servesPreservation : A → Prop)
    (materialImpact : A → Nat)
    (meal unionAct : A)
    (analogy : servesPreservation meal ∧ servesPreservation unionAct)
    (distinction : materialImpact meal ≠ materialImpact unionAct) :
    ¬ (∀ x y, servesPreservation x → servesPreservation y → materialImpact x = materialImpact y) := fun h => distinction (h meal unionAct analogy.1 analogy.2)

/-- II-II.154.2, s. c. 1. The first contrary reads the warning in Tobit 4 through the technical significance it assigns to crimen. The textual classification and interpretive rule have distinct logical roles. -/
theorem aquinass_inference_from_tobit_depends_on_reading_crimen_as_signifying_a_mortal_sin
    {A : Type}
    (calledCrimen mortalByKind : A → Prop)
    (conduct : A)
    (tobit : calledCrimen conduct)
    (reading : ∀ a, calledCrimen a → mortalByKind a) :
    mortalByKind conduct := reading conduct tobit

/-- II-II.154.2, s. c. 2. The second contrary reads the warning at the end of the list in Galatians 5 as applying to an item on that list. Aquinas further assumes that only mortal sin excludes from the kingdom. -/
theorem the_galatian_warning_about_exclusion_from_the_kingdom_yields_a_conclusion_through_a_distinct_theological_premise
    {A : Type}
    (listed excludes mortal : A → Prop)
    (conduct : A)
    (paul : listed conduct)
    (warning : ∀ a, listed a → excludes a)
    (doctrine : ∀ a, excludes a → mortal a) :
    mortal conduct := doctrine conduct (warning conduct paul)

/-- II-II.154.2, s. c. 3. The third contrary cites a canon assigning the same kind of penance to several offenses including perjury. Equating the penal treatment supports this conclusion only if the comparative penalty signals the relevant grade of fault. -/
theorem the_argument_from_equal_penances_needs_a_rule_linking_this_canonical_grouping_to_gravity
    {A K : Type}
    (penance : A → K)
    (grave : A → Prop)
    (conduct perjury : A)
    (canon : penance conduct = penance perjury)
    (comparison : grave perjury)
    (canonicalSign : ∀ a b, penance a = penance b → grave b → grave a) :
    grave conduct := canonicalSign conduct perjury canon comparison

/-- II-II.154.2, ad 1. Aquinas interprets the apostolic directives as promoting common life between Jewish and Gentile Christians. The stated social reason can be shared by a temporary dietary restriction and by conduct that he judges separately on moral grounds. -/
theorem risk_of_discord_supplies_a_common_ground_for_restrictions_with_different_underlying_moral_descriptions
    {A : Type}
    (canCauseDiscord restricted independentlyWrong : A → Prop)
    (food conduct : A)
    (foodCase : canCauseDiscord food ∧ ¬ independentlyWrong food)
    (otherCase : canCauseDiscord conduct ∧ independentlyWrong conduct)
    (communalRule : ∀ a, canCauseDiscord a → restricted a) :
    (restricted food ∧ restricted conduct) ∧ ¬ (∀ a, restricted a → independentlyWrong a) := ⟨⟨communalRule food foodCase.1,communalRule conduct otherCase.1⟩,fun h => foodCase.2 (h food (communalRule food foodCase.1))⟩

/-- II-II.154.2, ad 2. Aquinas construes the command in the biblical episode as exceptional and takes the divine will as the supreme rule of right reason. His conclusion concerns that reported command and depends on both premises. The text makes no inference from a private claim to such authority. -/
theorem aquinass_reading_of_hosea_distinguishes_the_narrative_description_from_the_evaluation_under_its_special_command
    {A : Type}
    (namedByOrdinaryPattern divinelyCommanded strictFault : A → Prop)
    (episode : A)
    (language : namedByOrdinaryPattern episode)
    (hosea : divinelyCommanded episode)
    (theologicalRule : ∀ a, divinelyCommanded a → ¬ strictFault a) :
    namedByOrdinaryPattern episode ∧ ¬ strictFault episode := ⟨language,theologicalRule episode hosea⟩

/-- II-II.154.2, ad 3. Aquinas treats Abraham and Jacob under the historical marriage arrangements he recognizes and says Judah need not be excused. A reported deed for which he denies that excuse blocks the inference from a report to universal exoneration. -/
theorem aquinass_different_readings_of_abraham_jacob_and_judah_disallow_a_uniform_inference_from_the_narrative_reports
    {A : Type}
    (reported excused : A → Prop)
    (judah : A)
    (genesis : reported judah)
    (reading : ¬ excused judah) :
    ¬ (∀ a, reported a → excused a) := Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed.the_narrative_of_sauls_request_would_authorize_it_only_if_the_response_established_approval reported excused judah genesis reading

/-- II-II.154.2, ad 4. Aquinas brings the needs of a prospective child under neighbor love. The deduction is conditional on his contested historical premise about which arrangements undermine that good, as well as the ethical obligation to provide for the child. -/
theorem the_conclusion_about_neighbor_love_depends_on_the_claim_that_the_act_harms_the_prospective_childs_good
    {A : Type}
    (outsideMarriage imperilsProvision againstNeighborLove : A → Prop)
    (conduct : A)
    (caseAtIssue : outsideMarriage conduct)
    (socialPremise : ∀ a, outsideMarriage a → imperilsProvision a)
    (charity : ∀ a, imperilsProvision a → againstNeighborLove a) :
    againstNeighborLove conduct := charity conduct (socialPremise conduct caseAtIssue)

/-- II-II.154.2, ad 5. Aquinas interprets the gloss on 1 Timothy through disposition toward grace, repentance and satisfaction. With a person who practices mercy but persists without repentance, a condition requiring repentance bars an unconditional inference from mercy to forgiveness. -/
theorem mercy_can_dispose_a_person_toward_grace_and_repentance_without_guaranteeing_forgiveness_in_final_impenitence
    {P : Type}
    (mercy disposed repents forgiven : P → Prop)
    (person : P)
    (works : mercy person)
    (disposition : ∀ p, mercy p → disposed p)
    (finalPersistence : ¬ repents person)
    (requiresRepentance : ∀ p, forgiven p → repents p) :
    disposed person ∧ ¬ forgiven person := ⟨disposition person works,fun h => finalPersistence (requiresRepentance person h)⟩

/-- II-II.154.2, ad 6. Aquinas argues that a single ordinary meal need not undermine the whole life it sustains and that one generative act can affect a child’s welfare. His evaluation needs the distinct assumption that a particular form jeopardizes that welfare. The analogy alone supplies neither that social premise nor an identical ranking. -/
theorem the_comparison_of_a_single_meal_with_an_act_ordered_to_generation_needs_the_same_degree_of_harm_to_the_good_in_question
    {A : Type}
    (risksLifeGood graveByKind : A → Prop)
    (meal unionAct : A)
    (mealCase : ¬ risksLifeGood meal)
    (welfarePremise : risksLifeGood unionAct)
    (standard : ∀ a, risksLifeGood a → graveByKind a) :
    graveByKind unionAct ∧ ¬ (∀ a b, risksLifeGood a ↔ risksLifeGood b) := ⟨standard unionAct welfarePremise,fun h => mealCase ((h unionAct meal).1 welfarePremise)⟩

end Aquinas.TheApostolicListHoseasMarriageAndTheGlossOnMercyDisputed
