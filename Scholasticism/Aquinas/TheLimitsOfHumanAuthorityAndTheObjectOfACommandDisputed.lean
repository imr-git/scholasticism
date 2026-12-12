import Scholasticism.Aquinas.FreeChoiceTheObjectOfObedienceAndItsRankDisputed

namespace Aquinas.TheLimitsOfHumanAuthorityAndTheObjectOfACommandDisputed

/-- II-II.104.4, arg. 1. The objector cites the recipients of a healing who made it known. Showing disobedience to a binding divine precept requires more than identifying what the instruction appeared to request. -/
theorem the_instruction_in_matthew_would_be_a_counterexample_only_if_it_imposed_a_binding_precept
    {A : Type}
    (instructed bindingDisobedience bindingPrecept : A → Prop)
    (publication : A)
    (event : instructed publication)
    (noPrecept : ¬ bindingPrecept publication)
    (requiresPrecept : ∀ a, bindingDisobedience a → bindingPrecept a) :
    instructed publication ∧ ¬ bindingDisobedience publication := ⟨event, fun h => noPrecept (requiresPrecept publication h)⟩

/-- II-II.104.4, arg. 2. The objection groups Genesis 22, Exodus 11, and Hosea under an apparent conflict. Its reasoning depends on a moral judgment of the particular descriptions within the narratives. -/
theorem the_scriptural_cases_challenge_universal_obedience_only_if_the_relevant_precept_is_opposed_to_virtue
    {A : Type}
    (scripturallyCommanded contraryToVirtue oughtPerform : A → Prop)
    (narrated : A)
    (text : scripturallyCommanded narrated)
    (proposedConflict : contraryToVirtue narrated)
    (moralLimit : ∀ a, contraryToVirtue a → ¬ oughtPerform a) :
    ¬ (∀ a, scripturallyCommanded a → oughtPerform a) := fun h => moralLimit narrated proposedConflict (h narrated text)

/-- II-II.104.4, arg. 3. The objector invokes the earlier discussion of conformity to the divine will. To exclude obedience it needs the assumption that an upright person must will every material outcome willed by God. -/
theorem the_objection_assumes_that_obedience_requires_identity_of_every_material_object_willed
    {A : Type}
    (obedient sharesEveryObject : A → Prop)
    (agent : A)
    (differentObject : ¬ sharesEveryObject agent)
    (proposedRequirement : ∀ a, obedient a → sharesEveryObject a) :
    ¬ obedient agent := fun h => differentObject (proposedRequirement agent h)

/-- II-II.104.4, s. c.. The contrary cites Exodus 24. Its universal quantification is over what God has spoken, which differs from the universal claim about every material outcome that appears in the objection. -/
theorem the_profession_in_exodus_commits_the_people_to_what_the_lord_has_spoken
    {A : Type}
    (spokenByGod pledgedToPerform : A → Prop)
    (instruction : A)
    (word : spokenByGod instruction)
    (covenant : ∀ a, spokenByGod a → pledgedToPerform a) :
    pledgedToPerform instruction := covenant instruction word

/-- II-II.104.4, ad 1. The answer reads Matthew with Gregory as a lesson in humility for those who would follow Christ. On that interpretation the directive can function as an example without bearing the binding force alleged in the objection. -/
theorem gregorys_reading_distinguishes_christs_exemplary_instruction_from_a_precept_intended_to_bind
    {A : Type}
    (exemplifiesHumility intendedToBind : A → Prop)
    (instruction : A)
    (gregory : exemplifiesHumility instruction)
    (intention : ¬ intendedToBind instruction) :
    ¬ (∀ a, exemplifiesHumility a → intendedToBind a) := fun h => intention (h instruction gregory)

/-- II-II.104.4, ad 2. Aquinas uses a comparison with departures from the customary course of nature. His proposed reading of the exceptional scriptural narratives depends on a theological premise of divine authority. The result concerns his classification under that premise. -/
theorem departing_from_a_usual_description_of_virtue_and_opposing_virtue_are_distinct_predicates_in_the_reply
    {A : Type}
    (departsFromUsual fitsDivineOrder opposesVirtue : A → Prop)
    (biblicalCase : A)
    (unusual : departsFromUsual biblicalCase)
    (attribution : fitsDivineOrder biblicalCase)
    (normativePremise : ∀ a, fitsDivineOrder a → ¬ opposesVirtue a) :
    ¬ (∀ a, departsFromUsual a → opposesVirtue a) := fun h => normativePremise biblicalCase attribution (h biblicalCase unusual)

/-- II-II.104.4, ad 3. Aquinas distinguishes willing what God wills a person to will from willing every object God wills. The earlier moral comparison gives two wills directed to distinct material objects under their respective responsibilities and a common standard. -/
theorem the_earlier_comparison_of_two_right_wills_distinguishes_moral_conformity_from_identity_of_immediate_objects
    {P G : Type}
    (intends suitableToOffice orderedToCommon : P → G → Prop)
    (upright : P → Prop)
    (judge family : P)
    (sentence preservation : G)
    (publicDuty : intends judge sentence ∧ suitableToOffice judge sentence ∧ orderedToCommon judge sentence)
    (familyDuty : intends family preservation ∧ suitableToOffice family preservation ∧ orderedToCommon family preservation)
    (norm : ∀ p g, intends p g → suitableToOffice p g → orderedToCommon p g → upright p)
    (difference : sentence ≠ preservation) :
    upright judge ∧ upright family ∧ sentence ≠ preservation := Aquinas.MoralGoodWill.opposite_material_objects_and_right_wills intends suitableToOffice orderedToCommon upright judge family sentence preservation publicDuty familyDuty norm difference

/-- II-II.104.5, arg. 1. The objector generalizes the address to children and servants. A command outside the relevant human authority shows why the unrestricted reading is stronger than a universal statement within that authority. -/
theorem the_objection_reads_all_things_in_colossians_without_a_domain_restriction
    {A : Type}
    (withinJurisdiction binds : A → Prop)
    (privateChoice : A)
    (outside : ¬ withinJurisdiction privateChoice)
    (boundary : ∀ a, binds a → withinJurisdiction a) :
    ¬ (∀ a, binds a) := fun all => outside (boundary privateChoice (all privateChoice))

/-- II-II.104.5, arg. 2. The argument cites Deuteronomy, Galatians, and 1 Thessalonians on mediation. The inference that all words of a human intermediary are binding requires treating everything that person says as within the commission. -/
theorem moses_mediation_identifies_the_words_conveyed_as_divine_only_on_the_premise_of_actual_commission
    {A : Type}
    (utteredByMediator withinCommission binding : A → Prop)
    (blanketCommission : ∀ a, utteredByMediator a → withinCommission a)
    (mandate : ∀ a, withinCommission a → binding a) :
    ∀ a, utteredByMediator a → binding a := fun a h => mandate a (blanketCommission a h)

/-- II-II.104.5, arg. 3. The objector argues from chastity and poverty to obedience in all matters. Inferring the same extension for all three presumes that profession confers identical scopes on their respective subject matter. -/
theorem the_analogy_between_three_religious_vows_cannot_enlarge_the_domain_of_the_vow_of_obedience
    {V D : Type}
    (domain : V → D)
    (poverty obedience : V)
    (universalDomain : D)
    (ascribedToPoverty : domain poverty = universalDomain)
    (equalScope : domain obedience = domain poverty) :
    domain obedience = universalDomain := equalScope.trans ascribedToPoverty

/-- II-II.104.5, s. c.. Aquinas cites Acts 5 on obedience to God before humans. His earlier division of defects in a human command gives the result when opposition to higher authority is the particular defect. -/
theorem the_priority_in_acts_five_excludes_a_human_command_that_conflicts_with_a_higher_one
    {A : Type}
    (binding withinScope contraryToHigher : A → Prop)
    (command : A)
    (scopeRule : ∀ a, binding a → withinScope a)
    (priority : ∀ a, binding a → ¬ contraryToHigher a)
    (conflict : contraryToHigher command) :
    ¬ binding command := Aquinas.ObedienceAndCommand.a_human_command_can_fail_through_scope_or_a_higher_command binding withinScope contraryToHigher command scopeRule priority (Or.inr conflict)

/-- II-II.104.5, ad 1. Aquinas restricts the domain of the instruction in Colossians to the right of the given authority. That reading is consistent with an unbound choice outside that domain, such as the decision about marriage in the answer. -/
theorem pauls_everything_can_be_read_as_quantification_within_the_superiors_right
    {A : Type}
    (withinRight binds : A → Prop)
    (choiceOfMarriage : A)
    (restrictedReading : ∀ a, withinRight a → binds a)
    (outside : ¬ binds choiceOfMarriage) :
    (∀ a, withinRight a → binds a) ∧ ¬ (∀ a, binds a) := ⟨restrictedReading, fun h => outside (h choiceOfMarriage)⟩

/-- II-II.104.5, ad 2. The reply grants limited mediation and affirms an immediate relation to God outside it. Subjection to God is therefore wider than subjection to any particular human mediation. -/
theorem a_human_mediator_can_convey_authority_within_a_domain_while_other_matters_remain_immediately_subject_to_god
    {A : Type}
    (governedByGod mediatedBySuperior : A → Prop)
    (interiorAct : A)
    (divineRule : governedByGod interiorAct)
    (outsideCommission : ¬ mediatedBySuperior interiorAct) :
    ¬ (∀ a, governedByGod a → mediatedBySuperior a) := fun h => outsideCommission (h interiorAct divineRule)

/-- II-II.104.5, ad 3. Aquinas distinguishes sufficient obedience to what is owed, a wider readiness in lawful matters, and indiscriminate compliance extending to an unlawful act. A lawful act outside obligation and an unlawful act witness the two boundaries. -/
theorem obligatory_optional_lawful_and_unlawful_compliance_have_different_status_under_a_religious_rule
    {A : Type}
    (required lawful : A → Prop)
    (additional illicit : A)
    (wider : lawful additional ∧ ¬ required additional)
    (prohibited : ¬ lawful illicit) :
    (¬ (∀ a, lawful a → required a)) ∧ ¬ (∀ a, lawful a) := ⟨fun h => wider.2 (h additional wider.1), fun h => prohibited (h illicit)⟩

/-- II-II.104.6, arg. 1. The objector reads Matthew 17 with John 1. Its conclusion concerning civil obligations depends on a further bridge from divine filiation to the particular civil exemption of a king’s household. -/
theorem the_royal_children_analogy_in_matthew_requires_transferring_a_temporal_privilege_to_all_believers
    {P : Type}
    (believes childOfGod exemptFromCivilDuty : P → Prop)
    (john : ∀ p, believes p → childOfGod p)
    (proposedAnalogy : ∀ p, childOfGod p → exemptFromCivilDuty p) :
    ∀ p, believes p → exemptFromCivilDuty p := fun p h => proposedAnalogy p (john p h)

/-- II-II.104.6, arg. 2. The objector reasons from a law it deems greater to one deemed lesser. Rank by itself gives no conclusion unless release in the former case entails release in the latter. -/
theorem romans_on_release_from_the_old_law_would_exempt_civil_law_only_if_the_same_ground_for_cessation_applied
    {L : Type}
    (ceases : L → Prop)
    (oldPrefigurement civilLaw : L)
    (romans : ceases oldPrefigurement)
    (transfer : ceases oldPrefigurement → ceases civilLaw) :
    ceases civilLaw := transfer romans

/-- II-II.104.6, arg. 3. The objector applies Augustine’s image of kingdoms without justice. Its objection to every civil obligation would require every relevant case to fall under the condition of injustice. -/
theorem augustines_comparison_with_robbery_challenges_rule_without_justice_but_does_not_cover_every_civil_government
    {C : Type}
    (unjust civilDebtFails : C → Prop)
    (universalClaim : ∀ c, unjust c)
    (augustinianComparison : ∀ c, unjust c → civilDebtFails c) :
    ∀ c, civilDebtFails c := fun c => augustinianComparison c (universalClaim c)

/-- II-II.104.6, s. c.. The contrary cites the two apostolic directives concerning temporal authorities. Those directives give an instance against total exemption while the scope of a just civil claim is addressed in the answer. -/
theorem titus_and_first_peter_supply_an_instance_of_civil_subjection_within_the_epistles_scope
    {P : Type}
    (christian hasCivilDuty : P → Prop)
    (addressee : P)
    (community : christian addressee)
    (epistles : hasCivilDuty addressee) :
    ¬ (∀ p, christian p → ¬ hasCivilDuty p) := fun h => h addressee community epistles

/-- II-II.104.6, ad 1. The reply explains the spiritual freedom signified by divine filiation. Within the historical distinctions Aquinas makes, this freedom does not by itself entail the absence of every temporal obligation. -/
theorem spiritual_freedom_and_a_temporal_obligation_can_be_predicated_of_the_same_person
    {P : Type}
    (freeFromSin subjectToTemporalDuty : P → Prop)
    (believer : P)
    (grace : freeFromSin believer)
    (civilRelation : subjectToTemporalDuty believer) :
    ¬ (∀ p, freeFromSin p → ¬ subjectToTemporalDuty p) := fun h => h believer grace civilRelation

/-- II-II.104.6, ad 2. The reply distinguishes the Old Law as figure from the ground of human law. The earlier account of a sign of future fulfillment excludes its continuing appropriateness with that signification once its object is fulfilled. -/
theorem fulfillment_of_a_prefiguring_rite_does_not_by_itself_supply_a_reason_for_the_cessation_of_human_law
    {R : Type}
    (professesStillFuture appropriateAfterFulfillment : R → Prop)
    (rite : R)
    (content : professesStillFuture rite)
    (truth : ∀ r, appropriateAfterFulfillment r → ¬ professesStillFuture r) :
    ¬ appropriateAfterFulfillment rite := Aquinas.MoralCeremonialObligation.a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled professesStillFuture appropriateAfterFulfillment rite content truth

/-- II-II.104.6, ad 3. Aquinas distinguishes binding force by right from incidental reasons for compliance, such as avoiding danger or scandal. Either unjust possession of office or an unjust order excludes the claim by its own title. -/
theorem a_public_office_or_its_command_must_meet_the_requirements_of_justice_to_bind_by_its_own_title
    {C : Type}
    (bindsByTitle justAuthority justMatter : C → Prop)
    (directive : C)
    (conditions : ∀ c, bindsByTitle c → justAuthority c ∧ justMatter c)
    (defect : ¬ justAuthority directive ∨ ¬ justMatter directive) :
    ¬ bindsByTitle directive := fun h => defect.elim (fun n => n (conditions directive h).1) (fun n => n (conditions directive h).2)

end Aquinas.TheLimitsOfHumanAuthorityAndTheObjectOfACommandDisputed
