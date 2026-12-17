import Scholasticism.Aquinas.DivineWorshipHumanReverenceAndTheReferenceOfAnImageDisputed
import Scholasticism.Aquinas.ObedienceAndCommand

namespace Aquinas.FreeChoiceTheObjectOfObedienceAndItsRankDisputed

/-- II-II.104.1, arg. 1. The objector reads Sirach 15 on counsel as excluding duty to a human superior. The inference needs an identification of acting by one’s own counsel with having no such duty. -/
theorem the_appeal_to_ones_own_counsel_in_sirach_requires_an_exclusion_of_freely_willed_obedience
    {A : Type}
    (chosenByCounsel owedToSuperior : A → Prop)
    (decision : A)
    (sirach : chosenByCounsel decision)
    (assumedExclusion : ∀ a, chosenByCounsel a → ¬ owedToSuperior a) :
    ¬ owedToSuperior decision := assumedExclusion decision sirach

/-- II-II.104.1, arg. 2. The objection invokes the unfailing rectitude of God’s will. To deny any directive force to human authority it needs to eliminate the possibility of a subordinate rule. -/
theorem a_single_first_rule_excludes_a_human_directive_only_if_every_rule_is_a_first_rule
    {R : Type}
    (directs firstRule : R → Prop)
    (humanWill : R)
    (subordinate : ¬ firstRule humanWill)
    (exclusiveSense : ∀ r, directs r → firstRule r) :
    ¬ directs humanWill := fun h => subordinate (exclusiveSense humanWill h)

/-- II-II.104.1, arg. 3. The objection judges free service more acceptable. On the further premise that duty excludes voluntary performance it would classify a given act of obedience as lacking voluntariness. -/
theorem the_objection_about_gratuitous_service_treats_an_obligation_as_excluding_every_kind_of_freedom
    {A : Type}
    (owed freelyPerformed : A → Prop)
    (service : A)
    (obligation : owed service)
    (exclusion : ∀ a, owed a → ¬ freelyPerformed a) :
    ¬ freelyPerformed service := exclusion service obligation

/-- II-II.104.1, s. c.. The contrary invokes Hebrews 13. Its instruction addressed to a community gives a counterexample to the general denial that anyone can owe obedience to another human being. -/
theorem the_command_in_hebrews_gives_a_scriptural_instance_of_an_obligation_to_a_human_superior
    {C : Type}
    (humanSuperior dutyToObey : C → Prop)
    (caseInHebrews : C)
    (human : humanSuperior caseInHebrews)
    (precept : dutyToObey caseInHebrews) :
    ¬ (∀ c, humanSuperior c → ¬ dutyToObey c) := fun h => h caseInHebrews human precept

/-- II-II.104.1, ad 1. Aquinas distinguishes moral obligation from natural necessity. An act of obedience undertaken after counsel supplies the example needed to reconcile obligation with free choice. -/
theorem choosing_to_follow_a_command_can_itself_be_an_exercise_of_ones_own_counsel
    {A : Type}
    (deliberated owed externallyNecessitated : A → Prop)
    (response : A)
    (choice : deliberated response)
    (duty : owed response)
    (freedom : ¬ externallyNecessitated response) :
    deliberated response ∧ ¬ (∀ a, owed a → externallyNecessitated a) := ⟨choice, fun h => freedom (h response duty)⟩

/-- II-II.104.1, ad 2. The reply ascribes primacy to the divine rule and allows a subordinate human rule. The human command can direct a subject while itself depending on a further measure. -/
theorem a_directive_can_be_a_secondary_rule_by_being_itself_measured_by_the_first
    {R : Type}
    (directs measuredByFirst : R → Prop)
    (humanRule : R)
    (guidance : directs humanRule)
    (dependence : measuredByFirst humanRule) :
    ¬ (∀ r, directs r → ¬ measuredByFirst r) := fun h => h humanRule guidance dependence

/-- II-II.104.1, ad 3. Aquinas distinguishes two senses of gratuitous service. The obligation belongs to the work, while a prompt will belongs to the person acting. A witness of both properties defeats a universal opposition between them. -/
theorem freedom_in_the_agent_and_freedom_from_obligation_in_the_work_can_diverge
    {A : Type}
    (due freelyWilled : A → Prop)
    (promptService : A)
    (debt : due promptService)
    (will : freelyWilled promptService) :
    ¬ (∀ a, due a → ¬ freelyWilled a) := fun h => h promptService debt will

/-- II-II.104.2, arg. 1. The objection ranges over every departure from divine law. Applying that generality to obedience as a virtue requires identifying material noncompliance with the specific contempt of a command. -/
theorem ambroses_general_description_of_sin_as_disobedience_needs_a_matching_sense_for_the_opposed_virtue
    {A : Type}
    (sin materialBreach formalContempt : A → Prop)
    (ambrose : ∀ a, sin a → materialBreach a)
    (identification : ∀ a, materialBreach a → formalContempt a) :
    ∀ a, sin a → formalContempt a := fun a h => identification a (ambrose a h)

/-- II-II.104.2, arg. 2. The objector denies theological virtue and reads moral virtue’s mean exclusively by amount of obedience. Under an exhaustive division those denials would indeed exclude special virtue. -/
theorem the_objection_excludes_a_special_virtue_by_denying_both_the_theological_and_the_moral_classes
    {V : Type}
    (special theological moral : V → Prop)
    (obedience : V)
    (classification : ∀ v, special v → theological v ∨ moral v)
    (firstExclusion : ¬ theological obedience)
    (proposedSecond : ¬ moral obedience) :
    ¬ special obedience := fun h => (classification obedience h).elim firstExclusion proposedSecond

/-- II-II.104.2, arg. 3. The objection joins Gregory’s dictum with Aristotle’s requirement of choice. A person can choose to comply without independently preferring the requested act for its own sake. -/
theorem gregorys_less_of_ones_own_will_appears_to_oppose_virtue_only_if_choice_and_preference_for_the_act_are_identical
    {A : Type}
    (chooses prefersApartFromCommand : A → Prop)
    (difficultAct : A)
    (voluntary : chooses difficultAct)
    (unwillingInItself : ¬ prefersApartFromCommand difficultAct) :
    ¬ (∀ a, chooses a → prefersApartFromCommand a) := fun h => unwillingInItself (h difficultAct voluntary)

/-- II-II.104.2, arg. 4. The objector notes that commands issue from multiple grades of authority. Its classification needs a premise assigning the species of obedience to the issuing rank rather than to command as command. -/
theorem different_ranks_of_superiors_imply_different_species_of_obedience_only_if_rank_specifies_the_object
    {A R K : Type}
    (rankOfIssuer : A → R)
    (kindOfObedience : A → K)
    (first second : A)
    (different : rankOfIssuer first ≠ rankOfIssuer second)
    (criterion : ∀ a b, kindOfObedience a = kindOfObedience b → rankOfIssuer a = rankOfIssuer b) :
    kindOfObedience first ≠ kindOfObedience second := fun h => different (criterion first second h)

/-- II-II.104.2, s. c.. The contrary cites a reported classification among the parts of justice. Applying the classifying principle supplies the specific conclusion attributed to that division. -/
theorem the_cited_division_of_justice_recognizes_obedience_as_a_part
    {V : Type}
    (classifiedPart recognizedVirtue : V → Prop)
    (obedience : V)
    (traditionalDivision : classifiedPart obedience)
    (principle : ∀ v, classifiedPart v → recognizedVirtue v) :
    recognizedVirtue obedience := principle obedience traditionalDivision

/-- II-II.104.2, ad 1. The reply distinguishes strict obedience, which attends to command, from doing what falls under a command. Someone can perform a just act on its own ground without attending to its commanded character. -/
theorem performance_of_a_commanded_just_act_can_have_justice_as_its_intended_ground
    {A : Type}
    (fulfillsCommand intendsCommand : A → Prop)
    (justAct : A)
    (compliance : fulfillsCommand justAct)
    (justiceAlone : ¬ intendsCommand justAct) :
    ¬ (∀ a, fulfillsCommand a → intendsCommand a) := fun h => justiceAlone (h justAct compliance)

/-- II-II.104.2, ad 2. Aquinas identifies obedience as a moral virtue under justice. Obedience can exceed the due measure by its recipient or by the thing commanded. -/
theorem excess_in_obedience_can_concern_the_wrong_authority_or_subject_matter
    {A : Type}
    (fitting recipientDue matterDue : A → Prop)
    (compliance : A)
    (limits : ∀ a, fitting a → recipientDue a ∧ matterDue a)
    (circumstantialFailure : ¬ recipientDue compliance ∨ ¬ matterDue compliance) :
    ¬ fitting compliance := fun h => circumstantialFailure.elim (fun n => n (limits compliance h).1) (fun n => n (limits compliance h).2)

/-- II-II.104.2, ad 3. Gregory’s distinction concerns what motive is evident from outward circumstances. Pleasure in the act need not remove a sincere intention to fulfill a command, which Aquinas says is clear to God. -/
theorem a_pleasant_command_can_be_fulfilled_freely_for_the_commands_own_sake
    {A : Type}
    (pleasant intendsCommand : A → Prop)
    (act : A)
    (liking : pleasant act)
    (devotion : intendsCommand act) :
    ¬ (∀ a, pleasant a → ¬ intendsCommand a) := fun h => h act liking devotion

/-- II-II.104.2, ad 4. Reverence directly concerns the differing excellence of persons, while obedience concerns the command. The act’s reason for recognizing a superior and its formal object need not yield the same partition. -/
theorem different_grounds_of_reverence_can_lead_to_one_formal_object_of_obedience
    {A R O : Type}
    (groundOfReverence : A → R)
    (objectOfObedience : A → O)
    (filial civic : A)
    (different : groundOfReverence filial ≠ groundOfReverence civic)
    (same : objectOfObedience filial = objectOfObedience civic) :
    ¬ (∀ a b, objectOfObedience a = objectOfObedience b → groundOfReverence a = groundOfReverence b) := fun h => different (h filial civic same)

/-- II-II.104.3, arg. 1. The objector takes 1 Samuel 15 on sacrifice together with religion’s moral rank. Its claim of universal superiority requires a passage from the particular rebuke to a general ordering of virtues. -/
theorem the_argument_from_samuels_comparison_of_obedience_and_sacrifice_requires_generalizing_the_particular_ranking
    {V : Type}
    (betterInSaulsCase ranksHigher : V → V → Prop)
    (obedience sacrifice : V)
    (samuel : betterInSaulsCase obedience sacrifice)
    (generalization : ∀ v w, betterInSaulsCase v w → ranksHigher v w) :
    ranksHigher obedience sacrifice := generalization obedience sacrifice samuel

/-- II-II.104.3, arg. 2. The objector cites Gregory on planting and keeping virtues. From that causal or dispositive role to greater absolute dignity one must assume that this kind of cause outranks its effect. -/
theorem a_disposition_that_helps_form_other_virtues_outranks_them_only_under_an_added_priority_principle
    {V : Type}
    (disposesToward greaterDignity : V → V → Prop)
    (obedience other : V)
    (gregory : disposesToward obedience other)
    (causeRanking : ∀ a b, disposesToward a b → greaterDignity a b) :
    greaterDignity obedience other := causeRanking obedience other gregory

/-- II-II.104.3, arg. 3. The objection uses the fact that an act of another virtue may be omitted for obedience. The particular priority licenses an unconditional ordering only with a further premise. -/
theorem a_good_omitted_in_a_particular_case_does_not_prove_that_all_acts_of_its_kind_rank_below_obedience
    {A : Type}
    (optional omittedForObedience : A → Prop)
    (work : A)
    (permissibleOmission : optional work ∧ omittedForObedience work) :
    ∃ a, optional a ∧ omittedForObedience a := ⟨work, permissibleOmission⟩

/-- II-II.104.3, s. c.. The contrary places the praise of obedience in its derivation from charity. On its principle that the ground from which praise derives is prior in the comparison, charity outranks the obedience it animates. -/
theorem gregory_ascribes_the_praise_of_obedience_to_charity_rather_than_fear_of_punishment
    {V : Type}
    (suppliesGroundForPraise priorInDignity : V → V → Prop)
    (charity obedience : V)
    (gregory : suppliesGroundForPraise charity obedience)
    (measure : ∀ a b, suppliesGroundForPraise a b → priorInDignity a b) :
    priorInDignity charity obedience := measure charity obedience gregory

/-- II-II.104.3, ad 1. Aquinas places obedience motivated by reverence for God under religion. In the episode of Saul the offering is contrary to the command, so its outward sacrificial character cannot suffice for obedience. -/
theorem sauls_offering_cannot_count_as_obedient_sacrifice_when_it_contravenes_the_specific_command
    {A : Type}
    (sacrifice consistentWithCommand obedient : A → Prop)
    (saulsOffering : A)
    (outward : sacrifice saulsOffering)
    (opposition : ¬ consistentWithCommand saulsOffering)
    (criterion : ∀ a, obedient a → consistentWithCommand a) :
    sacrifice saulsOffering ∧ ¬ obedient saulsOffering := ⟨outward, fun h => opposition (criterion saulsOffering h)⟩

/-- II-II.104.3, ad 2. The reply also says faith makes divine authority known. This selected argument takes Aquinas’s independent temporal counterexample in which infusion precedes the acts of virtue, so obedience cannot be temporally prior to every virtue. -/
theorem infused_virtue_can_precede_the_first_act_of_obedience_in_the_order_of_time
    {E : Type}
    (earlier : E → E → Prop)
    (infusion firstObedience : E)
    (orderOfGrace : earlier infusion firstObedience)
    (asymmetric : ∀ a b, earlier a b → ¬ earlier b a) :
    ¬ earlier firstObedience infusion := asymmetric infusion firstObedience orderOfGrace

/-- II-II.104.3, ad 3. Aquinas distinguishes the class of optional goods from duties such as love of God. A duty in the latter class cannot be omitted on the same principle that applies to a freely chosen work. -/
theorem permission_to_omit_an_optional_good_for_obedience_does_not_extend_to_goods_that_bind_without_exception
    {A : Type}
    (necessary mayOmitForObedience : A → Prop)
    (loveOfGod optionalWork : A)
    (obligatory : necessary loveOfGod)
    (boundary : ∀ a, necessary a → ¬ mayOmitForObedience a)
    (optionalCase : mayOmitForObedience optionalWork) :
    (¬ mayOmitForObedience loveOfGod) ∧ mayOmitForObedience optionalWork := ⟨boundary loveOfGod obligatory, optionalCase⟩

end Aquinas.FreeChoiceTheObjectOfObedienceAndItsRankDisputed
