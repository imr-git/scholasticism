import Scholasticism.Aquinas.RepaymentVoluntarinessAndRationalAppetiteDisputed

namespace Aquinas.LegalJusticeAndTheGoodOfTheCommunityDisputed

/-- II-II.58.5, arg. 1. The objection appeals to the coordination of the four virtues in Wisdom 8 and understands generality as that of a genus over its species. -/
theorem a_member_listed_alongside_its_peers_in_wisdom_eight_cannot_be_their_genus_on_the_objectors_division
    {V : Type}
    (coordinate genusOf : V → V → Prop)
    (justice temperance : V)
    (wisdom : coordinate justice temperance)
    (levelOfDivision : ∀ x y, coordinate x y → ¬ genusOf x y) :
    ¬ genusOf justice temperance := levelOfDivision justice temperance wisdom

/-- II-II.58.5, arg. 2. The objection compares justice with temperance and fortitude. The proof isolates the necessary uniformity premise. -/
theorem the_objection_from_the_other_cardinal_virtues_requires_generality_to_be_uniform_across_all_four
    {V : Type}
    (cardinal general : V → Prop)
    (justice temperance : V)
    (status : cardinal justice ∧ cardinal temperance)
    (comparison : ∀ x y, cardinal x → cardinal y → general x → general y)
    (limit : ¬ general temperance) :
    ¬ general justice := fun h => limit (comparison justice temperance status.1 status.2 h)

/-- II-II.58.5, arg. 3. The objection divides sins by their immediate term and transfers that division to the extent of justice. -/
theorem excluding_self_regarding_deeds_from_all_order_to_others_would_leave_a_domain_outside_justice
    {A : Type}
    (selfRegarding concernsOthers reachedByJustice : A → Prop)
    (deed : A)
    (exampleGiven : selfRegarding deed)
    (exclusion : ∀ a, selfRegarding a → ¬ concernsOthers a)
    (scope : ∀ a, reachedByJustice a → concernsOthers a) :
    ¬ reachedByJustice deed := fun h => exclusion deed exampleGiven (scope deed h)

/-- II-II.58.5, s. c.. The contrary quotes the Ethics. The body interprets the scope of every virtue through direction to the common good. -/
theorem aristotles_every_virtue_formula_extends_to_acts_of_distinct_virtues_under_their_legal_ordering
    {V A : Type}
    (actOf : A → V → Prop)
    (referableToCommonGood : A → Prop)
    (first second : V)
    (firstAct secondAct : A)
    (different : first ≠ second)
    (properActs : actOf firstAct first ∧ actOf secondAct second)
    (scope : ∀ a v, actOf a v → referableToCommonGood a) :
    first ≠ second ∧ referableToCommonGood firstAct ∧ referableToCommonGood secondAct := ⟨different, scope firstAct first properActs.1, scope secondAct second properActs.2⟩

/-- II-II.58.5, ad 1. Aquinas restricts the enumeration to justice taken as a special virtue. The distinction is compatible with a general direction of acts. -/
theorem special_justice_can_take_its_place_among_cardinal_virtues_while_general_justice_directs_their_acts
    {V A : Type}
    (listed : V → Prop)
    (actOf : A → V → Prop)
    (legalDirection : A → Prop)
    (particularJustice : V)
    (payment : A)
    (wisdom : listed particularJustice)
    (specificAct : actOf payment particularJustice)
    (commonEnd : ∀ a v, actOf a v → legalDirection a) :
    listed particularJustice ∧ legalDirection payment := ⟨wisdom, commonEnd payment particularJustice specificAct⟩

/-- II-II.58.5, ad 2. The earlier account of the subject of justice supplies Aquinas’s distinction between sensitive appetite for particulars and the intellectual appetite that can reach a universal good. -/
theorem a_good_requiring_rational_comparison_exceeds_the_range_of_appetite_confined_to_the_sensible
    {P O : Type}
    (reaches : P → O → Prop)
    (sensible : O → Prop)
    (senseAppetite : P)
    (commonGood : O)
    (rangeOfSense : ∀ x, reaches senseAppetite x → sensible x)
    (universality : ¬ sensible commonGood) :
    ¬ reaches senseAppetite commonGood := Aquinas.JusticeAsVirtue.a_relational_object_requires_the_appetite_informed_by_reason reaches sensible senseAppetite commonGood rangeOfSense universality

/-- II-II.58.5, ad 3. Aquinas distinguishes the immediate term of an action from a further ordering to the common good. He reads First John 3 in this general sense of iniquity. -/
theorem a_self_regarding_action_can_fall_under_legal_justice_through_its_further_order_to_the_common_good
    {A V : Type}
    (properTo : A → V → Prop)
    (servesCommonGood legalJustice : A → Prop)
    (act : A)
    (virtue : V)
    (particularOffice : properTo act virtue)
    (endOfLaw : servesCommonGood act)
    (direction : ∀ a, servesCommonGood a → legalJustice a) :
    properTo act virtue ∧ legalJustice act := Aquinas.JusticeAsVirtue.legal_justice_can_direct_an_act_of_another_virtue_to_the_common_good properTo servesCommonGood legalJustice act virtue particularOffice endOfLaw direction

/-- II-II.58.6, arg. 1. The objection construes Aristotle’s account as introducing a distinction of descriptions applied to one underlying habit. -/
theorem identity_in_essence_follows_if_aristotles_different_account_of_being_names_two_descriptions_of_one_habit
    {N H : Type}
    (denotes : N → H)
    (virtueName legalName : N)
    (habit : H)
    (firstReading : denotes virtueName = habit)
    (secondReading : denotes legalName = habit) :
    denotes virtueName = denotes legalName := firstReading.trans secondReading.symm

/-- II-II.58.6, arg. 2. The objector rules out the status of part and assumes everything distinct from the whole in essence is a part. -/
theorem aristotles_whole_virtue_claim_entails_essential_identity_only_on_the_objectors_exhaustion_of_whole_and_part
    {V : Type}
    (isPart identicalInEssence : V → Prop)
    (legalJustice : V)
    (ethics : ¬ isPart legalJustice)
    (division : ∀ v, ¬ identicalInEssence v → isPart v) :
    identicalInEssence legalJustice := Classical.byContradiction (fun h => ethics (division legalJustice h))

/-- II-II.58.6, arg. 3. Aquinas’s objector distinguishes the eliciting habit from the end to which the act is directed, using temperance ordered to divine good. -/
theorem adding_a_further_end_to_a_temperate_deed_can_leave_its_eliciting_habit_the_same
    {A H E : Type}
    (elicitedBy : A → H)
    (furtherEnd : A → E)
    (temperance : H)
    (divineGood : E)
    (deed : A)
    (habit : elicitedBy deed = temperance)
    (ordering : furtherEnd deed = divineGood) :
    ∃ a, elicitedBy a = temperance ∧ furtherEnd a = divineGood := ⟨deed, habit, ordering⟩

/-- II-II.58.6, arg. 4. The objection treats a good of the part left unordered to the whole as purposeless, then excludes purposelessness from virtuous acts. -/
theorem excluding_purposeless_virtuous_acts_would_entail_their_common_ordering_given_the_objectors_rule_about_goods_of_parts
    {A : Type}
    (virtuous commonOrder purposeless : A → Prop)
    (parts : ∀ a, ¬ commonOrder a → purposeless a)
    (virtue : ∀ a, virtuous a → ¬ purposeless a) :
    ∀ a, virtuous a → commonOrder a := fun a ha => Classical.byContradiction (fun hn => virtue a ha (parts a hn))

/-- II-II.58.6, s. c.. The contrary draws on Aristotle’s contrast between virtue in private affairs and the virtue of the good citizen. -/
theorem private_virtue_without_competence_in_civic_affairs_refutes_simple_coextension_of_the_two_dispositions
    {P : Type}
    (privateVirtue civicVirtue : P → Prop)
    (person : P)
    (aristotle : privateVirtue person ∧ ¬ civicVirtue person) :
    ¬ (∀ p, privateVirtue p ↔ civicVirtue p) := fun h => aristotle.2 ((h person).1 aristotle.1)

/-- II-II.58.6, ad 1. This single source heading answers objections one and two jointly. The commanded virtue can receive the name of legal justice in respect of its act’s ordering. -/
theorem the_habit_performing_an_act_remains_identifiable_when_the_act_is_named_from_legal_justices_direction
    {A H : Type}
    (elicitingHabit : A → H)
    (commanded calledLegal : A → Prop)
    (deed : A)
    (temperance : H)
    (sourceOfAct : elicitingHabit deed = temperance)
    (direction : commanded deed)
    (denomination : ∀ a, commanded a → calledLegal a) :
    elicitingHabit deed = temperance ∧ calledLegal deed := ⟨sourceOfAct, denomination deed direction⟩

/-- II-II.58.6, ad 3. The reply accepts the comparison with temperance at the level of the commanded virtue as it is named from the higher end. -/
theorem one_can_predicate_legal_justice_of_the_commanded_deed_while_distinguishing_its_two_ends
    {A E : Type}
    (immediateEnd furtherEnd : A → E)
    (calledLegal : A → Prop)
    (action : A)
    (denomination : calledLegal action)
    (orderedEnds : immediateEnd action ≠ furtherEnd action) :
    ∃ a, calledLegal a ∧ immediateEnd a ≠ furtherEnd a := ⟨action, denomination, orderedEnds⟩

/-- II-II.58.6, ad 4. Aquinas argues from the difference of proper ends to the distinction between the superior directing habit and a virtue reaching its own proper end. -/
theorem legal_justices_common_formal_end_distinguishes_it_from_the_virtue_commanded_toward_that_end
    {V E : Type}
    (formalEnd : V → E)
    (legalJustice particularVirtue : V)
    (endsDiffer : formalEnd legalJustice ≠ formalEnd particularVirtue) :
    legalJustice ≠ particularVirtue := Aquinas.JusticeAsVirtue.generality_of_direction_need_not_be_identity_of_every_habit formalEnd legalJustice particularVirtue endsDiffer

end Aquinas.LegalJusticeAndTheGoodOfTheCommunityDisputed
