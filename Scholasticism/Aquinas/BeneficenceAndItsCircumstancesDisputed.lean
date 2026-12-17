import Scholasticism.Aquinas.SufferingCompassionAndMercyDisputed
import Scholasticism.Aquinas.CharityAndBeneficence

namespace Aquinas.BeneficenceAndItsCircumstancesDisputed

/-- II-II.31.1, arg. 1. The objection distinguishes loving God from conferring a needed good upon him. The proof shows what fails if loving someone always entails benefitting that same recipient. -/
theorem jobs_question_about_giving_to_god_challenges_an_unrestricted_direction_from_love_to_doing_a_benefit
    {P : Type}
    (loves canBenefit : P → P → Prop)
    (human god : P)
    (charity : loves human god)
    (job : ¬ canBenefit human god) :
    ¬ (∀ a b, loves a b → canBenefit a b) := fun h => job (h human god charity)

/-- II-II.31.1, arg. 2. The objection takes the giving of gifts as the province of liberality and infers that the act cannot also be attributed to charity. -/
theorem attributing_a_gift_to_liberality_excludes_charity_only_if_the_virtue_attribution_is_unique
    {H A : Type}
    (actOf : A → H → Prop)
    (gift : A)
    (liberality charity : H)
    (giving : actOf gift liberality)
    (difference : liberality ≠ charity)
    (exclusive : ∀ a h k, actOf a h → actOf a k → h = k) :
    ¬ actOf gift charity := fun h => difference (exclusive gift liberality charity giving h)

/-- II-II.31.1, arg. 3. The objection divides gifts between what justice requires and what is given freely, which it assigns to mercy. The proof records the classification obtained under those identifications. -/
theorem the_division_into_due_and_free_gifts_classifies_the_gift_without_itself_excluding_a_general_account_of_beneficence
    {A : Type}
    (given due just merciful : A → Prop)
    (division : ∀ a, given a → due a ∨ ¬ due a)
    (owedCase : ∀ a, given a → due a → just a)
    (freeCase : ∀ a, given a → ¬ due a → merciful a) :
    ∀ a, given a → just a ∨ merciful a := fun a h => (division a h).elim (fun d => Or.inl (owedCase a h d)) (fun d => Or.inr (freeCase a h d))

/-- II-II.31.1, s. c.. The opposing argument uses Ethics IX about working good for friends together with the classification of charity as friendship. -/
theorem aristotles_act_of_doing_good_to_a_friend_applies_to_charity_as_friendship
    {H A : Type}
    (friendship : H → Prop)
    (actOf : A → H → Prop)
    (charity : H)
    (benefitingFriend : A)
    (charityFriendship : friendship charity)
    (aristotle : ∀ h, friendship h → actOf benefitingFriend h) :
    actOf benefitingFriend charity := aristotle charity charityFriendship

/-- II-II.31.1, ad 1. Aquinas reads Dionysius on higher and lower as grounding two different actions. He attributes honor to the human response and beneficence to the giver. -/
theorem love_in_a_relation_of_dependence_can_generate_honor_in_one_direction_and_provision_in_the_other
    {P : Type}
    (dependsOn honors providesFor : P → P → Prop)
    (human god : P)
    (order : dependsOn human god)
    (conversion : ∀ x y, dependsOn x y → honors x y)
    (provision : ∀ x y, dependsOn x y → providesFor y x) :
    honors human god ∧ providesFor god human := ⟨conversion human god order, provision human god order⟩

/-- II-II.31.1, ad 2. The outgoing good bears on friendship. The lingering attachment to wealth bears on liberality. The single gift can therefore receive different judgments under those descriptions. -/
theorem a_gift_made_to_help_a_friend_can_be_given_while_the_giver_still_wishes_to_keep_it
    {A : Type}
    (aidsFriend reluctantToPart fullyLiberal : A → Prop)
    (gift : A)
    (outward : aidsFriend gift)
    (inward : reluctantToPart gift)
    (liberty : ∀ a, fullyLiberal a → ¬ reluctantToPart a) :
    ∃ a, aidsFriend a ∧ ¬ fullyLiberal a := ⟨gift, outward, fun h => liberty gift h inward⟩

/-- II-II.31.1, ad 3. The reply separates good in general, a debt as such, and relief from misery. Its predicates may coincide in an act meeting a debt to someone in need. -/
theorem debt_and_relief_of_misery_supply_further_reasons_applicable_to_the_good_of_the_same_recipient
    {A : Type}
    (benefits due relievesNeed charitable just merciful : A → Prop)
    (act : A)
    (circumstances : benefits act ∧ due act ∧ relievesNeed act)
    (love : ∀ a, benefits a → charitable a)
    (justice : ∀ a, due a → just a)
    (mercy : ∀ a, relievesNeed a → merciful a) :
    charitable act ∧ just act ∧ merciful act := ⟨love act circumstances.1, justice act circumstances.2.1, mercy act circumstances.2.2⟩

/-- II-II.31.2, arg. 1. The objection couples Augustine’s practical limit with the principle that virtue does not prescribe what is impossible. -/
theorem augustines_limit_on_reaching_every_recipient_challenges_an_unconditional_duty_to_help_all_at_once
    {P : Type}
    (reachable mustAssistNow : P → Prop)
    (distant : P)
    (limit : ¬ reachable distant)
    (possibility : ∀ p, mustAssistNow p → reachable p) :
    ¬ (∀ p, mustAssistNow p) := fun h => limit (possibility distant (h distant))

/-- II-II.31.2, arg. 2. The objection reads Sirach 12 as forbidding assistance to a sinner and appeals to the existence of sinners. -/
theorem the_restrictive_reading_of_sirach_excludes_a_universal_duty_under_the_same_description
    {P : Type}
    (sinner mayAssist : P → Prop)
    (person : P)
    (caseOfSin : sinner person)
    (reading : ∀ p, sinner p → ¬ mayAssist p) :
    ¬ (∀ p, mayAssist p) := fun h => reading person caseOfSin (h person)

/-- II-II.31.2, arg. 3. The objection quotes First Corinthians 13 and gives examples of aid which it regards as illicit under particular descriptions. -/
theorem an_illicit_form_of_assistance_challenges_a_rule_permitting_every_benefit_to_every_person
    {A : Type}
    (aidsSomeone wrongful actOfCharity : A → Prop)
    (act : A)
    (aid : aidsSomeone act)
    (allegedWrong : wrongful act)
    (paul : ∀ a, actOfCharity a → ¬ wrongful a) :
    ¬ (∀ a, aidsSomeone a → actOfCharity a) := fun h => paul act (h act aid) allegedWrong

/-- II-II.31.2, s. c.. The argument uses Paul’s phrase “while we have time” with the command to work good toward all. -/
theorem galatians_links_a_universal_range_of_recipients_with_a_condition_on_opportunity
    {P S : Type}
    (opportunity shouldHelp : P → S → Prop)
    (recipient : P)
    (occasion : S)
    (occasionGiven : opportunity recipient occasion)
    (galatians : ∀ p s, opportunity p s → shouldHelp p s) :
    shouldHelp recipient occasion := galatians recipient occasion occasionGiven

/-- II-II.31.2, ad 1. The reply allows a future case for any person and prayer for all in common. The earlier restricted-opportunity result supplies a present case of goodwill without assistance. -/
theorem universal_readiness_and_the_absence_of_a_particular_help_at_present_are_consistent
    {P : Type}
    (goodwill opportunity assisted : P → Prop)
    (distant : P)
    (readiness : ∀ p, goodwill p)
    (lack : ¬ opportunity distant)
    (feasibility : ∀ p, assisted p → opportunity p) :
    goodwill distant ∧ ¬ assisted distant := Aquinas.CharityAndBeneficence.general_beneficence_is_exercised_under_concrete_opportunities goodwill opportunity assisted distant readiness lack feasibility

/-- II-II.31.2, ad 2. Aquinas restricts the reference to sinners in Sirach by distinguishing aid that sustains a person from assistance that encourages a fault. -/
theorem preserving_a_persons_nature_and_fostering_a_fault_present_different_objects_for_assistance
    {A : Type}
    (supportsNature fostersFault fittingHelp : A → Prop)
    (food inducement : A)
    (relief : supportsNature food)
    (encouragement : fostersFault inducement)
    (duty : ∀ a, supportsNature a → fittingHelp a)
    (wrong : ∀ a, fostersFault a → ¬ fittingHelp a) :
    fittingHelp food ∧ ¬ fittingHelp inducement := ⟨duty food relief, wrong inducement encouragement⟩

/-- II-II.31.2, ad 3. The reply mentions food and drink in urgent need while retaining a qualification about the order of justice. The theorem states the case where subsistence assistance is due under that qualification. -/
theorem a_disciplinary_restriction_on_some_benefits_does_not_determine_emergency_subsistence_aid_by_itself
    {A : Type}
    (restricted urgentSubsistence justlyPermitted shouldOffer : A → Prop)
    (withheld food : A)
    (ordinary : restricted withheld)
    (need : urgentSubsistence food)
    (justice : justlyPermitted food)
    (care : ∀ a, urgentSubsistence a → justlyPermitted a → shouldOffer a) :
    restricted withheld ∧ shouldOffer food := ⟨ordinary, care food need justice⟩

/-- II-II.31.3, arg. 1. The objection reads Luke 14 as directing the host to needy strangers rather than relatives. The proof takes this case against a uniform rule for invitations. -/
theorem the_invitation_to_the_poor_in_luke_supplies_a_case_against_unconditional_precedence_for_kin
    {P : Type}
    (closer invitedBefore : P → P → Prop)
    (relative guest : P)
    (family : closer relative guest)
    (reading : invitedBefore guest relative)
    (asymmetry : ∀ x y, invitedBefore x y → ¬ invitedBefore y x) :
    ¬ (∀ x y, closer x y → invitedBefore x y) := Aquinas.CharityAndBeneficence.extreme_need_can_override_the_usual_priority_of_kinship closer invitedBefore relative guest family reading asymmetry

/-- II-II.31.3, arg. 2. The objection’s historical example concerns a public obligation owed to a fellow citizen. The proof isolates the comparison between roles. -/
theorem a_competing_public_office_challenges_a_uniform_order_of_assistance_by_family_relation
    {P O : Type}
    (priority : O → P → P → Prop)
    (relative fellowCitizen : P)
    (kinship publicOffice : O)
    (privateRole : priority kinship relative fellowCitizen)
    (commonRole : priority publicOffice fellowCitizen relative)
    (asymmetry : ∀ k x y, priority k x y → ¬ priority k y x) :
    kinship ≠ publicOffice := Aquinas.CharityAndOrder.the_office_of_a_relationship_can_change_which_claim_is_prior priority relative fellowCitizen kinship publicOffice privateRole commonRole asymmetry

/-- II-II.31.3, arg. 3. The objection calls repayment to a benefactor a debt and uses the precedence of repayment over gratuitous giving. -/
theorem classifying_repayment_of_any_benefit_as_a_strict_debt_would_assign_it_priority_over_a_free_gift
    {A : Type}
    (strictDebt freeGift : A → Prop)
    (prior : A → A → Prop)
    (repayment familyGift : A)
    (classification : strictDebt repayment)
    (gift : freeGift familyGift)
    (justice : ∀ a b, strictDebt a → freeGift b → prior a b) :
    prior repayment familyGift := justice repayment familyGift classification gift

/-- II-II.31.3, arg. 4. The objection joins Second Corinthians 12 to the earlier ranking of parents. The prior result distinguishes the two relations it invokes. -/
theorem the_direction_of_parental_provision_can_differ_from_the_direction_of_filial_honor
    {P : Type}
    (owesHonor owesProvision : P → P → Prop)
    (isParent : P → P → Prop)
    (adult child : P)
    (origin : isParent adult child)
    (reverence : ∀ p c, isParent p c → owesHonor c p)
    (care : ∀ p c, isParent p c → owesProvision p c) :
    owesHonor child adult ∧ owesProvision adult child := Aquinas.OfficesKinshipAndGenerationDisputed.honor_due_to_an_origin_and_provision_due_to_its_recipient_run_in_opposite_directions owesHonor owesProvision isParent adult child origin reverence care

/-- II-II.31.3, s. c.. Augustine names proximity through place, time or another opportunity. The comparison is conditional on the relevant opportunity. -/
theorem augustines_rule_of_proximity_chooses_between_available_recipients_when_not_everyone_can_be_helped
    {P : Type}
    (opportunityPriority aidPriority : P → P → Prop)
    (one other : P)
    (circumstance : opportunityPriority one other)
    (augustine : ∀ x y, opportunityPriority x y → aidPriority x y) :
    aidPriority one other := augustine one other circumstance

/-- II-II.31.3, ad 1. Aquinas distinguishes the intention of being invited back from generosity. He makes the priority of kin conditional on other things being equal and leaves mixed degrees of need and nearness to prudence. -/
theorem a_stranger_in_greater_need_can_reverse_the_ordinary_comparison_of_invitations
    {P : Type}
    (closer helpedFirst : P → P → Prop)
    (relative stranger : P)
    (kinship : closer relative stranger)
    (need : helpedFirst stranger relative)
    (direction : ∀ x y, helpedFirst x y → ¬ helpedFirst y x) :
    ¬ (∀ x y, closer x y → helpedFirst x y) := Aquinas.CharityAndBeneficence.extreme_need_can_override_the_usual_priority_of_kinship closer helpedFirst relative stranger kinship need direction

/-- II-II.31.3, ad 2. The reply distinguishes helping a private person under that description from serving the good of the community through a member. -/
theorem a_service_to_a_fellow_member_can_be_directed_to_the_common_good_of_the_community
    {A : Type}
    (assistsMember servesCommonGood merelyPrivate : A → Prop)
    (service : A)
    (recipient : assistsMember service)
    (endGood : servesCommonGood service)
    (distinction : ∀ a, servesCommonGood a → ¬ merelyPrivate a) :
    ∃ a, assistsMember a ∧ ¬ merelyPrivate a := ⟨service, recipient, distinction service endGood⟩

/-- II-II.31.3, ad 3. The reply distinguishes entrusted or borrowed property from a moral debt of gratitude. The proof treats the ordinary case and leaves exceptional urgent need and competing claims to the prudential judgment that Aquinas specifies. -/
theorem returning_what_belongs_to_another_and_repaying_gratitude_have_different_titles
    {A : Type}
    (belongsToCreditor debtOfGratitude availableForGift : A → Prop)
    (deposit favor : A)
    (property : belongsToCreditor deposit)
    (gratitude : debtOfGratitude favor)
    (title : ∀ a, belongsToCreditor a → ¬ availableForGift a) :
    ¬ availableForGift deposit ∧ debtOfGratitude favor := ⟨title deposit property, gratitude⟩

/-- II-II.31.3, ad 4. The reply takes parental benefits as the reason for a filial obligation in extreme need. The earlier case of urgent filial provision states the inference. -/
theorem a_parents_urgent_need_can_make_provision_due_from_the_child_despite_the_ordinary_direction_of_provision
    {P : Type}
    (receivedFrom mustProvide : P → P → Prop)
    (inNeed : P → Prop)
    (child parent : P)
    (benefit : receivedFrom child parent)
    (urgency : inNeed parent)
    (debt : ∀ c p, receivedFrom c p → inNeed p → mustProvide c p) :
    mustProvide child parent := Aquinas.OfficesKinshipAndGenerationDisputed.urgent_need_and_a_received_benefit_can_make_provision_by_a_child_due_to_a_parent receivedFrom mustProvide inNeed child parent benefit urgency debt

/-- II-II.31.4, arg. 1. The objection cites Matthew’s two imperatives. It treats distinction of commanded acts as establishing distinction of the habits directing them. -/
theorem separate_commands_for_love_and_beneficence_would_require_separate_habits_only_through_an_injectivity_assumption
    {A H : Type}
    (habitOf : A → H)
    (loving helping : A)
    (differentActs : loving ≠ helping)
    (oneActPerHabit : ∀ a b, habitOf a = habitOf b → a = b) :
    habitOf loving ≠ habitOf helping := fun h => differentActs (oneActPerHabit loving helping h)

/-- II-II.31.4, arg. 2. The objector names theft and robbery as specific harms and infers that the contrary beneficence must be its own virtue. -/
theorem an_individual_vice_opposing_an_act_implies_a_special_virtue_only_under_a_pairing_assumption
    {A : Type}
    (specialVice separateVirtue : A → Prop)
    (opposed : A → A → Prop)
    (harm benefit : A)
    (vice : specialVice harm)
    (contrary : opposed harm benefit)
    (pairing : ∀ a b, specialVice a → opposed a b → separateVirtue b) :
    separateVirtue benefit := pairing harm benefit vice contrary

/-- II-II.31.4, arg. 3. The objection counts kinds of benefits and contrasts the unity of charity. Its inference depends on distinct material cases requiring distinct habits. -/
theorem many_kinds_of_benefits_would_give_many_kinds_of_habit_only_if_classification_of_acts_controlled_classification_of_habits
    {A K H : Type}
    (benefitKind : A → K)
    (habit : A → H)
    (giving teaching : A)
    (difference : benefitKind giving ≠ benefitKind teaching)
    (transfer : ∀ a b, habit a = habit b → benefitKind a = benefitKind b) :
    habit giving ≠ habit teaching := fun h => difference (transfer giving teaching h)

/-- II-II.31.4, s. c.. The opposing argument treats benefiting as the execution of goodwill and makes the distinction of inward and outward acts compatible with one virtue. -/
theorem external_execution_of_interior_goodwill_can_share_its_habit_through_the_formal_good
    {A G K : Type}
    (formalGood : A → G)
    (habitKind : A → K)
    (willing doing : A)
    (execution : formalGood willing = formalGood doing)
    (specification : ∀ a b, formalGood a = formalGood b → habitKind a = habitKind b) :
    habitKind willing = habitKind doing := Aquinas.CharityAndBeneficence.the_general_good_of_a_friend_is_one_formal_object_for_love_and_beneficence formalGood habitKind willing doing execution specification

/-- II-II.31.4, ad 1. Aquinas locates the precepts at the level of acts. The proof takes two distinct commanded acts directed by the same habit and refutes the proposed injectivity. -/
theorem the_same_habit_can_direct_two_distinct_acts_each_governed_by_its_own_precept
    {A H : Type}
    (commanded : A → Prop)
    (habit : A → H)
    (love gift : A)
    (twoPrecepts : commanded love ∧ commanded gift)
    (different : love ≠ gift)
    (oneHabit : habit love = habit gift) :
    ¬ (∀ a b, commanded a → commanded b → habit a = habit b → a = b) := fun h => different (h love gift twoPrecepts.1 twoPrecepts.2 oneHabit)

/-- II-II.31.4, ad 2. The reply groups harms under hatred insofar as they are evil and allows more specific kinds of harm to be traced to special vices. -/
theorem the_general_description_of_harm_and_its_more_specific_descriptions_can_both_apply_to_one_act
    {A : Type}
    (harmsNeighbor opposedToLove actOfSpecialVice : A → Prop)
    (theft : A)
    (harm : harmsNeighbor theft)
    (vice : actOfSpecialVice theft)
    (general : ∀ a, harmsNeighbor a → opposedToLove a) :
    opposedToLove theft ∧ actOfSpecialVice theft := ⟨general theft harm, vice⟩

/-- II-II.31.4, ad 3. The third reply refers to the preceding distinction. The proof admits distinct kinds of benefit and derives identity of habit from their common formal object. -/
theorem different_material_benefits_may_fall_under_one_formal_reason_for_goodwill
    {A K G H : Type}
    (kind : A → K)
    (formalGood : A → G)
    (habitKind : A → H)
    (one other : A)
    (variety : kind one ≠ kind other)
    (shared : formalGood one = formalGood other)
    (specification : ∀ a b, formalGood a = formalGood b → habitKind a = habitKind b) :
    kind one ≠ kind other ∧ habitKind one = habitKind other := ⟨variety, Aquinas.CharityAndBeneficence.the_general_good_of_a_friend_is_one_formal_object_for_love_and_beneficence formalGood habitKind one other shared specification⟩

end Aquinas.BeneficenceAndItsCircumstancesDisputed
