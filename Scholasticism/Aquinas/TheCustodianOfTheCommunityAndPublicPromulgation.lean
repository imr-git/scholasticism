import Scholasticism.Aquinas.AStandardInReasonAndTheCommonEndOfAction

namespace Aquinas.TheCustodianOfTheCommunityAndPublicPromulgation

/-- I-II.90.3, arg. 1. Paul’s phrase in Romans 2 can be applied to a Gentile doing the things of the law. The objector extends the predicate to authorship of the rule. -/
theorem the_gentiles_being_a_law_to_themselves_entails_self_legislation_only_under_the_reading_of_an_active_lawmaker
    {P : Type}
    (gentile : P)
    (doesByNature lawToSelf authorsRule : P → Prop)
    (case : doesByNature gentile)
    (romans : ∀ p, doesByNature p → lawToSelf p)
    (reading : ∀ p, lawToSelf p → authorsRule p) :
    authorsRule gentile := reading gentile (romans gentile case)

/-- I-II.90.3, ad 1. The following verse of Romans identifies a work of law written in hearts. Applying the earlier distinction of the regulating principle and its participant, Aquinas finds a received order within someone without the public legislative office. -/
theorem the_work_written_in_the_heart_can_make_a_subject_a_law_to_himself_by_participation_in_anothers_order
    {X : Type}
    (standard writingInHeart : X)
    (directs : X → X → Prop)
    (rationalStandard sharesName conveysOffice : X → Prop)
    (participation : directs standard writingInHeart)
    (rational : rationalStandard standard)
    (derivative : ∀ r x, rationalStandard r → directs r x → sharesName x)
    (recipient : ¬ rationalStandard writingInHeart)
    (office : ¬ conveysOffice writingInHeart) :
    (sharesName writingInHeart ∧ standard ≠ writingInHeart) ∧ ¬ (∀ x, sharesName x → conveysOffice x) := by
  have participationRule := Aquinas.AStandardInReasonAndTheCommonEndOfAction.the_measure_in_reason_and_the_inclination_in_the_measured_subject_give_two_senses_of_the_name_law standard writingInHeart directs rationalStandard sharesName participation rational derivative recipient
  exact ⟨⟨participationRule.1.2,participationRule.2.1⟩,fun all => office (all writingInHeart participationRule.1.2)⟩

/-- I-II.90.3, arg. 2. Aristotle assigns the formation of virtue to the legislator. A private person can encourage virtue too. The inference relies on a converse which would give each such adviser legislative competence. -/
theorem sharing_the_legislators_purpose_of_fostering_virtue_confers_his_office_only_if_the_end_alone_determines_the_power
    {P : Type}
    (citizen legislator : P)
    (canLegislate promotesVirtue : P → Prop)
    (office : canLegislate legislator)
    (endRule : ∀ p, canLegislate p → promotesVirtue p)
    (citizenAct : promotesVirtue citizen)
    (convertEnd : ∀ p q, promotesVirtue p → promotesVirtue q → canLegislate q → canLegislate p) :
    canLegislate citizen := convertEnd citizen legislator citizenAct (endRule legislator office) office

/-- I-II.90.3, ad 2. Aquinas distinguishes exhortation that may go unheeded from the public competence to impose a binding order. The difference concerns authority to bind and does not deny the private person’s capacity to exhort. -/
theorem private_admonition_can_pursue_virtue_while_lacking_the_public_authority_required_for_enforceable_law
    {P : Type}
    (advisor : P)
    (exhorts publicAuthority makesLaw : P → Prop)
    (counsel : exhorts advisor)
    (privateCitizen : ¬ publicAuthority advisor)
    (authority : ∀ p, makesLaw p → publicAuthority p) :
    (exhorts advisor ∧ ¬ makesLaw advisor) ∧ ¬ (∀ p, exhorts p → makesLaw p) := by
  have h := fun l => privateCitizen (authority advisor l)
  exact ⟨⟨counsel,h⟩,fun all => h (all advisor counsel)⟩

/-- I-II.90.3, arg. 3. The objector transfers a prerogative of the ruler of a city to a governor of a household by an analogy of offices. The required transfer is a premise. -/
theorem the_householders_authority_over_the_home_reaches_legislation_if_every_governing_role_has_the_citys_public_power
    {P C : Type}
    (prince householder : P)
    (city household : C)
    (governs legislatesFor : P → C → Prop)
    (politics : governs prince city ∧ legislatesFor prince city)
    (domestic : governs householder household)
    (analogy : ∀ p q c d, governs p c → legislatesFor p c → governs q d → legislatesFor q d) :
    legislatesFor householder household := analogy prince householder city household politics.1 politics.2 domestic

/-- I-II.90.3, ad 3. Aquinas’s Aristotelian premise places the household within the city. Household regulations bind within that limited office. The scope needed for law strictly described concerns care of the complete community. -/
theorem a_household_rule_can_have_authority_within_a_part_without_constituting_law_for_the_complete_community
    {P C : Type}
    (householder : P)
    (house city : C)
    (care makesRules legislates : P → C → Prop)
    (household : care householder house)
    (scope : ¬ care householder city)
    (domestic : ∀ p c, care p c → makesRules p c)
    (civic : ∀ p, legislates p city → care p city) :
    (makesRules householder house ∧ ¬ legislates householder city) ∧ house ≠ city := ⟨⟨domestic householder house household,fun h => scope (civic householder h)⟩,fun e => scope (e ▸ household)⟩

/-- I-II.90.3, s. c.. The cited definition in Isidore as transmitted by Gratian identifies an ordinance of the people. The universal claim that any private individual can legislate fails in a case lacking authority to speak in the people’s name. -/
theorem isidores_ordinance_of_the_people_supplies_a_public_premise_that_ordinary_membership_does_not_satisfy_alone
    {P : Type}
    (person : P)
    (enacts authorsPublicAct speaksForPeople : P → Prop)
    (definition : ∀ p, enacts p → authorsPublicAct p)
    (representation : ∀ p, authorsPublicAct p → speaksForPeople p)
    (privatePerson : ¬ speaksForPeople person) :
    ¬ enacts person ∧ ¬ (∀ p, enacts p) := by
  have h := fun e => privatePerson (representation person (definition person e))
  exact ⟨h,fun all => h (all person)⟩

/-- I-II.90.4, arg. 1. The objection exhibits natural law as the proposed counterexample. What must be denied is every mode of promulgation, including natural knowledge. -/
theorem natural_law_would_disprove_the_necessity_of_promulgation_if_it_lacked_every_form_of_promulgation
    {N : Type}
    (natural : N)
    (legal promulgated : N → Prop)
    (standing : legal natural)
    (absence : ¬ promulgated natural) :
    (∃ n, legal n ∧ ¬ promulgated n) ∧ ¬ (∀ n, legal n → promulgated n) := ⟨⟨natural,standing,absence⟩,fun all => absence (all natural standing)⟩

/-- I-II.90.4, ad 1. According to the reply God gives natural law to be known through its insertion in human minds. Once promulgation is understood by making the rule known, this is an instance of the required communication. -/
theorem implantation_for_natural_knowledge_supplies_a_means_of_promulgation_without_a_human_herald
    {N : Type}
    (natural : N)
    (implanted naturallyKnowable publiclyGiven : N → Prop)
    (divineGift : implanted natural)
    (access : ∀ n, implanted n → naturallyKnowable n)
    (communication : ∀ n, naturallyKnowable n → publiclyGiven n) :
    (naturallyKnowable natural ∧ publiclyGiven natural) ∧ ¬ (∀ n, implanted n → ¬ publiclyGiven n) := by
  have knows := access natural divineGift
  have h := communication natural knows
  exact ⟨⟨knows,h⟩,fun all => all natural divineGift h⟩

/-- I-II.90.4, arg. 2. The objection reasons from subjects who are bound despite absence from the announcement. Its direct consequence concerns attendance, and a further identification would be required to reach promulgation itself. -/
theorem obligation_of_an_absent_person_disproves_the_requirement_of_personal_presence_at_an_announcement
    {P : Type}
    (absent : P)
    (bound present : P → Prop)
    (subject : bound absent)
    (absence : ¬ present absent) :
    ¬ (∀ p, bound p → present p) := fun rule => absence (rule absent subject)

/-- I-II.90.4, ad 2. The reply explicitly allows both actual notice and the possibility of receiving notice after promulgation. The formal deduction gives the actual-notice branch and the more general accessibility rule. -/
theorem a_person_absent_from_the_original_proclamation_can_be_bound_through_the_rule_reaching_him_by_others
    {P : Type}
    (absent : P)
    (present hearsThroughOthers accessible bound : P → Prop)
    (promulgated : Prop)
    (published : promulgated)
    (absence : ¬ present absent)
    (relayed : hearsThroughOthers absent)
    (notice : ∀ p, hearsThroughOthers p → accessible p)
    (reach : ∀ p, promulgated → accessible p → bound p) :
    (accessible absent ∧ bound absent ∧ ¬ present absent) ∧ ¬ (∀ p, bound p → present p) := by
  have h := notice absent relayed
  have b := reach absent published h
  exact ⟨⟨h,b,absence⟩,fun all => absence (all absent b)⟩

/-- I-II.90.4, arg. 3. A future case is bound, although the person addressing it was absent when the announcement was made. The objection’s difficulty follows if original presence is the only allowable form of access. -/
theorem a_law_for_future_matters_conflicts_with_announcement_to_present_hearers_if_the_act_of_announcement_exhausts_legal_access
    {P : Type}
    (futurePerson : P)
    (bound attended : P → Prop)
    (needsAnnouncement : Prop)
    (futureCase : bound futurePerson ∧ ¬ attended futurePerson)
    (immediateOnly : needsAnnouncement → ∀ p, bound p → attended p) :
    ¬ needsAnnouncement := fun h => futureCase.2 (immediateOnly h futurePerson futureCase.1)

/-- I-II.90.4, ad 3. Writing preserves the norm beyond the original announcement, so a later reader can receive access to the same ordinance. Isidore’s wordplay ties the written law to reading. -/
theorem the_continuity_of_a_written_law_can_extend_the_effect_of_promulgation_to_a_later_reader
    {T N : Type}
    (now later : T)
    (statute : N)
    (announced onRecord accessible : N → T → Prop)
    (institution : announced statute now)
    (inscription : ∀ n t, announced n t → onRecord n t)
    (preservation : ∀ n, onRecord n now → onRecord n later)
    (reading : ∀ n t, onRecord n t → accessible n t)
    (laterTime : now ≠ later) :
    (announced statute now ∧ accessible statute later) ∧ now ≠ later := ⟨⟨institution,reading statute later (preservation statute (inscription statute now institution))⟩,laterTime⟩

/-- I-II.90.4, s. c.. Gratian’s first clause grounds Aquinas’s counterauthority. The following clause in Gratian speaks of customary confirmation. A case where the determinate act is complete before reception tests the difference. -/
theorem gratians_institution_by_promulgation_and_confirmation_by_usage_mark_two_distinct_juridical_questions
    {T : Type}
    (publication reception : T)
    (promulgated approvedByUse instituted confirmedByUse : T → Prop)
    (published : promulgated publication)
    (custom : approvedByUse reception)
    (notYet : ¬ approvedByUse publication)
    (firstClause : ∀ t, promulgated t → instituted t)
    (secondClause : ∀ t, approvedByUse t → confirmedByUse t)
    (scope : ∀ t, confirmedByUse t → approvedByUse t) :
    (instituted publication ∧ ¬ confirmedByUse publication) ∧ confirmedByUse reception ∧ publication ≠ reception := ⟨⟨firstClause publication published,fun h => notYet (scope publication h)⟩,secondClause reception custom,fun e => notYet (e ▸ custom)⟩

end Aquinas.TheCustodianOfTheCommunityAndPublicPromulgation
