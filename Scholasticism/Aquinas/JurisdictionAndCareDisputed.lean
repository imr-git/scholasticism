import Scholasticism.Aquinas.KindsAndDisputationDisputed

namespace Aquinas.JurisdictionAndCareDisputed

/-- II-II.10.9, arg. 1. The objection cites First Corinthians 10 on sharing a meal and Chrysostom’s account of the permission. -/
theorem pauls_permission_to_accept_an_invitation_supplies_a_counterexample_to_a_universal_ban_on_contact
    {A : Type}
    (association permissible : A → Prop)
    (sharedMeal : A)
    (tableFellowship : association sharedMeal)
    (paulinePermission : permissible sharedMeal) :
    ¬ (∀ a, association a → ¬ permissible a) := fun h => h sharedMeal tableFellowship paulinePermission

/-- II-II.10.9, arg. 2. The objection applies Paul’s question in First Corinthians 5 about judging those outside the church. -/
theorem a_penalty_requiring_jurisdiction_cannot_be_applied_to_an_outsider_on_the_same_membership_ground
    {P : Type}
    (outsider withinJurisdiction subjectToMembershipPenalty : P → Prop)
    (person : P)
    (outside : outsider person)
    (limit : ∀ p, outsider p → ¬ withinJurisdiction p)
    (requirement : ∀ p, subjectToMembershipPenalty p → withinJurisdiction p) :
    ¬ subjectToMembershipPenalty person := fun h => limit person outside (requirement person h)

/-- II-II.10.9, arg. 3. The objection appeals to the accepted existence of a medieval service relation and the speech required to give directions. The inference concerns the minimum communication it presupposes. -/
theorem a_relation_requiring_spoken_instruction_presupposes_some_communication
    {R : Type}
    (givesInstructions involvesCommunication : R → Prop)
    (task : R)
    (direction : givesInstructions task)
    (speech : ∀ r, givesInstructions r → involvesCommunication r) :
    ∃ r, givesInstructions r ∧ involvesCommunication r := ⟨task, direction, speech task direction⟩

/-- II-II.10.9, s. c.. The counterauthority juxtaposes Deuteronomy 7 with a gloss on Leviticus. The passage supplies a historically specific restriction in tension with the unrestricted permission in the objections. -/
theorem the_scope_of_the_cited_prohibition_in_deuteronomy_includes_a_named_covenant
    {A : Type}
    (amongCovenantsNamed prohibitedInText : A → Prop)
    (pact : A)
    (named : amongCovenantsNamed pact)
    (deuteronomy : ∀ a, amongCovenantsNamed a → prohibitedInText a) :
    ∃ a, amongCovenantsNamed a ∧ prohibitedInText a := ⟨pact, named, deuteronomy pact named⟩

/-- II-II.10.9, ad 1. Aquinas explains the command by the danger named in its own wording and the historical situation of Israel entering the land. -/
theorem the_reason_given_for_the_deuteronomic_command_is_indexed_to_its_original_audience
    {C : Type}
    (addressedCommunity facesNamedRisk reasonApplies : C → Prop)
    (ancientIsrael : C)
    (audience : addressedCommunity ancientIsrael)
    (contextualRisk : facesNamedRisk ancientIsrael)
    (textualGround : ∀ c, addressedCommunity c → facesNamedRisk c → reasonApplies c) :
    reasonApplies ancientIsrael := textualGround ancientIsrael audience contextualRisk

/-- II-II.10.9, ad 2. Aquinas distinguishes the spiritual penalty from temporal matters over which he attributes some medieval jurisdiction; the first prohibition uses the earlier membership result. -/
theorem the_limit_on_spiritual_jurisdiction_survives_the_distinction_between_temporal_and_spiritual_matters
    {P : Type}
    (member underSpiritualJudgment subjectToSpiritualExclusion : P → Prop)
    (person : P)
    (outside : ¬ member person)
    (jurisdiction : ∀ p, underSpiritualJudgment p → member p)
    (penalPremise : ∀ p, subjectToSpiritualExclusion p → underSpiritualJudgment p) :
    ¬ subjectToSpiritualExclusion person := Aquinas.FaithUnbelief.prior_membership_limits_the_penal_argument member underSpiritualJudgment subjectToSpiritualExclusion person outside jurisdiction penalPremise

/-- II-II.10.9, ad 3. Aquinas reasons from a proposed ordinary direction of influence in a historical household arrangement and then considers an exception. The reading tracks the qualification and does not estimate probabilities. -/
theorem a_comparative_expectation_does_not_exclude_a_particular_countervailing_case
    {C : Type}
    (usualExpectation exceptionalRisk : C → Prop)
    (first second : C)
    (ordinary : usualExpectation first)
    (exceptionSeen : exceptionalRisk second)
    (distinction : ∀ c, exceptionalRisk c → ¬ usualExpectation c) :
    (∃ c, usualExpectation c) ∧ ¬ (∀ c, usualExpectation c) := ⟨⟨first, ordinary⟩, fun h => distinction second exceptionSeen (h second)⟩

/-- II-II.10.10, arg. 1. The objection reads First Timothy and First Peter as addressing believers in existing relations with unconverted superiors. -/
theorem the_apostolic_addresses_to_household_members_presuppose_the_relation_described
    {P : Type}
    (believer sharesFaith : P → Prop)
    (underCivilAuthority : P → P → Prop)
    (person superior : P)
    (recipient : believer person)
    (household : underCivilAuthority person superior)
    (historicalContext : ¬ sharesFaith superior) :
    ∃ p q, believer p ∧ underCivilAuthority p q ∧ ¬ sharesFaith q := ⟨person, superior, recipient, household, historicalContext⟩

/-- II-II.10.10, arg. 2. The objection cites Philippians 4 on believers in Caesar’s household and assumes that household members were under the emperor’s authority. -/
theorem the_greeting_from_caesars_household_supplies_a_case_of_an_existing_civil_relation
    {P : Type}
    (believer inImperialHousehold underEmperor : P → Prop)
    (namedBeliever : P)
    (philippians : believer namedBeliever ∧ inImperialHousehold namedBeliever)
    (historicalHousehold : ∀ p, inImperialHousehold p → underEmperor p) :
    ∃ p, believer p ∧ underEmperor p := ⟨namedBeliever, philippians.1, historicalHousehold namedBeliever philippians.2⟩

/-- II-II.10.10, arg. 3. The objection compares the craftsperson’s assistant to broader service and extends the permission covering a special work. -/
theorem the_analogy_from_a_crafts_assistant_to_a_general_superior_depends_on_an_extension_of_scope
    {R : Type}
    (particularService comprehensiveAuthority permissible : R → Prop)
    (craft broader : R)
    (startingPoint : particularService craft ∧ permissible craft)
    (secondRelation : comprehensiveAuthority broader)
    (analogy : ∀ x y, particularService x → permissible x → comprehensiveAuthority y → permissible y) :
    permissible broader := analogy craft broader startingPoint.1 startingPoint.2 secondRelation

/-- II-II.10.10, s. c.. The counterauthority compares the authority to judge with Paul’s admonition concerning lawsuits in First Corinthians 6. -/
theorem a_judicial_requirement_excludes_an_office_only_where_the_relevant_judgment_is_excluded
    {P : Type}
    (holdsRelevantOffice competentToJudge : P → Prop)
    (candidate : P)
    (jurisdiction : ∀ p, holdsRelevantOffice p → competentToJudge p)
    (disputedReading : ¬ competentToJudge candidate) :
    ¬ holdsRelevantOffice candidate := fun h => disputedReading (jurisdiction candidate h)

/-- II-II.10.10, ad 1. The reply refers to the distinction in the respondeo between an existing relation and creation of a new title. -/
theorem a_prior_civil_title_can_continue_under_the_human_ground_that_supports_it
    {T : Type}
    (groundAfter validAfter : T → Prop)
    (title : T)
    (priorRelation : groundAfter title)
    (humanTitle : ∀ t, groundAfter t → validAfter t) :
    ∃ t, validAfter t ∧ groundAfter t := Aquinas.FaithUnbelief.an_existing_title_can_survive_a_change_of_confession groundAfter validAfter title priorRelation humanTitle

/-- II-II.10.10, ad 2. Aquinas identifies Caesar’s authority as antecedent to the conversion of particular members and mentions aid provided by Christians in the household. -/
theorem a_change_in_the_religion_of_one_household_member_does_not_itself_change_a_preexisting_office
    {T P : Type}
    (titlePersists : T → Prop)
    (converted memberCanAidOthers : P → Prop)
    (post : T)
    (person : P)
    (priorAuthority : titlePersists post)
    (conversion : converted person)
    (benefit : memberCanAidOthers person) :
    titlePersists post ∧ ∃ p, converted p ∧ memberCanAidOthers p := ⟨priorAuthority, person, conversion, benefit⟩

/-- II-II.10.10, ad 3. The reply distinguishes the limited scope of an artisan’s assistance from the much broader scope historically claimed for civil rule or servitude. -/
theorem delegation_for_a_particular_task_does_not_amount_to_control_over_a_whole_life
    {T : Type}
    (underParticularTask underGeneralRule : T → Prop)
    (craftWork anotherMatter : T)
    (limited : underParticularTask craftWork)
    (outsideCraft : ¬ underParticularTask anotherMatter)
    (broad : underGeneralRule anotherMatter) :
    underParticularTask craftWork ∧ ¬ (∀ t, underGeneralRule t ↔ underParticularTask t) := ⟨limited, fun h => outsideCraft ((h anotherMatter).1 broad)⟩

/-- II-II.10.11, arg. 1. The objection reads a gloss on Romans 1 as equating permission with assent when an official is able to prohibit an act. -/
theorem equating_deliberate_nonintervention_with_consent_creates_the_first_objection_to_toleration
    {A : Type}
    (canPrevent allows endorses : A → Prop)
    (practice : A)
    (power : canPrevent practice)
    (allowance : allows practice)
    (proposedEquivalence : ∀ a, canPrevent a → allows a → endorses a) :
    endorses practice := proposedEquivalence practice power allowance

/-- II-II.10.11, arg. 2. The objection invokes a gloss on Galatians and reports historical action against pagan worship, then extends that response by analogy to Jewish observance. -/
theorem the_proposed_analogy_between_two_rites_requires_a_separate_rule_transferring_a_legal_response
    {R : Type}
    (comparedInGloss : R → R → Prop)
    (historicallyProhibited : R → Prop)
    (first second : R)
    (analogy : comparedInGloss first second)
    (reportedTreatment : historicallyProhibited first)
    (transfer : ∀ r s, comparedInGloss r s → historicallyProhibited r → historicallyProhibited s) :
    historicallyProhibited second := transfer first second analogy reportedTreatment

/-- II-II.10.11, arg. 3. The objection compares the faults previously discussed with offenses that medieval law punished and assumes that greater theological gravity transfers the same legal response. -/
theorem moving_from_a_rank_of_faults_to_a_uniform_civil_response_requires_an_enforcement_premise
    {F : Type}
    (graver : F → F → Prop)
    (legallyRestricted : F → Prop)
    (earlier disputed : F)
    (comparison : graver disputed earlier)
    (law : legallyRestricted earlier)
    (transfer : ∀ f g, graver f g → legallyRestricted g → legallyRestricted f) :
    legallyRestricted disputed := transfer disputed earlier comparison law

/-- II-II.10.11, s. c.. Aquinas cites Gregory’s instruction permitting Jewish communities to celebrate their traditional festivals. -/
theorem gregorys_protection_of_jewish_festivals_supplies_a_counterexample_to_a_general_ban
    {R : Type}
    (jewishFestival permittedUnderInstruction : R → Prop)
    (observance : R)
    (traditional : jewishFestival observance)
    (gregory : ∀ r, jewishFestival r → permittedUnderInstruction r) :
    ¬ (∀ r, jewishFestival r → ¬ permittedUnderInstruction r) := fun h => h observance traditional (gregory observance traditional)

/-- II-II.10.11, ad arg.. Aquinas refers the objections back to the respondeo’s reasoning about goods lost by suppressing a practice. His account of the historical witness is a premise of this reading. -/
theorem toleration_can_preserve_a_good_borne_by_a_practice_under_the_historical_testimony_premise
    {W : Type}
    (observance historicalWitness : W → Prop)
    (condition : W)
    (dependence : ∀ w, historicalWitness w → observance w)
    (lossOfPractice : ¬ observance condition) :
    ¬ historicalWitness condition := Aquinas.FaithUnbelief.preventing_a_practice_can_remove_a_good_dependent_on_it observance historicalWitness condition dependence lossOfPractice

/-- II-II.10.12, arg. 1. The objection cites a marital case in First Corinthians and tries to transfer the consequence for a bond to the different case of parental authority. -/
theorem transfer_from_the_consent_of_adult_spouses_to_children_requires_an_analogy_about_agency
    {R : Type}
    (canChangeOnOwnAssent : R → Prop)
    (marriedAdult youngChild : R)
    (adultConsent : canChangeOnOwnAssent marriedAdult)
    (proposedTransfer : canChangeOnOwnAssent marriedAdult → canChangeOnOwnAssent youngChild) :
    canChangeOnOwnAssent youngChild := proposedTransfer adultConsent

/-- II-II.10.12, arg. 2. The objection moves from urgency of aid to a conclusion about an outsider’s action, requiring a rule transferring authorization across the two dangers. -/
theorem ranking_two_dangers_does_not_itself_establish_an_outsiders_right_to_intervene
    {D : Type}
    (moreSerious : D → D → Prop)
    (outsiderAuthorized : D → Prop)
    (spiritual temporal : D)
    (ranking : moreSerious spiritual temporal)
    (ordinaryAid : outsiderAuthorized temporal)
    (disputedTransfer : ∀ d e, moreSerious d e → outsiderAuthorized e → outsiderAuthorized d) :
    outsiderAuthorized spiritual := disputedTransfer spiritual temporal ranking ordinaryAid

/-- II-II.10.12, arg. 3. The objection asserts a medieval civil status and assumes that the asserted civil power extends without restriction to the child. The reply contests the second premise. -/
theorem a_claim_to_civil_rule_would_imply_unlimited_familial_authority_only_if_distinct_domains_were_collapsed
    {R : Type}
    (civilClaim unlimitedParentalPower : R → Prop)
    (ruler : R)
    (historicalAllegation : civilClaim ruler)
    (unlimitedScope : ∀ r, civilClaim r → unlimitedParentalPower r) :
    unlimitedParentalPower ruler := unlimitedScope ruler historicalAllegation

/-- II-II.10.12, arg. 4. The objection appeals to the priority of the divine source of the soul. An inference from that priority to human administration requires an additional premise. -/
theorem a_childs_dependence_on_god_does_not_by_itself_identify_the_person_authorized_to_act
    {P : Type}
    (dependsOnGod outsiderAuthorized : P → Prop)
    (child : P)
    (creation : dependsOnGod child)
    (disputedHumanAuthority : ∀ p, dependsOnGod p → outsiderAuthorized p) :
    outsiderAuthorized child := disputedHumanAuthority child creation

/-- II-II.10.12, arg. 5. The objection applies Ezekiel’s account of a negligent watchman by analogy to sacramental care, presupposing who is charged with acting. -/
theorem the_watchmans_omission_argument_requires_that_the_duty_is_entrusted_to_the_person_in_question
    {P : Type}
    (entrusted omitted liableForOmission : P → Prop)
    (watchman : P)
    (office : entrusted watchman)
    (omission : omitted watchman)
    (responsibility : ∀ p, entrusted p → omitted p → liableForOmission p) :
    liableForOmission watchman := responsibility watchman office omission

/-- II-II.10.12, s. c.. The opposing authority takes baptism against the parents’ will in this case as injury to their right of care. -/
theorem a_general_prohibition_of_injury_rules_out_violating_the_parental_claim_assumed_in_the_argument
    {A : Type}
    (injuresCareRight permissible : A → Prop)
    (unauthorizedAct : A)
    (injury : injuresCareRight unauthorizedAct)
    (justice : ∀ a, permissible a → ¬ injuresCareRight a) :
    ¬ permissible unauthorizedAct := fun h => justice unauthorizedAct h injury

/-- II-II.10.12, ad 1. Aquinas locates the decisive difference in the use of reason and distinguishes a later free choice from an earlier time before its exercise. -/
theorem the_capacity_for_ones_own_assent_distinguishes_the_case_of_the_spouse_from_the_young_child
    {P : Type}
    (canAssentIndependently : P → Prop)
    (spouse youngChild : P)
    (adultAgency : canAssentIndependently spouse)
    (beforeReason : ¬ canAssentIndependently youngChild) :
    spouse ≠ youngChild := fun h => beforeReason (h ▸ adultAgency)

/-- II-II.10.12, ad 2. The reply argues that even an intended rescue must respect the order of justice and applies this to the child under parental care. -/
theorem the_desire_to_protect_a_child_does_not_remove_the_condition_of_rightful_care
    {A : Type}
    (seeksBenefit respectsCareRight permissible : A → Prop)
    (unauthorizedAct : A)
    (motive : seeksBenefit unauthorizedAct)
    (violation : ¬ respectsCareRight unauthorizedAct)
    (justice : ∀ a, permissible a → respectsCareRight a) :
    ∃ a, seeksBenefit a ∧ ¬ permissible a := ⟨unauthorizedAct, motive, fun h => violation (justice unauthorizedAct h)⟩

/-- II-II.10.12, ad 3. Aquinas distinguishes the civil jurisdiction claimed by a ruler from the natural and divine order that limits it. -/
theorem civil_authority_does_not_supersede_the_natural_order_of_parental_care
    {R : Type}
    (civilAuthority mayOverrideNaturalCare subjectToNaturalRight : R → Prop)
    (ruler : R)
    (historicalOffice : civilAuthority ruler)
    (limit : subjectToNaturalRight ruler)
    (justice : ∀ r, subjectToNaturalRight r → ¬ mayOverrideNaturalCare r) :
    ¬ (∀ r, civilAuthority r → mayOverrideNaturalCare r) := fun h => justice ruler limit (h ruler historicalOffice)

/-- II-II.10.12, ad 4. The reply understands parental reason and responsibility as the natural order governing a child before independent assent. -/
theorem before_independent_reason_a_childs_religious_care_is_mediated_by_the_parents
    {P : Type}
    (beforeReason entrustedToParents requiresParentalDirection : P → Prop)
    (child : P)
    (stage : beforeReason child)
    (naturalCare : ∀ p, beforeReason p → entrustedToParents p)
    (administration : ∀ p, entrustedToParents p → requiresParentalDirection p) :
    requiresParentalDirection child := administration child (naturalCare child stage)

/-- II-II.10.12, ad 5. Aquinas points to Ezekiel’s appointment of a watchman and distinguishes the responsibility borne by parents in the disputed case. -/
theorem accountability_for_the_watchmans_omission_cannot_be_transferred_without_the_responsible_office
    {P : Type}
    (entrustedToWatch culpableForWatchmansOmission : P → Prop)
    (outsider : P)
    (notAppointed : ¬ entrustedToWatch outsider)
    (office : ∀ p, culpableForWatchmansOmission p → entrustedToWatch p) :
    ¬ culpableForWatchmansOmission outsider := fun h => notAppointed (office outsider h)

end Aquinas.JurisdictionAndCareDisputed
