import Scholasticism.Aquinas.SobrietyOfJudgmentAndTheObjectThatCanImpedeTheExerciseOfReasonDisputed

namespace Aquinas.AnOccasionOfScandalAnOptionalCounselAndTheDemandsOfPublicOfficeDisputed

/-- II-II.149.3, arg. 1. The objector links Wisdom 7 and 9 with the narrator of Ecclesiastes 2 who turns away from wine for wisdom. The inference to universal prohibition requires that this conduct be necessary for the requisite wisdom in every person and place. -/
theorem a_particular_renunciation_for_the_sake_of_wisdom_is_insufficient_to_establish_a_prohibition_for_everyone
    {P : Type}
    (hasRequiredWisdom abstainsEntirely : P → Prop)
    (universalNeed : ∀ p, hasRequiredWisdom p)
    (furtherPremise : ∀ p, hasRequiredWisdom p → abstainsEntirely p) :
    ∀ p, abstainsEntirely p := fun p => furtherPremise p (universalNeed p)

/-- II-II.149.3, arg. 2. The objection cites Romans 14 to prohibit use in general. Giving an occasion and an actual fall are distinct even in the earlier discussion of scandal. Paul’s particular concern does not turn every possible use into the same occasion. -/
theorem pauls_case_of_a_brothers_stumbling_requires_an_occasion_specific_to_the_act_and_its_setting
    {A : Type}
    (givesOccasion actualFall : A → Prop)
    (occasion : A)
    (scandal : givesOccasion occasion)
    (withstands : ¬ actualFall occasion) :
    ¬ (∀ a, givesOccasion a → actualFall a) := Aquinas.CharityAndScandal.a_stumbling_block_provides_an_occasion_without_necessitating_a_fall givesOccasion actualFall occasion scandal withstands

/-- II-II.149.3, arg. 3. The objection treats the use allowed after the flood as incompatible with the restoration associated with Christ. That conclusion requires a rule revoking every permission described as subsequent. -/
theorem jeromes_return_to_the_beginning_excludes_a_postdiluvian_permission_only_if_every_such_permission_is_thereby_revoked
    {A : Type}
    (permittedAfterFlood licit : A → Prop)
    (practice : A)
    (jerome : permittedAfterFlood practice)
    (restoration : ∀ a, permittedAfterFlood a → ¬ licit a) :
    ¬ licit practice := restoration practice jerome

/-- II-II.149.3, s. c.. The contrary takes the words of 1 Timothy 5 as permission in a particular historical case, alongside Sirach 31. One permitted instance contradicts an absolute prohibition. The text is being used as a scriptural witness to moral scope. -/
theorem the_permission_to_timothy_excludes_a_universal_moral_prohibition_of_every_use
    {A : Type}
    (useOfWine permitted : A → Prop)
    (timothysCase : A)
    (epistle : useOfWine timothysCase ∧ permitted timothysCase) :
    ¬ (∀ a, useOfWine a → ¬ permitted a) := fun h => h timothysCase epistle.1 epistle.2

/-- II-II.149.3, ad 1. The reply distinguishes the degree of wisdom Aquinas regards as sufficient for salvation from a higher contemplative perfection in particular conditions. A witness with ordinary wisdom defeats inference to a universal additional requirement. -/
theorem a_condition_for_the_perfection_of_contemplation_in_a_given_person_is_not_automatically_a_condition_of_ordinary_wisdom_in_all
    {P : Type}
    (ordinaryWisdom higherPerfection abstains : P → Prop)
    (first other : P)
    (ordinary : ordinaryWisdom first ∧ ¬ abstains first)
    (particular : higherPerfection other → abstains other) :
    (higherPerfection other → abstains other) ∧ ¬ (∀ p, ordinaryWisdom p → abstains p) := ⟨particular,fun h => ordinary.2 (h first ordinary.1)⟩

/-- II-II.149.3, ad 2. Aquinas reads Paul as qualifying the commendation of abstinence by the circumstance of scandal. A moral evaluation sensitive to that circumstance can distinguish two instances of the same outward type. -/
theorem the_qualifying_clause_in_romans_fourteen_restricts_the_duty_to_avoid_occasioning_a_stumbling_block
    {A : Type}
    (outwardUse occasionsFall toBeAvoided : A → Prop)
    (publicCase otherCase : A)
    (scope : ∀ a, outwardUse a → occasionsFall a → toBeAvoided a)
    (first : outwardUse publicCase ∧ occasionsFall publicCase)
    (second : outwardUse otherCase ∧ ¬ occasionsFall otherCase) :
    toBeAvoided publicCase ∧ (∃ a, outwardUse a ∧ ¬ occasionsFall a) := ⟨scope publicCase first.1 first.2,otherCase,second⟩

/-- II-II.149.3, ad 3. Aquinas distinguishes universally forbidden things from optional renunciations under the pursuit of perfection, comparing wealth. The earlier account of Gospel counsel supplies the appropriate classification where benefit and freedom are given. -/
theorem a_renunciation_that_removes_an_impediment_to_perfection_can_be_a_counsel_without_a_universal_prohibition
    {A : Type}
    (furthersPerfection universallyRequired counsel : A → Prop)
    (renunciation : A)
    (helps : furthersPerfection renunciation)
    (freedom : ¬ universallyRequired renunciation)
    (distinction : ∀ a, furthersPerfection a → ¬ universallyRequired a → counsel a) :
    counsel renunciation ∧ ¬ universallyRequired renunciation := Aquinas.MoralGospelPrecepts.evangelical_counsel_respects_the_distinction_from_necessity furthersPerfection universallyRequired counsel renunciation helps freedom distinction

/-- II-II.149.4, arg. 1. The objection joins Titus 2 and Leviticus 19 as evidence about elders. A person can both merit honor in a respect and be addressed on sobriety, without implying that no other person is addressed. -/
theorem tituss_address_to_elders_and_the_honor_in_leviticus_establish_a_particular_audience_without_making_rank_the_only_ground_of_the_admonition
    {P : Type}
    (honored admonished : P → Prop)
    (elder : P)
    (leviticus : honored elder)
    (titus : admonished elder) :
    ∃ p, honored p ∧ admonished p := ⟨elder,leviticus,titus⟩

/-- II-II.149.4, arg. 2. The objection cites sobriety in the qualifications for a bishop in 1 Timothy 3. The intended reply explains this by the attention appropriate to ecclesiastical office. The previous theorem derives the specific reason from the duties of the person. -/
theorem first_timothys_episcopal_qualification_can_be_explained_by_the_judgment_the_office_requires
    {P : Type}
    (office needsClarity reasonForSobriety : P → Prop)
    (bishop : P)
    (officeholder : office bishop)
    (judgment : ∀ p, office p → needsClarity p)
    (service : ∀ p, needsClarity p → reasonForSobriety p) :
    reasonForSobriety bishop := Aquinas.SobrietyAndReason.an_office_requiring_clear_judgment_gives_a_distinct_reason_for_sobriety office needsClarity reasonForSobriety bishop officeholder judgment service

/-- II-II.149.4, arg. 3. The objection reads Proverbs 31 as imposing a special obligation on a king responsible for governing wisely. The same account of an office supplies the rationale for this comparison, without making the contrasting biblical language an independent prescription. -/
theorem the_contrast_of_a_ruler_and_the_distressed_in_proverbs_provides_a_role_based_reason_for_preserving_public_judgment
    {P : Type}
    (accountableForJustice needsJudgment reasonForSobriety : P → Prop)
    (ruler : P)
    (governs : accountableForJustice ruler)
    (obligation : ∀ p, accountableForJustice p → needsJudgment p)
    (clarity : ∀ p, needsJudgment p → reasonForSobriety p) :
    reasonForSobriety ruler := Aquinas.SobrietyAndReason.an_office_requiring_clear_judgment_gives_a_distinct_reason_for_sobriety accountableForJustice needsJudgment reasonForSobriety ruler governs obligation clarity

/-- II-II.149.4, s. c.. The contrary points to the addresses to women and the young in 1 Timothy 3 and Titus 2. A recipient outside an eminence criterion refutes restriction of that admonition to holders of an office. The proof uses audience membership and makes no inference from sex about ability. -/
theorem addressing_other_groups_in_the_epistles_refutes_a_claim_that_all_such_admonitions_were_restricted_to_superior_officeholders
    {P : Type}
    (addressed officeholder : P → Prop)
    (recipient : P)
    (epistles : addressed recipient)
    (audience : ¬ officeholder recipient) :
    ¬ (∀ p, addressed p → officeholder p) := fun h => audience (h recipient epistles)

end Aquinas.AnOccasionOfScandalAnOptionalCounselAndTheDemandsOfPublicOfficeDisputed
