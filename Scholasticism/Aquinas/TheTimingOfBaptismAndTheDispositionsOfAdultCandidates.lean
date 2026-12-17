import Scholasticism.Aquinas.TheObligationToSeekBaptismAndTheAbsenceOfItsOutwardAct

namespace Aquinas.TheTimingOfBaptismAndTheDispositionsOfAdultCandidates

/-- III.68.3, arg. 1. The objection treats Leo’s Easter and Pentecost provision as an exhaustive rule on time. Under that premise a candidate outside both occasions must wait. -/
theorem leos_two_prescribed_seasons_would_require_every_candidate_to_wait_if_no_obligation_overrode_the_ordinary_calendar
    {D : Type}
    (today easter pentecost : D)
    (allowed : D → Prop)
    (calendarRule : ∀ d, allowed d → d = easter ∨ d = pentecost)
    (outside : today ≠ easter ∧ today ≠ pentecost) :
    ¬ allowed today := fun h => (calendarRule _ h).elim outside.1 outside.2

/-- III.68.3, ad 1. Aquinas explicitly excepts a danger of death and applies that rationale to infants. A rule restricted to the normal case remains consistent with a permitted other day. The rule is read as an ecclesiastical prescription of its period. -/
theorem the_emergency_exception_to_leos_two_seasons_is_compatible_with_the_calendar_for_ordinary_administration
    {D : Type}
    (today easter pentecost : D)
    (mayBaptizeNow : D → Prop)
    (outside : today ≠ easter ∧ today ≠ pentecost)
    (urgent : mayBaptizeNow today) :
    ¬ (∀ d, mayBaptizeNow d → d = easter ∨ d = pentecost) := fun all => (all _ urgent).elim outside.1 outside.2

/-- III.68.3, arg. 2. The objection cites the particular rule from Agde. It reaches a general requirement of waiting only by treating every candidate as subject to the rule’s stated circumstances. -/
theorem a_waiting_period_for_a_specific_group_of_candidates_does_not_on_its_own_fix_a_period_for_every_candidate
    {P : Type}
    (covered waits : P → Prop)
    (particular : ∀ p, covered p → waits p)
    (extension : ∀ p, covered p) :
    ∀ p, waits p := fun p => particular p (extension p)

/-- III.68.3, ad 2. Aquinas appeals to the qualifying continuation of the same canon. His text gives the historic council’s rule about converts from Judaism, and the exception applies even to a member of its specified group. The proof concerns the exception and does not assume the council’s generalization about that group. -/
theorem the_councils_own_exception_for_serious_illness_limits_the_waiting_rule_cited_in_the_objection
    {P : Type}
    (candidate : P)
    (covered ill mustWait : P → Prop)
    (caseGiven : covered candidate ∧ ill candidate)
    (exceptionGiven : ∀ p, ill p → ¬ mustWait p) :
    ¬ (∀ p, covered p → mustWait p) := fun all => exceptionGiven _ caseGiven.2 (all _ caseGiven.1)

/-- III.68.3, arg. 3. The objection ranks delay by the number of past offenses remitted and the gravity of faults after baptism. If a later date clears more faults and that single consideration determines preferability, the conclusion about delay follows. The reply introduces the preventive role of grace. -/
theorem counting_only_the_faults_already_committed_would_make_later_baptism_seem_preferable
    {T : Type}
    (early late : T)
    (clearsMore ranksAbove : T → T → Prop)
    (count : clearsMore late early)
    (soleMeasure : ∀ x y, clearsMore x y → ranksAbove x y) :
    ranksAbove late early := soleMeasure _ _ count

/-- III.68.3, ad 3. Aquinas reads 1 John 2 as first aiming that a person avoid sin and then providing an advocate if sin occurs. The earlier gift of grace may prevent a fault; the calculation based only on how many could later be forgiven ignores that good. -/
theorem the_prevention_of_a_future_fault_is_a_good_that_a_count_of_forgiven_past_faults_omits
    {T : Type}
    (early late : T)
    (preventsPossibleFault : T → Prop)
    (countsAsAdvantage : T → Prop)
    (earlyGift : preventsPossibleFault early)
    (delay : ¬ preventsPossibleFault late)
    (aim : ∀ t, preventsPossibleFault t → countsAsAdvantage t) :
    countsAsAdvantage early ∧ early ≠ late := ⟨aim _ earlyGift,fun eqn => delay (eqn ▸ earlyGift)⟩

/-- III.68.3, s. c.. Sirach cautions against successive postponements of conversion. The determination specifies children and adults differently. For a child unable to gain fuller instruction from the wait, the proposed pedagogical reason fails. Adult preparation can be warranted on other grounds. -/
theorem the_sirach_warning_agrees_with_the_absence_of_a_reason_to_wait_for_instruction_in_an_infant
    {P : Type}
    (infant : P)
    (waitForInstruction gainsInstruction : P → Prop)
    (capacity : ¬ gainsInstruction infant)
    (purpose : ∀ p, waitForInstruction p → gainsInstruction p) :
    ¬ waitForInstruction infant := Aquinas.Tertia.a_reason_to_wait_for_instruction_depends_on_the_capacity_to_gain_it P infant waitForInstruction gainsInstruction capacity purpose

/-- III.68.4, arg. 1. On the baptismal reading of Zechariah 13 the fountain is appointed to cleanse a sinner. To conclude that every person described by a past fault must now be admitted would treat that description alone as sufficient. -/
theorem zechariahs_open_fountain_gives_a_remedy_for_sinners_but_does_not_specify_their_present_attitude_in_the_description
    {P : Type}
    (persistent : P)
    (hasPastFault admitted : P → Prop)
    (fault : hasPastFault persistent)
    (unrestricted : ∀ p, hasPastFault p → admitted p) :
    admitted persistent := unrestricted _ fault

/-- III.68.4, ad 1. Aquinas distinguishes the person renouncing a past fault from the person resolved to continue in it. The distinction in the determination interprets the positive text: the need for cleansing is retained and the two present wills have different consequences for admission. -/
theorem the_prophecy_applies_to_the_penitent_sinner_without_entailing_the_admission_of_someone_resolved_to_persist
    {P : Type}
    (penitent persistent : P)
    (pastFault renounces firmInFault admitted : P → Prop)
    (change : pastFault penitent ∧ renounces penitent)
    (attachment : firmInFault persistent)
    (remedy : ∀ p, pastFault p → renounces p → admitted p)
    (obstacle : ∀ p, firmInFault p → ¬ admitted p) :
    admitted penitent ∧ ¬ admitted persistent := Aquinas.Tertia.past_fault_and_a_present_resolution_to_persist_affect_reception_differently P penitent persistent pastFault renounces firmInFault admitted change attachment remedy obstacle

/-- III.68.4, arg. 2. Matthew 9 describes the spiritual physician as coming for those who are ill. The objection identifies being in need of that physician with already being prepared for his particular outward remedy. The response distinguishes the time and mode of the physician’s action. -/
theorem the_physicians_coming_for_the_sick_would_imply_immediate_outward_administration_if_need_alone_fixed_its_time
    {P : Type}
    (candidate : P)
    (needsHealing immediatelyPrepared : P → Prop)
    (need : needsHealing candidate)
    (transfer : ∀ p, needsHealing p → immediatelyPrepared p) :
    immediatelyPrepared candidate := transfer _ need

/-- III.68.4, ad 2. Christ is said to work inwardly in preparing the will and outwardly through ministers in giving the rite. Aquinas requires the human minister to have some sign of conversion. A hidden preparation can thus precede the point at which ministry is warranted on the evidence available. -/
theorem the_inward_action_attributed_to_christ_can_precede_the_visible_sign_on_which_a_human_minister_relies
    {P : Type}
    (candidate : P)
    (inwardlyPrepared visibleSign authorizedNow : P → Prop)
    (caseGiven : inwardlyPrepared candidate ∧ ¬ visibleSign candidate)
    (ruleOfOffice : ∀ p, authorizedNow p → visibleSign p) :
    inwardlyPrepared candidate ∧ ¬ authorizedNow candidate := ⟨caseGiven.1,fun h => caseGiven.2 (ruleOfOffice _ h)⟩

/-- III.68.4, arg. 3. The objection calls the baptismal character a disposition toward grace and argues that assistance should not be withheld. This reaches unconditional administration only when every such aid is to be dispensed even against a fixed contrary will. -/
theorem calling_the_character_an_aid_yields_immediate_admission_only_if_every_possible_aid_must_be_given_under_every_disposition
    {P : Type}
    (candidate : P)
    (wouldReceiveAid shouldAdmit : P → Prop)
    (help : wouldReceiveAid candidate)
    (unrestricted : ∀ p, wouldReceiveAid p → shouldAdmit p) :
    shouldAdmit candidate := unrestricted _ help

/-- III.68.4, ad 3. Aquinas interprets Augustine On Faith and Works in distinguishing unformed faith from faith working through love. The fixed will to sin excludes the charity required for the salvific effect in this argument. He also invokes Damascene on the absence of divine compulsion to virtue. -/
theorem a_present_will_to_persist_in_fault_conflicts_with_the_charity_by_which_faith_is_formed
    {P : Type}
    (candidate : P)
    (hasFaith charity fixedWill receivesSavingEffect : P → Prop)
    (profession : hasFaith candidate)
    (resolve : fixedWill candidate)
    (incompatibility : ∀ p, fixedWill p → ¬ charity p)
    (fruit : ∀ p, receivesSavingEffect p → charity p) :
    hasFaith candidate ∧ ¬ receivesSavingEffect candidate := ⟨profession,fun h => incompatibility _ resolve (fruit _ h)⟩

/-- III.68.4, s. c.. The contrary authority distinguishes creation without the recipient’s action from justification requiring cooperation. For a person with the use of choice, an expressly contrary will defeats the conclusion that the mere application of the rite guarantees this effect. -/
theorem augustines_distinction_of_creation_and_justification_requires_the_adult_wills_cooperation_in_the_saving_effect
    {P : Type}
    (candidate : P)
    (cooperates justified : P → Prop)
    (contrary : ¬ cooperates candidate)
    (augustine : ∀ p, justified p → cooperates p) :
    ¬ justified candidate := fun h => contrary (augustine _ h)

/-- III.68.5, arg. 1. Ecclesiastes speaks of the divine judgment of all deeds. The objection assumes that the necessary satisfaction must be personally borne by the newly baptized person. The reply introduces satisfaction through another member of the same body. -/
theorem that_each_fault_receives_a_just_response_does_not_assign_an_additional_penal_work_to_the_recipient_without_a_rule_about_the_bearer
    {P : Type}
    (recipient : P)
    (faultPersonallyIncurred paysByOwnPenalty : P → Prop)
    (past : faultPersonallyIncurred recipient)
    (identityOfBearer : ∀ p, faultPersonallyIncurred p → paysByOwnPenalty p) :
    paysByOwnPenalty recipient := identityOfBearer _ past

/-- III.68.5, ad 1. Aquinas links Augustine on incorporation with Isaiah 53. Within his account of one body, an act of satisfaction can benefit another member. The determination’s deduction then rules out requiring a new penalty for the debt already discharged. -/
theorem membership_in_christ_supplies_the_relation_by_which_his_satisfaction_is_applied_to_the_recipient
    {P : Type}
    (candidate : P)
    (sharesSatisfaction discharged owesFurther : P → Prop)
    (membership : sharesSatisfaction candidate)
    (passion : ∀ p, sharesSatisfaction p → discharged p)
    (debt : ∀ p, discharged p → ¬ owesFurther p) :
    ¬ owesFurther candidate := Aquinas.Tertia.sufficient_satisfaction_through_christ_excludes_an_additional_penalty_as_a_price_of_baptism P candidate sharesSatisfaction discharged owesFurther membership passion debt

/-- III.68.5, arg. 2. The objection cites the function of satisfaction in removing occasions of fault and exercising justice. Moving from that function to an imposed penalty for a particular convert requires a rule that formation must use penal exercise. -/
theorem the_usefulness_of_penal_exercises_for_formation_does_not_imply_that_every_new_convert_ought_to_receive_them
    {P : Type}
    (candidate : P)
    (needsFormation mustReceivePenalty : P → Prop)
    (need : needsFormation candidate)
    (necessity : ∀ p, needsFormation p → mustReceivePenalty p) :
    mustReceivePenalty candidate := necessity _ need

/-- III.68.5, ad 2. The reply uses the image of milk in 1 Peter 2 and the disciples’ exemption from fasting in Matthew 9. The gentler exercise can already serve the formative purpose so the proposed necessity of penal work does not follow. -/
theorem a_beginner_can_receive_exercise_in_justice_without_an_imposed_penal_work
    {W : Type}
    (gentle : W)
    (formsInJustice penal : W → Prop)
    (exercise : formsInJustice gentle ∧ ¬ penal gentle) :
    ¬ (∀ w, formsInJustice w → penal w) := fun all => exercise.2 (all _ exercise.1)

/-- III.68.5, arg. 3. The objection begins with restitution to another person and compares the debt owed to God. Its inference requires that the function of repairing an ongoing injury be identical with that of a new punishment of a past sin. -/
theorem an_obligation_to_restore_a_neighbors_property_implies_a_new_penalty_to_god_only_if_the_two_requirements_are_of_one_kind
    {P : Type}
    (candidate : P)
    (owesRestitution owesPastPenalty : P → Prop)
    (injury : owesRestitution candidate)
    (parity : ∀ p, owesRestitution p → owesPastPenalty p) :
    owesPastPenalty candidate := parity _ injury

/-- III.68.5, ad 3. Aquinas regards retaining another person’s goods as a continuing wrong. Returning the goods then falls under ceasing to sin. The proof distinguishes that obligation from a new satisfaction imposed for a remitted fault. -/
theorem the_obligation_to_end_an_ongoing_injustice_can_remain_after_the_penalty_for_past_sins_is_discharged
    {P : Type}
    (recipient : P)
    (retainsAnothers owesRestitution owesPastPenalty : P → Prop)
    (retention : retainsAnothers recipient)
    (justice : ∀ p, retainsAnothers p → owesRestitution p)
    (remission : ¬ owesPastPenalty recipient) :
    owesRestitution recipient ∧ ¬ (∀ p, owesRestitution p → owesPastPenalty p) := by
  have restore := justice _ retention
  exact ⟨restore,fun all => remission (all _ restore)⟩

/-- III.68.5, s. c.. The Pauline commentary on Romans 11:29 is cited under Ambrose. Lombard IV.4 c.6 applies the same gloss to exterior satisfaction and reserves interior sorrow. His result identifies a change of debt across distinct stages even with prior remission of guilt. -/
theorem release_from_an_outstanding_debt_is_a_further_baptismal_benefit_even_when_guilt_was_already_remitted
    {T : Type}
    (before after : T)
    (remitted owesSatisfaction : T → Prop)
    (already : remitted before)
    (debt : owesSatisfaction before)
    (release : ¬ owesSatisfaction after) :
    remitted before ∧ before ≠ after := Lombard.new_baptismal_benefits_are_possible_for_one_whose_guilt_was_already_remitted before after remitted owesSatisfaction already debt release

/-- III.68.6, arg. 1. The objection invokes Matthew 3 and the superiority of Christ’s baptism. That priority by itself does not establish that an accompanying practice has the same purpose under both rites. -/
theorem the_confessions_reported_at_johns_baptism_establish_the_same_requirement_at_christs_only_if_every_preparatory_feature_carries_over
    {R : Type}
    (john christ : R)
    (confessionRequired : R → Prop)
    (morePerfect : R → R → Prop)
    (report : confessionRequired john)
    (rank : morePerfect christ john)
    (transfer : ∀ r s, morePerfect r s → confessionRequired s → confessionRequired r) :
    confessionRequired christ := transfer _ _ rank report

/-- III.68.6, ad 1. John’s penitential washing called for the kind of penance appropriate to the faults described. Aquinas argues that the forgiveness granted in Christ’s baptism without imposed penal satisfaction changes the role of the accompanying confession. -/
theorem the_different_relation_of_johns_washing_to_remission_explains_the_different_role_of_an_external_confession
    {R : Type}
    (john christ : R)
    (usesConfessionToSetPenance imposesPenalty : R → Prop)
    (johnsPractice : usesConfessionToSetPenance john)
    (functionGiven : ∀ r, usesConfessionToSetPenance r → imposesPenalty r)
    (christBaptism : ¬ imposesPenalty christ) :
    imposesPenalty john ∧ ¬ usesConfessionToSetPenance christ := ⟨functionGiven _ johnsPractice,fun h => christBaptism (functionGiven _ h)⟩

/-- III.68.6, arg. 2. Proverbs 28 associates mercy with confession and renunciation. To infer an itemized confession to a human minister one must add that this is the required kind of acknowledgment in every instance. -/
theorem the_proverb_about_acknowledging_faults_requires_special_external_confession_only_if_all_acknowledgment_has_that_form
    {P : Type}
    (receivesMercy acknowledges makesParticularConfession : P → Prop)
    (proverb : ∀ p, receivesMercy p → acknowledges p)
    (uniqueForm : ∀ p, acknowledges p → makesParticularConfession p) :
    ∀ p, receivesMercy p → makesParticularConfession p := fun p h => uniqueForm p (proverb p h)

/-- III.68.6, ad 2. Aquinas’s reading distinguishes interior confession to God, general exterior renunciation in the rite and a particular rehearsal of sins. A case with the first two and without the third refutes the proposed requirement of an itemized confession. -/
theorem inward_acknowledgment_and_the_general_renunciation_can_meet_the_stated_condition_without_an_itemized_confession
    {P : Type}
    (recipient : P)
    (inward generalRenunciation particular meetsCondition : P → Prop)
    (ordinary : inward recipient ∧ generalRenunciation recipient ∧ ¬ particular recipient)
    (sufficient : ∀ p, inward p → generalRenunciation p → meetsCondition p) :
    meetsCondition recipient ∧ ¬ (∀ p, meetsCondition p → particular p) := by
  have adequate := sufficient _ ordinary.1 ordinary.2.1
  exact ⟨adequate,fun all => ordinary.2.2 (all _ adequate)⟩

/-- III.68.6, arg. 3. Acts 2 enjoins repentance. The objection derives the necessity of confession as its part, taking the penance in the injunction as sacramental penance. The distinction of penance as virtue and sacrament is the disputed premise. -/
theorem a_part_of_the_sacrament_of_penance_would_be_required_before_baptism_if_the_required_inward_penance_had_to_be_that_sacrament
    {P : Type}
    (inwardPenance sacramentalPenance confession : P → Prop)
    (identification : ∀ p, inwardPenance p → sacramentalPenance p)
    (partOf : ∀ p, sacramentalPenance p → confession p) :
    ∀ p, inwardPenance p → confession p := fun p h => partOf p (identification p h)

/-- III.68.6, ad 3. The reply distinguishes the virtue of repentance required beforehand from the sacrament of penance. A candidate inwardly repentant without a prior particular confession illustrates the distinction under the baptismal preparation rule. -/
theorem the_inward_virtue_required_for_baptism_is_distinct_from_the_particular_act_of_confession_belonging_to_sacramental_penance
    {P : Type}
    (candidate : P)
    (interiorRepentance externalConfession prepared : P → Prop)
    (interior : interiorRepentance candidate)
    (absence : ¬ externalConfession candidate)
    (preparation : ∀ p, interiorRepentance p → prepared p) :
    prepared candidate ∧ ¬ externalConfession candidate := Aquinas.Tertia.interior_acknowledgment_and_external_sacramental_confession_are_distinct_requirements P candidate interiorRepentance externalConfession prepared interior absence preparation

/-- III.68.6, s. c.. The contrary argument combines a requirement of lament attached to the penitential discipline with the Pauline commentator’s exemption of baptism from its outward manifestations. This bears on a particular confession imposed as penitential work. The determination still requires inward repentance and permits voluntary confession for guidance. -/
theorem the_exemption_from_the_external_lament_of_penitential_confession_excludes_a_universal_requirement_of_that_kind_of_confession
    {P : Type}
    (candidate : P)
    (imposedConfession imposedLament : P → Prop)
    (penitential : ∀ p, imposedConfession p → imposedLament p)
    (exempt : ¬ imposedLament candidate) :
    ¬ imposedConfession candidate := fun h => exempt (penitential _ h)

end Aquinas.TheTimingOfBaptismAndTheDispositionsOfAdultCandidates
