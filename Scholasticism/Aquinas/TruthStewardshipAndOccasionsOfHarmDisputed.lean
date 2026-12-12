import Scholasticism.Aquinas.GravityStabilityAndApparentOffenseDisputed

namespace Aquinas.TruthStewardshipAndOccasionsOfHarmDisputed

/-- II-II.43.7, arg. 1. The objection reads Augustine against Parmenian as advising suspension of a disciplinary act under a risk of schism and counts the act as a spiritual good. -/
theorem augustines_warning_about_a_possible_rupture_supplies_a_case_in_which_a_putative_work_of_justice_is_deferred
    {A : Type}
    (spiritualGood riskOfRupture shouldPostpone : A → Prop)
    (discipline : A)
    (justice : spiritualGood discipline)
    (risk : riskOfRupture discipline)
    (augustine : ∀ a, riskOfRupture a → shouldPostpone a) :
    ∃ a, spiritualGood a ∧ shouldPostpone a := ⟨discipline, justice, augustine discipline risk⟩

/-- II-II.43.7, arg. 2. The objection takes the withholding of a particular instruction in Matthew 7 as an instance of deferring a spiritual good. -/
theorem matthews_admonition_about_teaching_supplies_an_occasion_on_which_an_act_of_instruction_is_withheld
    {A : Type}
    (actOfInstruction spiritualGood withheld : A → Prop)
    (lesson : A)
    (matthew : actOfInstruction lesson ∧ withheld lesson)
    (teaching : ∀ a, actOfInstruction a → spiritualGood a) :
    ∃ a, spiritualGood a ∧ withheld a := ⟨lesson, teaching lesson matthew.1, matthew.2⟩

/-- II-II.43.7, arg. 3. The objector reasons from correction as an act of charity and Augustine’s observation that charity can motivate withholding a particular warning. -/
theorem the_objection_takes_augustines_deferred_fraternal_correction_as_a_spiritual_good_forgone
    {A : Type}
    (charitableWork spiritualGood withheld : A → Prop)
    (warning : A)
    (correction : charitableWork warning)
    (augustine : withheld warning)
    (spiritual : ∀ a, charitableWork a → spiritualGood a) :
    ∃ a, spiritualGood a ∧ withheld a := ⟨warning, spiritual warning correction, augustine⟩

/-- II-II.43.7, arg. 4. The objection applies Jerome’s rule to a counsel or work of alms under the assumption that truth of life, justice and doctrine are all preserved. -/
theorem jeromes_threefold_truth_rule_yields_the_objections_conclusion_when_a_counsel_can_be_omitted_with_all_three_preserved
    {A : Type}
    (savesLifeTruth savesJusticeTruth savesTeachingTruth mayOmit : A → Prop)
    (counsel : A)
    (three : savesLifeTruth counsel ∧ savesJusticeTruth counsel ∧ savesTeachingTruth counsel)
    (jerome : ∀ a, savesLifeTruth a → savesJusticeTruth a → savesTeachingTruth a → mayOmit a) :
    mayOmit counsel := jerome counsel three.1 three.2.1 three.2.2

/-- II-II.43.7, arg. 5. The objector argues from the lesser fault’s not destroying grace and the good of preventing another’s grave fault, assuming such a means may be chosen. -/
theorem the_proposed_trade_between_venial_and_mortal_fault_requires_the_lesser_fault_to_be_an_eligible_means
    {A : Type}
    (preservesGrace preventsGraveFault mayChoose : A → Prop)
    (proposedAct : A)
    (lesserFault : preservesGrace proposedAct)
    (expectedGood : preventsGraveFault proposedAct)
    (trade : ∀ a, preservesGrace a → preventsGraveFault a → mayChoose a) :
    mayChoose proposedAct := trade proposedAct lesserFault expectedGood

/-- II-II.43.7, s. c.. The contrary authority in Gregory’s exposition of Ezekiel gives priority to preserving truth over eliminating every hostile response to it. -/
theorem gregorys_rule_preserves_truth_even_where_a_hearer_takes_offense_at_it
    {A : Type}
    (requiresFalsehood wouldRemoveOffense mayChoose : A → Prop)
    (withdrawal : A)
    (abandonTruth : requiresFalsehood withdrawal)
    (response : wouldRemoveOffense withdrawal)
    (gregory : ∀ a, requiresFalsehood a → ¬ mayChoose a) :
    wouldRemoveOffense withdrawal ∧ ¬ mayChoose withdrawal := ⟨response, gregory withdrawal abandonTruth⟩

/-- II-II.43.7, ad 1. Aquinas reads Augustine’s case through the medicinal point of discipline when the probable result is a more serious rupture. -/
theorem a_disciplinary_act_that_predictably_defeats_its_remedial_end_does_not_have_the_claim_supposed_in_the_objection
    {A : Type}
    (increasesFault aptForRestraint requiredAsRemedy : A → Prop)
    (caseOfDiscipline : A)
    (forecast : increasesFault caseOfDiscipline)
    (opposedToEnd : ∀ a, increasesFault a → ¬ aptForRestraint a)
    (remedialCondition : ∀ a, requiredAsRemedy a → aptForRestraint a) :
    ¬ requiredAsRemedy caseOfDiscipline := Aquinas.CharityAndCorrection.a_remedy_likely_to_worsen_the_fault_fails_its_own_end increasesFault aptForRestraint requiredAsRemedy caseOfDiscipline forecast opposedToEnd remedialCondition

/-- II-II.43.7, ad 2. The reply distinguishes the matter taught from the occasion of teaching, counting teaching as a spiritual work of mercy and withholding permission to teach what is false. -/
theorem postponing_a_lesson_and_teaching_a_falsehood_have_different_objects
    {A : Type}
    (delayed teachesFalse permissible : A → Prop)
    (laterLesson falseLesson : A)
    (timing : delayed laterLesson ∧ permissible laterLesson)
    (falseContent : teachesFalse falseLesson)
    (truthRule : ∀ a, teachesFalse a → ¬ permissible a) :
    delayed laterLesson ∧ permissible laterLesson ∧ ¬ permissible falseLesson := ⟨timing.1, timing.2, truthRule falseLesson falseContent⟩

/-- II-II.43.7, ad 3. The reply explicitly returns to fraternal correction as ordered to amendment and applies the earlier criterion to the case of a counterproductive warning. -/
theorem a_correction_foreseen_to_frustrate_amendment_is_outside_the_obligation_under_its_description_as_a_remedy
    {A : Type}
    (worsens aptForAmendment requiredAsRemedy : A → Prop)
    (warning : A)
    (forecast : worsens warning)
    (contrary : ∀ a, worsens a → ¬ aptForAmendment a)
    (remedialEnd : ∀ a, requiredAsRemedy a → aptForAmendment a) :
    ¬ requiredAsRemedy warning := Aquinas.CharityAndCorrection.a_remedy_likely_to_worsen_the_fault_fails_its_own_end worsens aptForAmendment requiredAsRemedy warning forecast contrary remedialEnd

/-- II-II.43.7, ad 4. The reply distinguishes an ordinarily optional counsel from one vowed and an ordinary work of mercy from a service owed by office or the neighbor’s need. -/
theorem a_vow_or_an_obligation_of_office_can_make_a_counsel_or_work_of_mercy_due_to_the_person_concerned
    {A : Type}
    (vowed owedByOffice necessaryHere mayOmit : A → Prop)
    (counsel instruction : A)
    (promise : vowed counsel)
    (teachingOffice : owedByOffice instruction)
    (vowRule : ∀ a, vowed a → necessaryHere a)
    (officeRule : ∀ a, owedByOffice a → necessaryHere a)
    (duty : ∀ a, necessaryHere a → ¬ mayOmit a) :
    ¬ mayOmit counsel ∧ ¬ mayOmit instruction := ⟨duty counsel (vowRule counsel promise), duty instruction (officeRule instruction teachingOffice)⟩

/-- II-II.43.7, ad 5. Aquinas rejects choosing venial fault as such. His example distinguishes a joke that is idle in one circumstance from a remark made for a fitting reason in another. -/
theorem a_fitting_reason_for_a_lighthearted_remark_can_change_the_classification_of_the_remark
    {A : Type}
    (aptlyReasoned idle venialThroughIdleness : A → Prop)
    (aptRemark : A)
    (circumstance : aptlyReasoned aptRemark)
    (fitness : ∀ a, aptlyReasoned a → ¬ idle a)
    (faultHere : ∀ a, venialThroughIdleness a → idle a) :
    ¬ venialThroughIdleness aptRemark := fun h => fitness aptRemark circumstance (faultHere aptRemark h)

/-- II-II.43.8, arg. 1. The objection places spiritual welfare above a temporal possession and uses a general rule of relinquishment. The reply will examine the possessor’s title. -/
theorem the_order_of_love_favors_the_neighbors_spiritual_good_given_discretion_over_a_lesser_temporal_good
    {G : Type}
    (preferredTo giveUpFor : G → G → Prop)
    (spiritual temporal : G)
    (loveOrder : preferredTo spiritual temporal)
    (transfer : ∀ g h, preferredTo g h → giveUpFor h g) :
    giveUpFor temporal spiritual := transfer spiritual temporal loveOrder

/-- II-II.43.8, arg. 2. The objector takes relinquishment of temporal goods to preserve truth of life, justice and teaching in every case. -/
theorem the_objection_applies_jeromes_rule_to_every_temporal_good_by_supposing_each_can_be_given_up_without_loss_of_truth
    {G : Type}
    (temporal savesTripleTruth relinquishable : G → Prop)
    (scope : ∀ g, temporal g → savesTripleTruth g)
    (jeromeReading : ∀ g, savesTripleTruth g → relinquishable g) :
    ∀ g, temporal g → relinquishable g := fun g h => jeromeReading g (scope g h)

/-- II-II.43.8, arg. 3. The objection invokes Romans 14 on food and supposes that surrender of a more necessary good entails surrender of all goods ranked below it. -/
theorem the_objection_from_pauls_abstinence_extends_the_example_of_food_to_goods_ranked_as_less_necessary
    {G : Type}
    (lessNecessary : G → G → Prop)
    (mayRelinquish : G → Prop)
    (food other : G)
    (paul : mayRelinquish food)
    (comparison : lessNecessary other food)
    (rankRule : ∀ x y, lessNecessary x y → mayRelinquish y → mayRelinquish x) :
    mayRelinquish other := rankRule other food comparison paul

/-- II-II.43.8, arg. 4. The objector brings together the cloak in Matthew 5 and Paul’s rebuke of litigation. It treats them as making a particular property claim impermissible. -/
theorem reading_matthew_and_first_corinthians_as_excluding_every_legal_claim_would_remove_that_means_of_recovery
    {A : Type}
    (seeksJudgment recoveryBySuit permitted : A → Prop)
    (claim : A)
    (procedure : recoveryBySuit claim)
    (suit : ∀ a, recoveryBySuit a → seeksJudgment a)
    (reading : ∀ a, seeksJudgment a → ¬ permitted a) :
    ¬ permitted claim := reading claim (suit claim procedure)

/-- II-II.43.8, arg. 5. First Corinthians 9 supplies a relinquished stipend connected with spiritual work. The argument transfers the example to the remaining temporal goods. -/
theorem the_objection_from_pauls_stipend_requires_its_renunciation_to_extend_to_other_temporal_claims
    {G : Type}
    (moreCloselyAttached : G → G → Prop)
    (forgone : G → Prop)
    (stipend other : G)
    (paul : forgone stipend)
    (rank : moreCloselyAttached stipend other)
    (transfer : ∀ x y, moreCloselyAttached x y → forgone x → forgone y) :
    forgone other := transfer stipend other rank paul

/-- II-II.43.8, s. c.. The contrary example describes Thomas of Canterbury seeking the return of church goods despite royal offense. The argument relies on taking the act as legitimate stewardship. -/
theorem the_case_of_thomas_of_canterbury_counts_against_a_universal_duty_to_renounce_any_disputed_possession
    {G : Type}
    (provokesOffense requiredToRenounce : G → Prop)
    (churchGoods : G)
    (royalReaction : provokesOffense churchGoods)
    (interpretation : ¬ requiredToRenounce churchGoods) :
    ¬ (∀ g, provokesOffense g → requiredToRenounce g) := fun h => interpretation (h churchGoods royalReaction)

/-- II-II.43.8, ad 1. The reply refers to the previous distinction of title. The earlier account of alms under Augustine’s rule handles a trustee lacking authority to treat the goods as their own. -/
theorem a_stewards_duty_toward_another_persons_goods_limits_what_the_steward_can_donate_as_a_personal_possession
    {G : Type}
    (belongsToAnother uncommissioned mayGiveAsOwn : G → Prop)
    (entrusted : G)
    (beneficiary : belongsToAnother entrusted)
    (noDiscretion : uncommissioned entrusted)
    (augustine : ∀ g, belongsToAnother g → uncommissioned g → ¬ mayGiveAsOwn g) :
    ¬ mayGiveAsOwn entrusted := Aquinas.ClaimsStewardshipAndDistributionDisputed.augustines_restriction_to_ones_own_goods_applies_when_an_uncommissioned_disposition_would_be_of_anothers_property belongsToAnother uncommissioned mayGiveAsOwn entrusted beneficiary noDiscretion augustine

/-- II-II.43.8, ad 2. The reply argues that indiscriminate tolerance of appropriation would undermine justice, so some proposed waivers fail Jerome’s own qualification. -/
theorem a_waiver_that_harms_the_truth_of_justice_fails_jeromes_condition
    {A : Type}
    (harmsJustice preservesTripleTruth meetsJeromesRule : A → Prop)
    (waiver : A)
    (harm : harmsJustice waiver)
    (justice : ∀ a, harmsJustice a → ¬ preservesTripleTruth a)
    (rule : ∀ a, meetsJeromesRule a → preservesTripleTruth a) :
    ¬ meetsJeromesRule waiver := fun h => justice waiver harm (rule waiver h)

/-- II-II.43.8, ad 3. Aquinas compares Romans 14 with First Corinthians 8. Paul’s example concerns a kind of food, while nourishment remains necessary. -/
theorem abstinence_from_one_kind_of_food_is_compatible_with_obtaining_necessary_nourishment_from_another
    {F : Type}
    (consumes : F → Prop)
    (meat alternative : F)
    (abstinence : ¬ consumes meat)
    (nourishment : consumes alternative) :
    (∃ f, consumes f) ∧ meat ≠ alternative := ⟨⟨alternative, nourishment⟩, fun h => abstinence (h.symm ▸ nourishment)⟩

/-- II-II.43.8, ad 4. Aquinas again reads the precept in terms of readiness of mind when it is expedient. The same distinction was applied to nonretaliation in the question on peace. -/
theorem augustines_reading_of_readiness_to_forbear_need_not_be_a_rule_requiring_forbearance_in_every_legal_case
    {P A : Type}
    (readyToForgo : P → Prop)
    (forgoesIn : P → A → Prop)
    (person : P)
    (caseAtIssue : A)
    (readiness : readyToForgo person)
    (circumstances : ¬ forgoesIn person caseAtIssue) :
    ¬ (∀ p, readyToForgo p → ∀ a, forgoesIn p a) := Aquinas.PeaceOfficeAndIntentionDisputed.a_standing_disposition_of_nonretaliation_and_an_outward_case_are_distinct_objects_of_a_precept readyToForgo forgoesIn person caseAtIssue readiness circumstances

/-- II-II.43.8, ad 5. The reply reads Paul’s abstention and the custom concerning tithes as a temporary accommodation where the beneficiaries have not understood the claim. -/
theorem temporary_noncollection_for_the_sake_of_instruction_can_coexist_with_the_underlying_stipend_being_due
    {G : Type}
    (due unfamiliar temporarilyUncollected : G → Prop)
    (stipend : G)
    (title : due stipend)
    (gentiles : unfamiliar stipend)
    (accommodation : ∀ g, due g → unfamiliar g → temporarilyUncollected g) :
    due stipend ∧ temporarilyUncollected stipend := ⟨title, accommodation stipend title gentiles⟩

end Aquinas.TruthStewardshipAndOccasionsOfHarmDisputed
