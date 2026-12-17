theory Lombard_Reciprocity_Patriarchs_And_Capacity_Arguments
  imports Lombard_Consent_Error_And_Nuptial_Goods_Arguments
begin

lemma one_spouse_cannot_by_a_unilateral_vow_dispose_of_a_claim_belonging_to_the_other:
  fixes privateVow :: "'pledge"
    and involvesOther otherAgrees authorized :: "'pledge \<Rightarrow> bool"
  assumes shared: "involvesOther privateVow"
    and noAssent: "\<not> otherAgrees privateVow"
    and claims: "\<forall>v. authorized v \<longrightarrow> involvesOther v \<longrightarrow> otherAgrees v"
  shows "\<not> authorized privateVow"
  using assms by metis

lemma a_restriction_on_requesting_does_not_by_itself_restrict_answering_a_request:
  fixes fast :: "'day"
    and mayAsk mayRespond :: "'day \<Rightarrow> bool"
  assumes restricted: "\<not> mayAsk fast"
    and response: "mayRespond fast"
  shows "\<not> (\<forall>t. mayRespond t \<longrightarrow> mayAsk t)"
  using assms by metis

lemma different_outward_states_can_exemplify_equal_readiness_for_continence:
  fixes abraham john :: "'person"
    and ready practicesCelibacy :: "'person \<Rightarrow> bool"
  assumes patriarch: "ready abraham"
    and apostle: "ready john"
    and married: "\<not> practicesCelibacy abraham"
    and virgin: "practicesCelibacy john"
  shows "(ready abraham \<and> ready john \<and> practicesCelibacy john) \<and> \<not> (\<forall>p. ready p \<longrightarrow> practicesCelibacy p)"
  using assms by metis

lemma the_wrongdoing_of_parents_does_not_by_itself_assign_the_same_fault_to_a_child:
  fixes child :: "'person"
    and irregularOrigin imitates bearsSameFault :: "'person \<Rightarrow> bool"
  assumes origin: "irregularOrigin child"
    and independence: "\<not> imitates child"
    and personal: "\<forall>p. bearsSameFault p \<longrightarrow> imitates p"
  shows "irregularOrigin child \<and> \<not> bearsSameFault child"
  using assms by metis

lemma a_condition_preventing_a_new_marriage_does_not_necessarily_dissolve_an_existing_one:
  fixes afterward :: "'stage"
    and canContract capacity bound :: "'stage \<Rightarrow> bool"
  assumes illness: "\<not> capacity afterward"
    and needed: "\<forall>t. canContract t \<longrightarrow> capacity t"
    and earlierMarriage: "bound afterward"
  shows "bound afterward \<and> \<not> canContract afterward"
  using assms by metis

lemma recognizing_an_injury_as_a_ground_for_bodily_separation_does_not_by_itself_grant_a_new_marriage:
  fixes separated :: "'case"
    and apart firstBond mayRemarry :: "'case \<Rightarrow> bool"
  assumes division: "apart separated"
    and bond: "firstBond separated"
    and exclusive: "\<forall>c. firstBond c \<longrightarrow> \<not> mayRemarry c"
  shows "apart separated \<and> \<not> mayRemarry separated"
  using assms by metis

lemma a_requirement_of_ecclesial_judgment_differs_from_an_absolute_bar_to_reconciliation:
  fixes reviewed :: "'case"
    and mayReconcile hasJudgment :: "'case \<Rightarrow> bool"
  assumes approved: "mayReconcile reviewed"
    and judicial: "\<forall>c. mayReconcile c \<longrightarrow> hasJudgment c"
  shows "(\<exists>c. mayReconcile c \<and> hasJudgment c) \<and> \<not> (\<forall>c. \<not> mayReconcile c)"
  using assms by metis

lemma a_later_consummated_union_conflicts_with_a_sworn_claim_of_universal_incapacity:
  fixes later :: "'partner"
    and canUnite united :: "'partner \<Rightarrow> bool"
  assumes event: "united later"
    and actual: "\<forall>p. united p \<longrightarrow> canUnite p"
  shows "canUnite later \<and> \<not> (\<forall>p. \<not> canUnite p)"
  using assms by metis

lemma pauls_reciprocal_language_assigns_the_claim_to_each_spouse_and_prevents_either_from_disposing_of_it_alone:
  fixes husband wife :: "'person"
    and first second :: "'pledge"
    and involves assent :: "'person \<Rightarrow> 'pledge \<Rightarrow> bool"
    and authorized :: "'pledge \<Rightarrow> bool"
  assumes herClaim: "involves wife first"
    and hisClaim: "involves husband second"
    and unagreedFirst: "\<not> assent wife first"
    and unagreedSecond: "\<not> assent husband second"
    and right: "\<forall>p v. authorized v \<longrightarrow> involves p v \<longrightarrow> assent p v"
  shows "\<not> authorized first \<and> \<not> authorized second"
proof -
 have left: "\<not> authorized first"
  by (rule one_spouse_cannot_by_a_unilateral_vow_dispose_of_a_claim_belonging_to_the_other[where privateVow=first and involvesOther="involves wife" and otherAgrees="assent wife" and authorized=authorized, OF herClaim unagreedFirst spec[OF right, of wife]])
 have rightCase: "\<not> authorized second"
  by (rule one_spouse_cannot_by_a_unilateral_vow_dispose_of_a_claim_belonging_to_the_other[where privateVow=second and involvesOther="involves husband" and otherAgrees="assent husband" and authorized=authorized, OF hisClaim unagreedSecond spec[OF right, of husband]])
 show ?thesis using left rightCase by blast
qed

lemma augustine_credits_continence_to_the_spouse_who_acts_for_the_others_sake_without_requesting_the_act:
  fixes responder :: "'person"
    and forgoesDemand respondsInFidelity actsForOwnPleasure creditedContinence :: "'person \<Rightarrow> bool"
  assumes restraint: "forgoesDemand responder"
    and response: "respondsInFidelity responder"
    and intention: "\<forall>p. respondsInFidelity p \<longrightarrow> forgoesDemand p \<longrightarrow> \<not> actsForOwnPleasure p"
    and assessment: "\<forall>p. respondsInFidelity p \<longrightarrow> \<not> actsForOwnPleasure p \<longrightarrow> creditedContinence p"
  shows "creditedContinence responder \<and> (respondsInFidelity responder \<and> \<not> actsForOwnPleasure responder)"
  using assms by metis

lemma a_revocation_before_the_vow_and_an_attempted_recall_after_the_change_of_habit_fall_under_different_rules:
  fixes beforeVow afterHabit :: "'case"
    and withdrawnBeforeVow changedHabit mayRecall mayProceedUnderPermission :: "'case \<Rightarrow> bool"
  assumes withdrawal: "withdrawnBeforeVow beforeVow"
    and habit: "changedHabit afterHabit"
    and earlyRule: "\<forall>c. withdrawnBeforeVow c \<longrightarrow> \<not> mayProceedUnderPermission c"
    and lateRule: "\<forall>c. changedHabit c \<longrightarrow> \<not> mayRecall c"
  shows "(withdrawnBeforeVow beforeVow \<and> \<not> mayProceedUnderPermission beforeVow) \<and> (changedHabit afterHabit \<and> \<not> mayRecall afterHabit)"
  using assms by metis

lemma jeromes_argument_from_showbread_requires_both_the_higher_sacred_use_and_the_scope_lombard_gives_the_rule:
  fixes minister :: "'person"
    and oldRestriction higherRestriction morallyFaultless :: "'person \<Rightarrow> bool"
  assumes analogy: "oldRestriction minister"
    and hierarchy: "\<forall>p. oldRestriction p \<longrightarrow> higherRestriction p"
    and lawful: "morallyFaultless minister"
  shows "(higherRestriction minister \<and> morallyFaultless minister) \<and> \<not> (\<forall>p. higherRestriction p \<longrightarrow> \<not> morallyFaultless p)"
  using assms by metis

lemma a_rule_about_times_for_weddings_has_a_different_object_from_the_rule_governing_an_existing_marriage:
  fixes lent :: "'day"
    and weddingPermitted mayRequest mayRespond :: "'day \<Rightarrow> bool"
  assumes wedding: "\<not> weddingPermitted lent"
    and request: "\<not> mayRequest lent"
    and response: "mayRespond lent"
  shows "(\<not> weddingPermitted lent \<and> mayRespond lent) \<and> \<not> (\<forall>d. mayRespond d \<longrightarrow> mayRequest d)"
proof -
 have different: "\<not> (\<forall>t. mayRespond t \<longrightarrow> mayRequest t)"
  by (rule a_restriction_on_requesting_does_not_by_itself_restrict_answering_a_request[where fast=lent and mayAsk=mayRequest and mayRespond=mayRespond, OF request response])
 show ?thesis using different wedding response by blast
qed

lemma lamech_and_the_patriarchs_can_share_an_outward_description_while_their_ends_and_dispensations_differ:
  fixes lamech patriarch :: "'person"
    and severalWives privatePleasure servesCommission reproved :: "'person \<Rightarrow> bool"
  assumes first: "severalWives lamech \<and> privatePleasure lamech"
    and second: "severalWives patriarch \<and> servesCommission patriarch"
    and rebuke: "\<forall>p. privatePleasure p \<longrightarrow> reproved p"
    and permission: "\<forall>p. servesCommission p \<longrightarrow> \<not> reproved p"
  shows "(severalWives lamech \<and> reproved lamech) \<and> (severalWives patriarch \<and> \<not> reproved patriarch) \<and> \<not> (\<forall>p. severalWives p \<longrightarrow> reproved p)"
  using assms by metis

lemma a_later_prohibition_cannot_by_itself_show_that_abraham_transgressed_it_before_its_promulgation:
  fixes abraham :: "'person"
    and underLaterLaw violatesLaterLaw violatesNature violatesCustom :: "'person \<Rightarrow> bool"
  assumes earlier: "\<not> underLaterLaw abraham"
    and legalScope: "\<forall>p. violatesLaterLaw p \<longrightarrow> underLaterLaw p"
    and purpose: "\<not> violatesNature abraham"
    and custom: "\<not> violatesCustom abraham"
  shows "\<not> (violatesLaterLaw abraham \<or> violatesNature abraham \<or> violatesCustom abraham)"
  using assms by metis

lemma pleasure_accompanying_a_temperate_act_of_sustenance_need_not_be_its_intended_end:
  fixes nourishment maritalOffice :: "'act"
    and pleasurable orderedToDuty intemperate :: "'act \<Rightarrow> bool"
  assumes food: "pleasurable nourishment \<and> orderedToDuty nourishment"
    and office: "pleasurable maritalOffice \<and> orderedToDuty maritalOffice"
    and temperance: "\<forall>a. orderedToDuty a \<longrightarrow> \<not> intemperate a"
  shows "(\<not> intemperate nourishment \<and> \<not> intemperate maritalOffice) \<and> \<not> (\<forall>a. pleasurable a \<longrightarrow> intemperate a)"
  using assms by metis

lemma abrahams_marriage_and_johns_celibacy_can_coexist_with_equal_merit_of_readiness_in_augustines_comparison:
  fixes abraham john :: "'person"
    and ready celibate :: "'person \<Rightarrow> bool"
    and sameReadiness :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and meritOfReadiness :: "'person \<Rightarrow> nat"
  assumes patriarch: "ready abraham"
    and apostle: "ready john"
    and married: "\<not> celibate abraham"
    and virgin: "celibate john"
    and comparison: "sameReadiness abraham john"
    and equalHabit: "\<forall>x y. ready x \<longrightarrow> ready y \<longrightarrow> sameReadiness x y \<longrightarrow> meritOfReadiness x = meritOfReadiness y"
  shows "(meritOfReadiness abraham = meritOfReadiness john \<and> \<not> celibate abraham \<and> celibate john) \<and> \<not> (\<forall>x. ready x \<longrightarrow> celibate x)"
proof -
 have habit: "(ready abraham \<and> ready john \<and> celibate john) \<and> \<not> (\<forall>p. ready p \<longrightarrow> celibate p)"
  by (rule different_outward_states_can_exemplify_equal_readiness_for_continence[where abraham=abraham and john=john and ready=ready and practicesCelibacy=celibate, OF patriarch apostle married virgin])
 show ?thesis using habit married comparison equalHabit by blast
qed

lemma the_mosaic_toleration_of_repudiation_in_the_reported_argument_does_not_amount_to_a_judgment_of_positive_rectitude:
  fixes repudiation :: "'act"
    and tolerated limitsGreaterWrong positivelyRight :: "'act \<Rightarrow> bool"
  assumes mosaic: "tolerated repudiation"
    and reason: "limitsGreaterWrong repudiation"
    and assessment: "\<not> positivelyRight repudiation"
  shows "(tolerated repudiation \<and> limitsGreaterWrong repudiation) \<and> \<not> (\<forall>a. tolerated a \<longrightarrow> positivelyRight a)"
  using assms by metis

lemma augustines_distinction_between_several_and_excessive_numbers_preserves_the_distinct_judgments_on_david_and_solomon:
  fixes david solomon :: "'king"
    and several excessive transgresses :: "'king \<Rightarrow> bool"
  assumes first: "several david \<and> \<not> excessive david"
    and second: "several solomon \<and> excessive solomon"
    and reading: "\<forall>k. transgresses k \<longleftrightarrow> excessive k"
  shows "(\<not> transgresses david \<and> transgresses solomon) \<and> \<not> (\<forall>k. several k \<longrightarrow> transgresses k)"
  using assms by metis

lemma a_forced_bodily_violation_does_not_entail_personal_guilt_under_the_authorities_moral_reading_of_corruption:
  fixes victim :: "'person"
    and sufferedViolation inwardlyConsented personallyCulpable :: "'person \<Rightarrow> bool"
  assumes suffered: "sufferedViolation victim"
    and innocent: "\<not> inwardlyConsented victim"
    and imputation: "\<forall>p. personallyCulpable p \<longrightarrow> inwardlyConsented p"
  shows "(sufferedViolation victim \<and> \<not> personallyCulpable victim) \<and> \<not> (\<forall>p. sufferedViolation p \<longrightarrow> personallyCulpable p)"
  using assms by metis

lemma a_good_created_child_and_a_good_end_do_not_justify_any_means_of_seeking_offspring:
  fixes course :: "'act"
    and child :: "'person"
    and aimsAtOffspring illicit :: "'act \<Rightarrow> bool"
    and irregularOrigin imitates bearsSameFault goodCreation :: "'person \<Rightarrow> bool"
  assumes endSought: "aimsAtOffspring course"
    and means: "illicit course"
    and creation: "goodCreation child"
    and origin: "irregularOrigin child"
    and independence: "\<not> imitates child"
    and personal: "\<forall>p. bearsSameFault p \<longrightarrow> imitates p"
  shows "\<not> (\<forall>a. aimsAtOffspring a \<longrightarrow> \<not> illicit a) \<and> goodCreation child \<and> \<not> bearsSameFault child"
proof -
 have parentage: "irregularOrigin child \<and> \<not> bearsSameFault child"
  by (rule the_wrongdoing_of_parents_does_not_by_itself_assign_the_same_fault_to_a_child[where child=child and irregularOrigin=irregularOrigin and imitates=imitates and bearsSameFault=bearsSameFault, OF origin independence personal])
 show ?thesis using parentage endSought means creation by blast
qed

lemma the_middle_class_of_marital_impediments_requires_a_further_condition_to_select_between_remaining_and_separation:
  fixes retained separable :: "'union"
    and middle furtherGround mayRemain maySeparate :: "'union \<Rightarrow> bool"
  assumes first: "middle retained \<and> furtherGround retained"
    and second: "middle separable \<and> \<not> furtherGround separable"
    and continuance: "\<forall>u. middle u \<longrightarrow> furtherGround u \<longrightarrow> mayRemain u"
    and division: "\<forall>u. middle u \<longrightarrow> \<not> furtherGround u \<longrightarrow> maySeparate u"
  shows "(middle retained \<and> mayRemain retained) \<and> (middle separable \<and> maySeparate separable) \<and> retained \<noteq> separable"
  using assms by metis

lemma the_historical_rules_for_concordant_and_disputed_testimony_do_not_give_the_same_ground_of_judgment:
  fixes concordant disputed :: "'case"
    and agreedSwornAccount denialAndAffirmation useJointOath useConflictingRule :: "'case \<Rightarrow> bool"
  assumes oath: "agreedSwornAccount concordant"
    and dispute: "denialAndAffirmation disputed"
    and first: "\<forall>c. agreedSwornAccount c \<longrightarrow> useJointOath c"
    and second: "\<forall>c. denialAndAffirmation c \<longrightarrow> useConflictingRule c"
    and contrary: "\<forall>c. denialAndAffirmation c \<longrightarrow> \<not> agreedSwornAccount c"
  shows "(useJointOath concordant \<and> useConflictingRule disputed) \<and> concordant \<noteq> disputed"
  using assms by metis

lemma a_later_act_may_undermine_the_basis_of_an_earlier_judgment_without_showing_that_every_failed_union_was_fraudulent:
  fixes later :: "'partner"
    and canUnite united :: "'partner \<Rightarrow> bool"
    and originalGroundStanding :: "bool"
  assumes event: "united later"
    and actual: "\<forall>p. united p \<longrightarrow> canUnite p"
    and ground: "originalGroundStanding \<longrightarrow> (\<forall>p. \<not> canUnite p)"
  shows "canUnite later \<and> \<not> originalGroundStanding"
proof -
 have contrary: "canUnite later \<and> \<not> (\<forall>p. \<not> canUnite p)"
  by (rule a_later_consummated_union_conflicts_with_a_sworn_claim_of_universal_incapacity[where later=later and canUnite=canUnite and united=united, OF event actual])
 show ?thesis using contrary ground by blast
qed

lemma the_innocent_spouses_permission_under_zacharys_rule_is_restricted_to_a_time_after_the_first_spouses_death:
  fixes during after :: "'case"
    and firstAlive innocent mayRemarry :: "'case \<Rightarrow> bool"
  assumes life: "firstAlive during"
    and innocence: "innocent during \<and> innocent after"
    and death: "\<not> firstAlive after"
    and bond: "\<forall>c. firstAlive c \<longrightarrow> \<not> mayRemarry c"
    and permission: "\<forall>c. innocent c \<longrightarrow> \<not> firstAlive c \<longrightarrow> mayRemarry c"
  shows "(innocent during \<and> \<not> mayRemarry during) \<and> (innocent after \<and> mayRemarry after)"
  using assms by metis

lemma later_illness_can_ground_a_duty_of_assistance_while_leaving_the_existing_bond_in_place:
  fixes afterward :: "'stage"
    and canContract capacity bound needsAid owesAid :: "'stage \<Rightarrow> bool"
  assumes incapacity: "\<not> capacity afterward"
    and condition: "\<forall>t. canContract t \<longrightarrow> capacity t"
    and original: "bound afterward"
    and need: "needsAid afterward"
    and fidelity: "\<forall>t. bound t \<longrightarrow> needsAid t \<longrightarrow> owesAid t"
  shows "(bound afterward \<and> \<not> canContract afterward) \<and> owesAid afterward"
proof -
 have persistence: "bound afterward \<and> \<not> canContract afterward"
  by (rule a_condition_preventing_a_new_marriage_does_not_necessarily_dissolve_an_existing_one[where afterward=afterward and canContract=canContract and capacity=capacity and bound=bound, OF incapacity condition original])
 show ?thesis using persistence need fidelity by blast
qed

lemma the_two_scriptural_titles_for_bilhah_do_not_make_every_woman_called_a_wife_a_concubine:
  fixes bilhah rachel leah :: "'person"
    and calledWife calledConcubine wifeInProperSense :: "'person \<Rightarrow> bool"
  assumes overlap: "calledWife bilhah \<and> calledConcubine bilhah"
    and sisters: "(calledWife rachel \<and> wifeInProperSense rachel \<and> \<not> calledConcubine rachel) \<and> (calledWife leah \<and> wifeInProperSense leah \<and> \<not> calledConcubine leah)"
    and two: "rachel \<noteq> leah"
  shows "(\<exists>p. calledWife p \<and> calledConcubine p) \<and> (\<exists>p q. wifeInProperSense p \<and> wifeInProperSense q \<and> p \<noteq> q) \<and> \<not> (\<forall>p. calledWife p \<longrightarrow> calledConcubine p) \<and> \<not> (\<forall>p. calledWife p \<longrightarrow> \<not> calledConcubine p)"
  using assms by metis

lemma a_plurality_of_permitted_partners_does_not_entail_an_act_with_someone_outside_the_bond_under_that_dispensation:
  fixes first second :: "'person"
    and partner withinBond :: "'person \<Rightarrow> bool"
    and faithful :: "bool"
  assumes plural: "partner first \<and> partner second \<and> first \<noteq> second"
    and restricted: "\<forall>x. partner x \<longrightarrow> withinBond x"
    and fidelity: "(\<forall>x. partner x \<longrightarrow> withinBond x) \<longrightarrow> faithful"
  shows "(faithful \<and> \<not> (\<exists>p. partner p \<and> \<not> withinBond p)) \<and> (\<exists>x y. withinBond x \<and> withinBond y \<and> x \<noteq> y) \<and> \<not> (faithful \<longrightarrow> (\<forall>x y. partner x \<longrightarrow> partner y \<longrightarrow> x = y))"
  using assms by metis

lemma the_apostles_delight_in_a_favorable_hearing_and_the_patriarchs_delight_in_marriage_do_not_identify_the_end_of_either_act:
  fixes preaching marriage :: "'act"
    and praise truth pleasure offspring :: "'good"
    and enjoys seeks :: "'act \<Rightarrow> 'good \<Rightarrow> bool"
  assumes apostle: "enjoys preaching praise \<and> seeks preaching truth \<and> \<not> seeks preaching praise"
    and patriarch: "enjoys marriage pleasure \<and> seeks marriage offspring \<and> \<not> seeks marriage pleasure"
  shows "(praise \<noteq> truth \<and> pleasure \<noteq> offspring) \<and> (\<exists>act g h. enjoys act g \<and> seeks act h \<and> \<not> seeks act g) \<and> \<not> (\<forall>act g. enjoys act g \<longrightarrow> seeks act g)"
  using assms by metis

lemma the_historical_ground_for_propagation_can_cease_while_life_and_learning_remain_relevant_to_choosing_a_minister:
  fixes early later :: "'age"
    and candidate :: "'person"
    and propagation ground :: "'age \<Rightarrow> bool"
    and family life learning mayBeConsidered :: "'person \<Rightarrow> bool"
  assumes earlyDuty: "propagation early"
    and changed: "\<not> propagation later"
    and reason: "\<forall>a. ground a \<longrightarrow> propagation a"
    and merit: "life candidate \<and> learning candidate"
    and outside: "\<not> family candidate"
    and laterCriterion: "\<forall>p. life p \<longrightarrow> learning p \<longrightarrow> mayBeConsidered p"
  shows "(propagation early \<and> \<not> ground later) \<and> (mayBeConsidered candidate \<and> \<not> family candidate) \<and> \<not> (\<forall>p. mayBeConsidered p \<longrightarrow> family p)"
proof -
 note history = the_patriarchal_justification_depends_on_its_historical_ground[where earlier=early and later=later and propagationDuty=propagation and patriarchalGround=ground, OF earlyDuty changed reason]
 show ?thesis using history merit outside laterCriterion by blast
qed

end
