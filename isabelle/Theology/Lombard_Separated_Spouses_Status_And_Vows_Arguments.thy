theory Lombard_Separated_Spouses_Status_And_Vows_Arguments
  imports Lombard_Reciprocity_Patriarchs_And_Capacity_Arguments
begin

lemma unequal_reporting_of_adultery_is_compatible_with_the_same_standard_for_both_spouses:
  fixes reported hidden :: "'case"
    and proved subjectToRule disciplined :: "'case \<Rightarrow> bool"
  assumes first: "subjectToRule reported"
    and second: "subjectToRule hidden"
    and publicFact: "proved reported"
    and secret: "\<not> proved hidden"
    and enforce: "\<forall>c. subjectToRule c \<longrightarrow> proved c \<longrightarrow> disciplined c"
    and necessary: "\<forall>c. disciplined c \<longrightarrow> proved c"
  shows "disciplined reported \<and> subjectToRule hidden \<and> \<not> disciplined hidden"
  using assms by metis

lemma a_prohibition_on_condoning_continued_adultery_does_not_exclude_reconciliation_after_repentance:
  fixes restored :: "'case"
    and repents persists condones mayReconcile :: "'case \<Rightarrow> bool"
  assumes change: "repents restored"
    and desists: "\<forall>c. repents c \<longrightarrow> \<not> persists c"
    and complicity: "\<forall>c. condones c \<longrightarrow> persists c"
    and pardon: "\<forall>c. repents c \<longrightarrow> mayReconcile c"
  shows "mayReconcile restored \<and> \<not> condones restored"
  using assms by metis

lemma a_later_assumption_of_servitude_does_not_subject_an_existing_spouse_to_the_same_status:
  fixes husband wife :: "'person"
    and servile free :: "'person \<Rightarrow> bool"
    and bond :: "bool"
  assumes laterStatus: "servile husband"
    and unchanged: "free wife"
    and exclusive: "\<forall>p. free p \<longrightarrow> \<not> servile p"
    and marriage: "bond"
  shows "bond \<and> servile husband \<and> \<not> servile wife"
  using assms by metis

lemma a_rule_about_penance_for_killing_a_spouse_conveys_no_permission_to_kill_an_unfaithful_spouse:
  fixes killing :: "'response"
    and authorized spiritual :: "'response \<Rightarrow> bool"
  assumes physical: "\<not> spiritual killing"
    and discipline: "\<forall>r. authorized r \<longrightarrow> spiritual r"
  shows "\<not> authorized killing"
  using assms by metis

lemma forgoing_an_illicit_union_can_satisfy_the_interpreted_condition_without_the_other_partys_death:
  fixes amended :: "'case"
    and withdraws partnerAlive admissible :: "'case \<Rightarrow> bool"
  assumes departure: "withdraws amended"
    and life: "partnerAlive amended"
    and restoration: "\<forall>c. withdraws c \<longrightarrow> admissible c"
  shows "admissible amended \<and> partnerAlive amended"
  using assms by metis

lemma an_existing_legal_bond_and_an_innocent_mistake_can_coexist_in_a_putative_second_union:
  fixes captivity :: "'case"
    and priorBond secondValid honestMistake excused :: "'case \<Rightarrow> bool"
  assumes living: "priorBond captivity"
    and incompatibility: "\<forall>c. priorBond c \<longrightarrow> \<not> secondValid c"
    and ignorance: "honestMistake captivity"
    and excuse: "\<forall>c. honestMistake c \<longrightarrow> excused c"
  shows "\<not> secondValid captivity \<and> excused captivity"
  using assms by metis

lemma an_omitted_parallel_clause_need_not_confer_a_different_permission_to_remarry:
  fixes husband wife :: "'party"
    and mayRemarryWhileOtherLives :: "'party \<Rightarrow> bool"
  assumes explicit: "\<not> mayRemarryWhileOtherLives wife"
    and parallel: "mayRemarryWhileOtherLives husband \<longleftrightarrow> mayRemarryWhileOtherLives wife"
  shows "\<not> mayRemarryWhileOtherLives husband \<and> \<not> mayRemarryWhileOtherLives wife"
  using assms by metis

lemma different_prior_conduct_allows_the_two_authorities_about_later_marriage_to_be_distinguished:
  fixes repented planned :: "'case"
    and earlierAdultery mayMarry :: "'case \<Rightarrow> bool"
  assumes cleared: "earlierAdultery repented \<and> mayMarry repented"
    and aggravated: "earlierAdultery planned \<and> \<not> mayMarry planned"
  shows "\<not> (\<forall>c. earlierAdultery c \<longrightarrow> mayMarry c) \<and> \<not> (\<forall>c. earlierAdultery c \<longrightarrow> \<not> mayMarry c)"
  using assms by metis

lemma a_breach_at_the_level_of_intention_does_not_require_the_later_wedding:
  fixes widow :: "'person"
    and vowed intendsMarriage married breaches :: "'person \<Rightarrow> bool"
  assumes promise: "vowed widow"
    and intention: "intendsMarriage widow"
    and unwed: "\<not> married widow"
    and reading: "\<forall>p. vowed p \<longrightarrow> intendsMarriage p \<longrightarrow> breaches p"
  shows "breaches widow \<and> \<not> (\<forall>p. breaches p \<longrightarrow> married p)"
  using assms by metis

lemma the_prior_vow_can_change_the_licitness_of_an_act_previously_open_to_the_person:
  fixes before after :: "'state"
    and underVow permitted :: "'state \<Rightarrow> bool"
  assumes earlier: "permitted before"
    and promise: "underVow after"
    and undertaking: "\<forall>s. underVow s \<longrightarrow> \<not> permitted s"
  shows "\<not> permitted after \<and> before \<noteq> after \<and> \<not> (\<forall>s t. permitted s \<longrightarrow> permitted t)"
  using assms by metis

lemma the_optional_dismissal_in_a_case_of_concealed_status_is_distinct_from_an_obligation_to_separate:
  fixes deceived :: "'union"
    and mayDismiss mayRemain mustDismiss :: "'union \<Rightarrow> bool"
  assumes choice: "mayDismiss deceived"
    and retention: "mayRemain deceived"
    and necessity: "\<forall>u. mustDismiss u \<longrightarrow> \<not> mayRemain u"
  shows "(\<exists>u. mayDismiss u \<and> \<not> mustDismiss u) \<and> \<not> (\<forall>u. mayDismiss u \<longrightarrow> mustDismiss u)"
  using assms by metis

lemma equal_standing_to_accuse_and_disqualification_for_ones_own_fault_apply_under_distinct_conditions:
  fixes husband wife :: "'person"
    and party hasStanding guilty mayExerciseGround :: "'person \<Rightarrow> bool"
  assumes spouses: "party husband \<and> party wife"
    and generalStanding: "\<forall>p. party p \<longrightarrow> hasStanding p"
    and his: "guilty husband"
    and hers: "guilty wife"
    and equity: "\<forall>p. mayExerciseGround p \<longrightarrow> \<not> guilty p"
  shows "(hasStanding husband \<and> hasStanding wife) \<and> \<not> mayExerciseGround husband \<and> \<not> mayExerciseGround wife"
proof -
 have both: "\<not> mayExerciseGround husband \<and> \<not> mayExerciseGround wife"
  by (rule mutual_guilt_defeats_each_spouses_accusation_on_this_ground[where husband=husband and wife=wife and guilty=guilty and canDismissForAdultery=mayExerciseGround, OF his hers equity])
 show ?thesis using both spouses generalStanding by blast
qed

lemma a_permitted_separation_leaves_the_options_of_remaining_unmarried_or_restoring_the_existing_union:
  fixes husband wife :: "'party"
    and mayRemarry mayRemainUnmarried mayReconcile :: "'party \<Rightarrow> bool"
  assumes explicitRule: "\<not> mayRemarry wife"
    and sameRule: "mayRemarry husband \<longleftrightarrow> mayRemarry wife"
    and possibilities: "\<forall>p. \<not> mayRemarry p \<longrightarrow> mayRemainUnmarried p \<or> mayReconcile p"
  shows "(\<not> mayRemarry husband \<and> \<not> mayRemarry wife) \<and> (mayRemainUnmarried husband \<or> mayReconcile husband) \<and> (mayRemainUnmarried wife \<or> mayReconcile wife)"
proof -
 have both: "\<not> mayRemarry husband \<and> \<not> mayRemarry wife"
  by (rule an_omitted_parallel_clause_need_not_confer_a_different_permission_to_remarry[where husband=husband and wife=wife and mayRemarryWhileOtherLives=mayRemarry, OF explicitRule sameRule])
 show ?thesis using both possibilities by blast
qed

lemma the_citations_on_persistent_adultery_and_the_penitents_return_apply_to_different_moral_states:
  fixes unrepentant restored :: "'case"
    and persists repents condones mayReconcile presentlyCharged :: "'case \<Rightarrow> bool"
  assumes persistence: "persists unrepentant"
    and warning: "\<forall>c. persists c \<longrightarrow> condones c \<longrightarrow> presentlyCharged c"
    and amendment: "repents restored"
    and desists: "\<forall>c. repents c \<longrightarrow> \<not> persists c"
    and complicity: "\<forall>c. condones c \<longrightarrow> persists c"
    and pardon: "\<forall>c. repents c \<longrightarrow> mayReconcile c"
  shows "(condones unrepentant \<longrightarrow> presentlyCharged unrepentant) \<and> (mayReconcile restored \<and> \<not> condones restored) \<and> unrepentant \<noteq> restored"
proof -
 have amended: "mayReconcile restored \<and> \<not> condones restored"
  by (rule a_prohibition_on_condoning_continued_adultery_does_not_exclude_reconciliation_after_repentance[where restored=restored and repents=repents and persists=persists and condones=condones and mayReconcile=mayReconcile, OF amendment desists complicity pardon])
 show ?thesis using amended persistence warning desists amendment by blast
qed

lemma an_adulterous_pledge_before_death_and_a_later_honorable_pact_between_otherwise_free_parties_have_different_impediments:
  fixes cleared aggravated :: "'case"
    and priorAdultery repented earlierPledge plottedDeath firstMarriageEnded mayMarry :: "'case \<Rightarrow> bool"
  assumes bothEnded: "firstMarriageEnded cleared \<and> firstMarriageEnded aggravated"
    and clearedCase: "priorAdultery cleared \<and> repented cleared \<and> \<not> earlierPledge cleared \<and> \<not> plottedDeath cleared"
    and aggravatedCase: "priorAdultery aggravated \<and> (earlierPledge aggravated \<or> plottedDeath aggravated)"
    and sufficient: "\<forall>c. firstMarriageEnded c \<longrightarrow> repented c \<longrightarrow> \<not> earlierPledge c \<longrightarrow> \<not> plottedDeath c \<longrightarrow> mayMarry c"
    and prohibition: "\<forall>c. earlierPledge c \<or> plottedDeath c \<longrightarrow> \<not> mayMarry c"
  shows "(mayMarry cleared \<and> firstMarriageEnded aggravated \<and> \<not> mayMarry aggravated) \<and> \<not> (\<forall>c. priorAdultery c \<longrightarrow> mayMarry c) \<and> \<not> (\<forall>c. priorAdultery c \<longrightarrow> \<not> mayMarry c)"
proof -
 have freeCase: "mayMarry cleared" using sufficient clearedCase bothEnded by blast
 have bar: "\<not> mayMarry aggravated" using prohibition aggravatedCase by blast
 have casesA: "priorAdultery cleared \<and> mayMarry cleared" using clearedCase freeCase by blast
 have casesB: "priorAdultery aggravated \<and> \<not> mayMarry aggravated" using aggravatedCase bar by blast
 have scope: "\<not> (\<forall>c. priorAdultery c \<longrightarrow> mayMarry c) \<and> \<not> (\<forall>c. priorAdultery c \<longrightarrow> \<not> mayMarry c)"
  by (rule different_prior_conduct_allows_the_two_authorities_about_later_marriage_to_be_distinguished[where repented=cleared and planned=aggravated and earlierAdultery=priorAdultery and mayMarry=mayMarry, OF casesA casesB])
 show ?thesis using freeCase bar scope bothEnded by blast
qed

lemma the_known_status_of_a_spouse_and_a_mistake_about_that_status_lead_to_different_options_under_the_cited_rule:
  fixes knowing deceived :: "'union"
    and statusKnown choiceToRemain mayDismissOnStatus mustSeparate :: "'union \<Rightarrow> bool"
  assumes informed: "statusKnown knowing"
    and fraud: "\<not> statusKnown deceived"
    and knownRule: "\<forall>u. statusKnown u \<longrightarrow> \<not> mayDismissOnStatus u"
    and unknownRule: "\<forall>u. \<not> statusKnown u \<longrightarrow> mayDismissOnStatus u"
    and canStay: "choiceToRemain deceived"
    and exclusion: "\<forall>u. mustSeparate u \<longrightarrow> \<not> choiceToRemain u"
  shows "(\<not> mayDismissOnStatus knowing \<and> mayDismissOnStatus deceived) \<and> \<not> mustSeparate deceived \<and> \<not> (\<forall>u. mayDismissOnStatus u \<longrightarrow> mustSeparate u)"
proof -
 have may: "mayDismissOnStatus deceived" using unknownRule fraud by blast
 have optional: "(\<exists>u. mayDismissOnStatus u \<and> \<not> mustSeparate u) \<and> \<not> (\<forall>u. mayDismissOnStatus u \<longrightarrow> mustSeparate u)"
  by (rule the_optional_dismissal_in_a_case_of_concealed_status_is_distinct_from_an_obligation_to_separate[where deceived=deceived and mayDismiss=mayDismissOnStatus and mayRemain=choiceToRemain and mustDismiss=mustSeparate, OF may canStay exclusion])
 show ?thesis using optional may knownRule informed canStay exclusion by blast
qed

lemma a_canon_protecting_a_recognized_marriage_does_not_by_itself_settle_the_disputed_case_where_the_masters_were_unaware:
  fixes recognized unreported :: "'union"
    and mastersConsent otherwiseRecognized protectedByCanon realMarriage :: "'union \<Rightarrow> bool"
  assumes first: "mastersConsent recognized \<and> otherwiseRecognized recognized"
    and rule: "\<forall>u. otherwiseRecognized u \<longrightarrow> mastersConsent u \<longrightarrow> protectedByCanon u"
    and second: "\<not> mastersConsent unreported"
  shows "protectedByCanon recognized \<and> (realMarriage unreported \<longrightarrow> \<not> (\<forall>u. realMarriage u \<longrightarrow> mastersConsent u))"
  using assms by metis

lemma one_spouses_later_self_enslavement_gives_no_original_mistake_and_no_transfer_of_status_to_the_other_spouse:
  fixes husband wife :: "'person"
    and servile free :: "'person \<Rightarrow> bool"
    and bond initialServitude originalError :: "bool"
  assumes atContract: "\<not> initialServitude"
    and errorScope: "originalError \<longrightarrow> initialServitude"
    and laterStatus: "servile husband"
    and wifesCondition: "free wife"
    and exclusive: "\<forall>p. free p \<longrightarrow> \<not> servile p"
    and marriage: "bond"
  shows "(bond \<and> servile husband \<and> \<not> servile wife) \<and> \<not> originalError"
proof -
 have continuity: "bond \<and> servile husband \<and> \<not> servile wife"
  by (rule a_later_assumption_of_servitude_does_not_subject_an_existing_spouse_to_the_same_status[where husband=husband and wife=wife and servile=servile and free=free and bond=bond, OF laterStatus wifesCondition exclusive marriage])
 show ?thesis using continuity atContract errorScope by blast
qed

lemma the_cited_medieval_rules_distinguish_early_betrothal_contractual_capacity_and_a_later_choice_to_continue:
  fixes initial later :: "'stage"
    and understands validBetrothal mature jointlyContinues marriageForms :: "'stage \<Rightarrow> bool"
  assumes underAge: "\<not> understands initial"
    and meaning: "\<forall>s. validBetrothal s \<longrightarrow> understands s"
    and subsequent: "mature later \<and> jointlyContinues later"
    and formation: "\<forall>s. mature s \<longrightarrow> jointlyContinues s \<longrightarrow> marriageForms s"
  shows "\<not> validBetrothal initial \<and> marriageForms later"
  using assms by metis

lemma the_same_person_can_have_permission_to_marry_in_a_lesser_order_and_lose_that_permission_on_advancement:
  fixes earlier later :: "'stage"
    and minorWithoutVow major mayMarry :: "'stage \<Rightarrow> bool"
  assumes minor: "minorWithoutVow earlier"
    and promotion: "major later"
    and earlyRule: "\<forall>s. minorWithoutVow s \<longrightarrow> mayMarry s"
    and laterRule: "\<forall>s. major s \<longrightarrow> \<not> mayMarry s"
  shows "(mayMarry earlier \<and> \<not> mayMarry later) \<and> earlier \<noteq> later"
  using assms by metis

lemma nicholass_qualification_concerning_the_offender_does_not_create_an_exception_to_the_churchs_rule_against_lethal_punishment:
  fixes killing penance :: "'response"
    and churchAuthorizes spiritual :: "'response \<Rightarrow> bool"
  assumes violence: "\<not> spiritual killing"
    and discipline: "\<forall>r. churchAuthorizes r \<longrightarrow> spiritual r"
    and penitentialRule: "churchAuthorizes penance"
  shows "(\<not> churchAuthorizes killing \<and> churchAuthorizes penance) \<and> killing \<noteq> penance"
proof -
 have refusal: "\<not> churchAuthorizes killing"
  by (rule a_rule_about_penance_for_killing_a_spouse_conveys_no_permission_to_kill_an_unfaithful_spouse[where killing=killing and authorized=churchAuthorizes and spiritual=spiritual, OF violence discipline])
 show ?thesis using refusal penitentialRule by blast
qed

lemma the_secrecy_of_a_vow_can_affect_its_public_proof_while_leaving_the_breach_culpable:
  fixes hidden publicCase :: "'case"
    and vowViolated evidence scandal retainContract mustDissolve :: "'case \<Rightarrow> bool"
  assumes privateBreach: "vowViolated hidden"
    and privateEvidence: "\<not> evidence hidden"
    and procedure: "\<forall>c. \<not> evidence c \<longrightarrow> retainContract c"
    and incompatibility: "\<forall>c. retainContract c \<longrightarrow> \<not> mustDissolve c"
    and publicBreach: "vowViolated publicCase"
    and publicity: "evidence publicCase"
    and publicRule: "\<forall>c. vowViolated c \<longrightarrow> evidence c \<longrightarrow> scandal c"
  shows "(vowViolated hidden \<and> \<not> mustDissolve hidden) \<and> scandal publicCase \<and> \<not> (\<forall>c. vowViolated c \<longrightarrow> mustDissolve c)"
proof -
 have standing: "retainContract hidden" using procedure privateEvidence by blast
 have generalRule: "\<not> (\<forall>c. vowViolated c \<longrightarrow> mustDissolve c)"
  by (rule private_vow_breach_distinguishes_fault_from_dissolution[where privateVow=hidden and culpable=vowViolated and stands=retainContract and mustDissolve=mustDissolve, OF privateBreach standing incompatibility])
 show ?thesis using standing generalRule privateBreach incompatibility publicRule publicBreach publicity by blast
qed

lemma the_two_readings_of_first_faith_support_the_charge_of_breach_under_either_interpretation:
  fixes widow :: "'person"
    and specialFaithBroken baptismalFidelityOffended underCharge :: "'person \<Rightarrow> bool"
  assumes readings: "specialFaithBroken widow \<or> baptismalFidelityOffended widow"
    and first: "\<forall>p. specialFaithBroken p \<longrightarrow> underCharge p"
    and second: "\<forall>p. baptismalFidelityOffended p \<longrightarrow> underCharge p"
  shows "underCharge widow"
  using assms by metis

lemma innocents_argument_from_a_promise_made_to_god_and_the_comparison_of_widows_with_unveiled_virgins_have_separate_premises:
  fixes unveiled matureWidow :: "'case"
    and pledgedToGod disciplinaryCase maturePublicProfession :: "'case \<Rightarrow> bool"
  assumes promise: "pledgedToGod unveiled"
    and greaterRecipient: "\<forall>c. pledgedToGod c \<longrightarrow> disciplinaryCase c"
    and publicProfession: "maturePublicProfession matureWidow"
    and comparison: "\<forall>c. disciplinaryCase unveiled \<longrightarrow> maturePublicProfession c \<longrightarrow> disciplinaryCase c"
  shows "disciplinaryCase unveiled \<and> disciplinaryCase matureWidow"
  using assms by metis

lemma the_requirement_of_desisting_from_an_illicit_union_does_not_require_the_other_partys_physical_death:
  fixes amended unreformed :: "'case"
    and withdraws otherAlive admissible :: "'case \<Rightarrow> bool"
  assumes departure: "withdraws amended"
    and life: "otherAlive amended"
    and restoration: "\<forall>c. withdraws c \<longrightarrow> admissible c"
    and persistence: "\<not> withdraws unreformed"
    and requirement: "\<forall>c. admissible c \<longrightarrow> withdraws c"
  shows "(admissible amended \<and> otherAlive amended) \<and> \<not> admissible unreformed \<and> \<not> (\<forall>c. admissible c \<longrightarrow> \<not> otherAlive c)"
proof -
 have restored: "admissible amended \<and> otherAlive amended"
  by (rule forgoing_an_illicit_union_can_satisfy_the_interpreted_condition_without_the_other_partys_death[where amended=amended and withdraws=withdraws and partnerAlive=otherAlive and admissible=admissible, OF departure life restoration])
 show ?thesis using restored requirement persistence by blast
qed

lemma the_cited_ordering_of_faults_entails_the_comparisons_across_intervening_ranks:
  fixes fornication adultery incest other :: "'fault"
    and graver :: "'fault \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes first: "graver adultery fornication"
    and second: "graver incest adultery"
    and third: "graver other incest"
    and ordering: "\<forall>x y z. graver x y \<longrightarrow> graver y z \<longrightarrow> graver x z"
  shows "graver incest fornication \<and> graver other adultery \<and> graver other fornication"
  using assms by metis

lemma the_excuse_for_believing_a_captive_spouse_dead_and_the_charge_for_later_knowing_refusal_are_compatible:
  fixes initial afterReturn :: "'case"
    and priorBond secondValid honestMistake excused knows refuses blameworthy :: "'case \<Rightarrow> bool"
  assumes marriage: "priorBond initial"
    and exclusion: "\<forall>c. priorBond c \<longrightarrow> \<not> secondValid c"
    and ignorance: "honestMistake initial"
    and excuse: "\<forall>c. honestMistake c \<longrightarrow> excused c"
    and returnKnown: "knows afterReturn"
    and rejection: "refuses afterReturn"
    and charge: "\<forall>c. knows c \<longrightarrow> refuses c \<longrightarrow> blameworthy c"
  shows "(\<not> secondValid initial \<and> excused initial) \<and> blameworthy afterReturn"
proof -
 have earlier: "\<not> secondValid initial \<and> excused initial"
  by (rule an_existing_legal_bond_and_an_innocent_mistake_can_coexist_in_a_putative_second_union[where captivity=initial and priorBond=priorBond and secondValid=secondValid and honestMistake=honestMistake and excused=excused, OF marriage exclusion ignorance excuse])
 show ?thesis using earlier charge returnKnown rejection by blast
qed

lemma the_courts_ignorance_and_the_partners_different_knowledge_do_not_make_the_second_union_valid:
  fixes husband newPartner :: "'person"
    and knowsFirstBond excusedInitially :: "'person \<Rightarrow> bool"
    and priorBond secondValid compelledRespond limitedExcuse mayInitiate :: "bool"
  assumes first: "priorBond"
    and bar: "priorBond \<longrightarrow> \<not> secondValid"
    and knowledge: "knowsFirstBond husband"
    and ignorance: "\<not> knowsFirstBond newPartner"
    and honest: "\<forall>p. \<not> knowsFirstBond p \<longrightarrow> excusedInitially p"
    and obedience: "compelledRespond \<longrightarrow> limitedExcuse"
    and limited: "limitedExcuse \<longrightarrow> \<not> mayInitiate"
  shows "\<not> secondValid \<and> (knowsFirstBond husband \<and> excusedInitially newPartner) \<and> (compelledRespond \<longrightarrow> \<not> mayInitiate)"
  using assms by metis

definition IsProperVow ::
    "('u \<Rightarrow> 'p \<Rightarrow> bool) \<Rightarrow> ('p \<Rightarrow> bool) \<Rightarrow> ('p \<Rightarrow> bool) \<Rightarrow> ('p \<Rightarrow> bool) \<Rightarrow> 'u \<Rightarrow> bool" where
  "IsProperVow attests voluntary toGod concerningGod v \<longleftrightarrow>
    (\<exists>p. attests v p \<and> voluntary p \<and> toGod p \<and> concerningGod p)"

lemma a_proper_vow_attests_a_voluntary_promise_to_god_concerning_the_things_of_god:
  fixes v :: "'undertaking"
    and attests :: "'undertaking \<Rightarrow> 'promise \<Rightarrow> bool"
    and voluntary toGod concerningGod :: "'promise \<Rightarrow> bool"
  assumes proper: "IsProperVow attests voluntary toGod concerningGod v"
  shows "(\<exists>p. attests v p \<and> voluntary p \<and> toGod p \<and> concerningGod p) \<and> \<not> (\<forall>p. attests v p \<longrightarrow> \<not> toGod p)"
proof -
 obtain p where testimony: "attests v p" and freedom: "voluntary p" and recipient: "toGod p" and subjectMatter: "concerningGod p"
  using proper unfolding IsProperVow_def by blast
 show ?thesis using testimony freedom recipient subjectMatter by blast
qed

lemma the_common_baptismal_renunciation_is_an_instance_of_a_vow:
  fixes baptism :: "'undertaking"
    and common particular vow renounces :: "'undertaking \<Rightarrow> bool"
  assumes baptismal: "common baptism"
    and renunciation: "renounces baptism"
    and inclusion: "\<forall>u. common u \<longrightarrow> vow u"
    and distinction: "\<forall>u. common u \<longrightarrow> \<not> particular u"
  shows "(vow baptism \<and> renounces baptism) \<and> \<not> (\<forall>u. vow u \<longrightarrow> particular u)"
  using assms by metis

lemma the_foolish_vow_lombard_says_to_break_prevents_a_rule_of_performance_for_every_undertaking_called_a_vow:
  fixes foolish :: "'undertaking"
    and calledVow oughtBreak oughtPerform :: "'undertaking \<Rightarrow> bool"
  assumes usage: "calledVow foolish"
    and correction: "oughtBreak foolish"
    and incompatible: "\<forall>u. oughtBreak u \<longrightarrow> \<not> oughtPerform u"
  shows "(calledVow foolish \<and> \<not> oughtPerform foolish) \<and> \<not> (\<forall>u. calledVow u \<longrightarrow> oughtPerform u)"
  using assms by metis

lemma greater_responsibility_for_example_cannot_justify_a_lighter_penalty_for_the_same_adultery:
  fixes husband wife :: "'person"
    and exampleDuty penalty :: "'person \<Rightarrow> nat"
    and adulterous :: "'person \<Rightarrow> bool"
  assumes both: "adulterous husband \<and> adulterous wife"
    and greaterDuty: "exampleDuty wife < exampleDuty husband"
    and proportion: "\<forall>p q. adulterous p \<longrightarrow> adulterous q \<longrightarrow> exampleDuty p < exampleDuty q \<longrightarrow> penalty p < penalty q"
  shows "penalty wife < penalty husband \<and> \<not> (penalty husband < penalty wife) \<and> husband \<noteq> wife"
  using assms by (metis less_asym less_irrefl)

end
