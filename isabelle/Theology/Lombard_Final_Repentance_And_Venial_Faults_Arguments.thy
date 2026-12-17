theory Lombard_Final_Repentance_And_Venial_Faults_Arguments
  imports Lombard_Remission_And_Power_Of_The_Keys_Arguments
begin

lemma incomplete_outward_penance_can_coexist_with_sufficient_inward_contrition:
  fixes dying :: "'person"
    and completeOutward sufficientInward furtherPenalty :: "'person \<Rightarrow> bool"
  assumes unfinished: "\<not> completeOutward dying"
    and conversion: "sufficientInward dying"
    and justice: "\<forall>p. sufficientInward p \<longrightarrow> \<not> furtherPenalty p"
  shows "\<not> furtherPenalty dying \<and> \<not> completeOutward dying"
  using assms by metis

lemma an_assigned_satisfaction_can_be_completed_while_the_due_measure_is_still_unmet:
  fixes performed assigned required :: "nat"
  assumes obedient: "performed = assigned"
    and undervalued: "assigned < required"
  shows "performed = assigned \<and> \<not> required \<le> performed"
  using assms by auto

lemma an_emergency_exception_preserves_the_ordinary_requirement_of_episcopal_consultation:
  fixes urgent ordinary :: "'case"
    and emergency permitted :: "'case \<Rightarrow> bool"
  assumes exception: "emergency urgent"
    and concession: "\<forall>x. emergency x \<longrightarrow> permitted x"
    and regular: "\<not> emergency ordinary"
    and ordinaryRule: "\<forall>x. \<not> emergency x \<longrightarrow> \<not> permitted x"
  shows "permitted urgent \<and> \<not> (\<forall>x. permitted x)"
  using assms by metis

lemma the_presence_of_charity_at_death_does_not_exclude_an_unrenounced_venial_attachment:
  fixes departing :: "'person"
    and charity venialAttachment sinless :: "'person \<Rightarrow> bool"
  assumes foundation: "charity departing"
    and lingering: "venialAttachment departing"
    and purity: "\<forall>p. sinless p \<longrightarrow> \<not> venialAttachment p"
  shows "charity departing \<and> \<not> (\<forall>p. charity p \<longrightarrow> sinless p)"
  using assms by metis

lemma admitting_venial_faults_does_not_imply_building_with_combustible_materials:
  fixes mature :: "'person"
    and veniallySins attached buildsWood :: "'person \<Rightarrow> bool"
  assumes fault: "veniallySins mature"
    and detached: "\<not> attached mature"
    and figure: "\<forall>p. buildsWood p \<longrightarrow> attached p"
  shows "\<not> (\<forall>p. veniallySins p \<longrightarrow> buildsWood p)"
  using assms by metis

lemma forgetfulness_can_explain_omitting_a_fault_without_a_choice_to_conceal_it:
  fixes forgotten :: "'fault"
    and remembered named hides :: "'fault \<Rightarrow> bool"
  assumes forgot: "\<not> remembered forgotten"
    and notParticular: "\<not> named forgotten"
    and intention: "\<forall>x. hides x \<longrightarrow> remembered x"
  shows "\<not> named forgotten \<and> \<not> hides forgotten"
  using assms by metis

lemma an_acknowledgment_of_a_known_false_offense_cannot_be_truthful_confession:
  fixes invented :: "'fault"
    and committed alleged :: "'fault \<Rightarrow> bool"
    and truthful :: "bool"
  assumes innocence: "\<not> committed invented"
    and accusation: "alleged invented"
    and truthCondition: "truthful \<longrightarrow> (\<forall>x. alleged x \<longrightarrow> committed x)"
  shows "\<not> truthful"
  using assms by metis

lemma failure_to_find_a_priest_before_death_does_not_forbid_an_oblation_in_the_attested_case:
  fixes traveler :: "'person"
    and spokeToPriest earnestlySought eligibleForOblation :: "'person \<Rightarrow> bool"
  assumes intent: "earnestlySought traveler"
    and prevented: "\<not> spokeToPriest traveler"
    and council: "eligibleForOblation traveler"
  shows "(\<exists>p. earnestlySought p \<and> \<not> spokeToPriest p \<and> eligibleForOblation p) \<and> \<not> (\<forall>p. eligibleForOblation p \<longrightarrow> spokeToPriest p)"
  using assms by metis

lemma the_ignorant_guides_exception_does_not_authorize_leaving_a_priest_from_contempt:
  fixes avoidIgnorance contempt :: "'case"
    and changesPriest licensed :: "'case \<Rightarrow> bool"
  assumes first: "changesPriest avoidIgnorance \<and> licensed avoidIgnorance"
    and second: "changesPriest contempt \<and> \<not> licensed contempt"
  shows "\<not> (\<forall>c. changesPriest c \<longrightarrow> licensed c) \<and> \<not> (\<forall>c. changesPriest c \<longrightarrow> \<not> licensed c)"
  using assms by metis

lemma admitting_a_dying_penitent_and_guaranteeing_the_inward_quality_of_the_conversion_are_distinct_judgments:
  fixes candidate :: "'person"
    and requests canReceive heartKnown canCertifyFinalState :: "'person \<Rightarrow> bool"
  assumes request: "requests candidate"
    and offer: "\<forall>p. requests p \<longrightarrow> canReceive p"
    and hidden: "\<not> heartKnown candidate"
    and knowledge: "\<forall>p. canCertifyFinalState p \<longrightarrow> heartKnown p"
  shows "canReceive candidate \<and> \<not> canCertifyFinalState candidate \<and> \<not> (\<forall>p. canReceive p \<longrightarrow> canCertifyFinalState p)"
  using assms by metis

lemma the_departure_of_the_opportunity_to_sin_does_not_by_itself_show_a_freely_chosen_renunciation:
  fixes afraid changed :: "'person"
    and cannotAct lovesGod genuine :: "'person \<Rightarrow> bool"
  assumes restraint: "cannotAct afraid"
    and fearAlone: "\<not> lovesGod afraid"
    and loveNeeded: "\<forall>p. genuine p \<longrightarrow> lovesGod p"
    and late: "cannotAct changed"
    and conversion: "genuine changed"
  shows "(cannotAct afraid \<and> \<not> genuine afraid) \<and> (cannotAct changed \<and> genuine changed) \<and> \<not> (\<forall>p. cannotAct p \<longrightarrow> genuine p)"
  using assms by metis

lemma the_remission_of_eternal_penalty_can_coexist_with_a_remaining_temporal_penalty:
  fixes penitent :: "'person"
    and trulyTurns liableEternally debtUnmet temporalPurgation :: "'person \<Rightarrow> bool"
  assumes conversion: "trulyTurns penitent"
    and mercy: "\<forall>p. trulyTurns p \<longrightarrow> \<not> liableEternally p"
    and shortfall: "debtUnmet penitent"
    and justice: "\<forall>p. trulyTurns p \<longrightarrow> debtUnmet p \<longrightarrow> temporalPurgation p"
  shows "\<not> liableEternally penitent \<and> temporalPurgation penitent \<and> \<not> (\<forall>p. \<not> liableEternally p \<longrightarrow> \<not> temporalPurgation p)"
  using assms by metis

lemma the_good_thiefs_late_pardon_establishes_possibility_but_supplies_no_license_to_delay_conversion:
  fixes thief other :: "'person"
    and late pardoned mayDelay :: "'person \<Rightarrow> bool"
  assumes lateThief: "late thief"
    and mercy: "pardoned thief"
    and otherCase: "\<not> mayDelay other"
  shows "(\<exists>p. late p \<and> pardoned p) \<and> \<not> (\<forall>p. mayDelay p) \<and> \<not> (\<forall>p. late p \<longrightarrow> pardoned p \<longrightarrow> (\<forall>q. mayDelay q))"
  using assms by metis

lemma the_medical_analogy_distinguishes_a_change_from_fatal_to_survivable_illness_from_completed_healing:
  fixes before treated :: "'stage"
    and fatal wouldSurvive stillIll :: "'stage \<Rightarrow> bool"
  assumes earlier: "fatal before"
    and care: "wouldSurvive treated"
    and incompatible: "\<forall>s. wouldSurvive s \<longrightarrow> \<not> fatal s"
    and residual: "stillIll treated"
  shows "(\<not> fatal treated \<and> stillIll treated) \<and> before \<noteq> treated \<and> \<not> (\<forall>s. \<not> fatal s \<longrightarrow> \<not> stillIll s)"
  using assms by metis

lemma two_equal_terms_of_assigned_penance_do_not_disclose_equal_amounts_of_inward_contrition:
  fixes a b :: "'penitent"
    and duration sorrow :: "'penitent \<Rightarrow> nat"
  assumes sameTime: "duration a = duration b"
    and differentHearts: "sorrow a \<noteq> sorrow b"
  shows "\<not> (\<exists>measure. \<forall>p. sorrow p = measure (duration p))"
  using assms by metis

lemma the_thiefs_outward_incompletion_opposes_a_rule_requiring_every_departing_penitent_to_complete_the_prescribed_duration:
  fixes thief :: "'person"
    and outwardComplete inwardSufficient furtherPenalty :: "'person \<Rightarrow> bool"
  assumes timing: "\<not> outwardComplete thief"
    and conversion: "inwardSufficient thief"
    and justice: "\<forall>p. inwardSufficient p \<longrightarrow> \<not> furtherPenalty p"
  shows "(\<not> furtherPenalty thief \<and> \<not> outwardComplete thief) \<and> \<not> (\<forall>p. \<not> furtherPenalty p \<longrightarrow> outwardComplete p)"
proof -
  have outcome: "\<not> furtherPenalty thief \<and> \<not> outwardComplete thief"
    by (rule incomplete_outward_penance_can_coexist_with_sufficient_inward_contrition[where dying=thief and completeOutward=outwardComplete and sufficientInward=inwardSufficient and furtherPenalty=furtherPenalty, OF timing conversion justice])
  show ?thesis using outcome by blast
qed

lemma notifying_a_dying_penitent_of_a_measure_and_imposing_it_after_recovery_are_different_acts:
  fixes danger recovery :: "'stage"
    and informed measureNowImposed recovered mustObserve :: "'stage \<Rightarrow> bool"
  assumes notice: "informed danger"
    and restraint: "\<not> measureNowImposed danger"
    and survival: "recovered recovery"
    and assigned: "measureNowImposed recovery"
    and rule: "\<forall>s. recovered s \<longrightarrow> measureNowImposed s \<longrightarrow> mustObserve s"
  shows "(informed danger \<and> \<not> measureNowImposed danger) \<and> mustObserve recovery \<and> danger \<noteq> recovery"
  using assms by metis

lemma credible_witnesses_to_an_earlier_request_can_supply_evidence_after_a_dying_person_loses_the_ability_to_speak:
  fixes dying :: "'person"
    and requested earlierWitness speaksNow assist :: "'person \<Rightarrow> bool"
  assumes request: "requested dying"
    and evidence: "earlierWitness dying"
    and loss: "\<not> speaksNow dying"
    and rule: "\<forall>p. requested p \<longrightarrow> earlierWitness p \<longrightarrow> assist p"
  shows "assist dying \<and> \<not> speaksNow dying \<and> \<not> (\<forall>p. assist p \<longrightarrow> speaksNow p)"
  using assms by metis

lemma the_exception_in_extremis_and_the_instruction_to_consult_an_absent_bishop_require_both_canons_to_be_kept_in_view:
  fixes ordinary extreme :: "'case"
    and bishopAbsent urgent consultPossible consultRequired separatelyAuthorized :: "'case \<Rightarrow> bool"
  assumes first: "bishopAbsent ordinary \<and> urgent ordinary \<and> consultPossible ordinary"
    and second: "bishopAbsent extreme \<and> urgent extreme \<and> \<not> consultPossible extreme"
    and consult: "\<forall>c. bishopAbsent c \<longrightarrow> urgent c \<longrightarrow> consultPossible c \<longrightarrow> consultRequired c"
    and exception: "\<forall>c. bishopAbsent c \<longrightarrow> urgent c \<longrightarrow> \<not> consultPossible c \<longrightarrow> separatelyAuthorized c"
  shows "consultRequired ordinary \<and> separatelyAuthorized extreme \<and> ordinary \<noteq> extreme"
  using assms by metis

lemma permission_for_delegated_consecration_of_virgins_does_not_extend_to_confection_of_chrism:
  fixes consecration chrism :: "'act"
    and delegable authorized permitted :: "'act \<Rightarrow> bool"
  assumes mandate: "authorized consecration"
    and delegation: "delegable consecration"
    and permission: "\<forall>a. authorized a \<longrightarrow> delegable a \<longrightarrow> permitted a"
    and reserved: "\<not> permitted chrism"
  shows "permitted consecration \<and> \<not> permitted chrism \<and> consecration \<noteq> chrism"
  using assms by metis

lemma the_councils_rule_for_an_oblation_requires_prevention_and_testimony_in_addition_to_missing_confession:
  fixes traveler :: "'person"
    and soughtPriest overtaken goodWitness allowsOblation allowsRansom :: "'person \<Rightarrow> bool"
  assumes journey: "soughtPriest traveler"
    and death: "overtaken traveler"
    and testimony: "goodWitness traveler"
    and canon: "\<forall>p. soughtPriest p \<longrightarrow> overtaken p \<longrightarrow> goodWitness p \<longrightarrow> allowsOblation p \<and> allowsRansom p"
  shows "allowsOblation traveler \<and> allowsRansom traveler"
  using assms by metis

lemma the_exclusion_of_one_offense_in_both_ages_does_not_alone_entail_a_future_pardon_of_some_other_offense:
  fixes specified :: "'offense"
  shows "\<not> (\<forall>pardon::'offense \<Rightarrow> bool \<Rightarrow> bool. (\<not> pardon specified False \<and> \<not> pardon specified True) \<longrightarrow> (\<exists>f. pardon f True))"
proof
  assume bare: "\<forall>pardon::'offense \<Rightarrow> bool \<Rightarrow> bool. (\<not> pardon specified False \<and> \<not> pardon specified True) \<longrightarrow> (\<exists>f. pardon f True)"
  from spec[OF bare, of "\<lambda>(_::'offense) (_::bool). False"] show False by simp
qed

lemma the_ordering_of_wood_hay_and_stubble_marks_different_durations_of_purification_under_the_interpretation:
  fixes wood hay stubble :: "'material"
    and attachment duration :: "'material \<Rightarrow> nat"
  assumes first: "attachment stubble < attachment hay"
    and second: "attachment hay < attachment wood"
    and rule: "\<forall>a b. attachment a < attachment b \<longrightarrow> duration a < duration b"
  shows "duration stubble < duration hay \<and> duration hay < duration wood \<and> duration stubble < duration wood"
using assms by (meson less_trans)

lemma the_external_works_associated_with_precious_materials_do_not_suffice_without_the_determining_intention:
  fixes mixed :: "'person"
    and contemplates lovesNeighbor doesGood aimsOnlyAtGod buildsPrecious :: "'person \<Rightarrow> bool"
  assumes acts: "contemplates mixed \<and> lovesNeighbor mixed \<and> doesGood mixed"
    and worldly: "\<not> aimsOnlyAtGod mixed"
    and character: "\<forall>p. buildsPrecious p \<longrightarrow> aimsOnlyAtGod p"
  shows "(contemplates mixed \<and> lovesNeighbor mixed \<and> doesGood mixed \<and> \<not> buildsPrecious mixed) \<and> \<not> (\<forall>p. contemplates p \<longrightarrow> lovesNeighbor p \<longrightarrow> doesGood p \<longrightarrow> buildsPrecious p)"
  using assms by metis

lemma preferring_worldly_goods_to_christ_would_destroy_the_foundation_assumed_by_the_wooden_building:
  fixes lesser inverted :: "'person"
    and worldlyAttachment prefersWorld foundation savedThroughFoundation :: "'person \<Rightarrow> bool"
  assumes attached: "worldlyAttachment lesser"
    and keeps: "foundation lesser"
    and promise: "\<forall>p. foundation p \<longrightarrow> savedThroughFoundation p"
    and inversion: "prefersWorld inverted"
    and conflict: "\<forall>p. prefersWorld p \<longrightarrow> \<not> foundation p"
  shows "(worldlyAttachment lesser \<and> foundation lesser \<and> savedThroughFoundation lesser) \<and> \<not> foundation inverted \<and> lesser \<noteq> inverted"
  using assms by metis

lemma a_saved_person_dying_with_an_unremoved_attachment_requires_some_removal_after_this_life_if_final_purity_is_required:
  fixes attachment :: "'fault"
    and inThisLife afterward finallyRemoved :: "'fault \<Rightarrow> bool"
  assumes untreated: "\<not> inThisLife attachment"
    and salvationRequires: "finallyRemoved attachment"
    and times: "\<forall>f. finallyRemoved f \<longrightarrow> inThisLife f \<or> afterward f"
  shows "afterward attachment \<and> (\<exists>f. \<not> inThisLife f \<and> afterward f)"
  using assms by metis

lemma the_qualification_to_light_faults_is_unexplained_by_a_reading_about_outstanding_penalties_alone:
  fixes grave :: "'fault"
    and light outstandingPenalty :: "'fault \<Rightarrow> bool"
  assumes serious: "\<not> light grave"
    and residue: "outstandingPenalty grave"
  shows "(\<exists>f. outstandingPenalty f \<and> \<not> light f) \<and> \<not> (\<forall>f. outstandingPenalty f \<longrightarrow> light f)"
  using assms by metis

lemma a_truthful_general_confession_can_include_a_forgotten_grave_fault_without_informing_god_of_a_new_fact:
  fixes forgotten :: "'fault"
    and knownWhenDone knownBeforeSpeech includesGenerally remembers :: "'fault \<Rightarrow> bool"
  assumes witness: "knownWhenDone forgotten"
    and knowledge: "\<forall>f. knownWhenDone f \<longrightarrow> knownBeforeSpeech f"
    and scope: "includesGenerally forgotten"
    and memory: "\<not> remembers forgotten"
  shows "(knownBeforeSpeech forgotten \<and> includesGenerally forgotten \<and> \<not> remembers forgotten) \<and> \<not> (\<forall>f. includesGenerally f \<longrightarrow> \<not> knownBeforeSpeech f)"
proof -
  have learned: "knownBeforeSpeech forgotten \<and> \<not> (\<forall>f. includesGenerally f \<longrightarrow> \<not> knownBeforeSpeech f)"
    by (rule telling_god_a_fault_already_known_cannot_be_what_first_informs_him_of_it[where fault=forgotten and knownWhenDone=knownWhenDone and knownBeforeSpeech=knownBeforeSpeech and tellsGod=includesGenerally, OF witness knowledge scope])
  show ?thesis using learned scope memory by blast
qed

lemma the_ordinary_sufficiency_of_general_confession_for_innumerable_venial_faults_does_not_abolish_every_case_of_specific_confession:
  fixes remembered ordinary :: "'fault"
    and grave known venial recurrent individuallyRequired generalSuffices :: "'fault \<Rightarrow> bool"
  assumes serious: "grave remembered"
    and available: "known remembered"
    and rule: "\<forall>f. grave f \<longrightarrow> known f \<longrightarrow> individuallyRequired f"
    and light: "venial ordinary"
    and occasional: "\<not> recurrent ordinary"
    and daily: "\<forall>f. venial f \<longrightarrow> \<not> recurrent f \<longrightarrow> generalSuffices f"
  shows "individuallyRequired remembered \<and> generalSuffices ordinary"
  using assms by metis

lemma an_invented_fault_does_not_become_a_truthful_confession_by_being_claimed_for_humility:
  fixes statement :: "'act"
    and assertsUncommitted truthful lie newFault :: "'act \<Rightarrow> bool"
  assumes falseAttribution: "assertsUncommitted statement"
    and truth: "\<forall>a. assertsUncommitted a \<longrightarrow> \<not> truthful a"
    and intentional: "\<forall>a. assertsUncommitted a \<longrightarrow> lie a"
    and wrong: "\<forall>a. lie a \<longrightarrow> newFault a"
  shows "\<not> truthful statement \<and> newFault statement \<and> \<not> (\<forall>a. assertsUncommitted a \<longrightarrow> \<not> newFault a)"
  using assms by metis

lemma the_confessors_duty_against_disclosure_applies_both_to_a_relative_and_to_a_stranger:
  fixes kin stranger :: "'recipient"
    and discloses permittedToHear :: "'recipient \<Rightarrow> bool"
    and liableToDeposition :: "bool"
  assumes relative: "\<not> permittedToHear kin"
    and outsider: "\<not> permittedToHear stranger"
    and rule: "\<forall>r. discloses r \<longrightarrow> \<not> permittedToHear r \<longrightarrow> liableToDeposition"
  shows "(discloses kin \<longrightarrow> liableToDeposition) \<and> (discloses stranger \<longrightarrow> liableToDeposition)"
  using assms by metis

lemma transfer_to_another_priest_with_consent_or_for_ignorance_does_not_authorize_transfer_from_contempt_alone:
  fixes permittedCase ignorantGuide contempt :: "'case"
    and consent previousIgnorance receivesLawfully :: "'case \<Rightarrow> bool"
  assumes permission: "consent permittedCase"
    and exception: "previousIgnorance ignorantGuide"
    and noConsent: "\<not> consent contempt"
    and noIgnorance: "\<not> previousIgnorance contempt"
    and canon: "\<forall>c. receivesLawfully c \<longleftrightarrow> consent c \<or> previousIgnorance c"
  shows "receivesLawfully permittedCase \<and> receivesLawfully ignorantGuide \<and> \<not> receivesLawfully contempt"
  using assms by metis

lemma the_three_timings_augustine_permits_for_a_purifying_trial_leave_both_the_present_and_the_future_case_open:
  fixes onlyHere both onlyAfter :: "'reading"
    and admitted now later :: "'reading \<Rightarrow> bool"
  assumes options: "admitted onlyHere \<and> admitted both \<and> admitted onlyAfter"
    and first: "now onlyHere \<and> \<not> later onlyHere"
    and second: "now both \<and> later both"
    and third: "\<not> now onlyAfter \<and> later onlyAfter"
  shows "(onlyHere \<noteq> both \<and> both \<noteq> onlyAfter \<and> onlyHere \<noteq> onlyAfter) \<and> (\<exists>r. admitted r \<and> later r) \<and> \<not> (\<forall>r. admitted r \<longrightarrow> later r) \<and> \<not> (\<forall>r. admitted r \<longrightarrow> now r) \<and> \<not> (\<forall>r. admitted r \<longrightarrow> \<not> (now r \<and> later r))"
  using assms by metis

lemma lasting_security_of_the_builder_does_not_make_a_transitory_penalty_mild:
  fixes presentTrial laterTrial :: "'course"
    and saved transient earthly :: "'course \<Rightarrow> bool"
    and severity :: "'course \<Rightarrow> nat"
  assumes completion: "saved laterTrial"
    and passes: "transient laterTrial"
    and exampleEarthly: "earthly presentTrial"
    and comparison: "\<forall>c. earthly c \<longrightarrow> severity c < severity laterTrial"
  shows "(saved laterTrial \<and> transient laterTrial \<and> severity presentTrial < severity laterTrial) \<and> presentTrial \<noteq> laterTrial \<and> \<not> (\<forall>c. saved c \<longrightarrow> transient c \<longrightarrow> severity c \<le> severity presentTrial)"
proof -
 have more: "severity presentTrial < severity laterTrial" using comparison exampleEarthly by blast
 have different: "presentTrial \<noteq> laterTrial" using more by auto
 have notLe: "\<not> severity laterTrial \<le> severity presentTrial" using more by simp
 show ?thesis using completion passes more different notLe by blast
qed

lemma the_burning_of_the_building_has_two_readings_in_the_masters_pauline_gloss_while_the_foundation_preserves_the_builder:
  fixes lessGlory penal :: "'reading"
    and loses reducedGlory hasPenalty foundation saved :: "'reading \<Rightarrow> bool"
  assumes accounts: "loses lessGlory \<and> loses penal"
    and first: "reducedGlory lessGlory"
    and second: "hasPenalty penal"
    and endures: "foundation lessGlory \<and> foundation penal"
    and preserves: "\<forall>r. foundation r \<longrightarrow> saved r"
  shows "(loses lessGlory \<and> reducedGlory lessGlory \<and> saved lessGlory) \<and> (loses penal \<and> hasPenalty penal \<and> saved penal) \<and> \<not> (\<forall>r. loses r \<longrightarrow> \<not> saved r)"
  using assms by metis

lemma the_difference_of_duration_proposed_for_some_faithful_persons_does_not_extend_their_outcome_to_an_unremitted_grave_offense:
  fixes wood hay stubble :: "'material"
    and attachment duration :: "'material \<Rightarrow> nat"
    and unrepentant :: "'person"
    and grave remitted included :: "'person \<Rightarrow> bool"
  assumes first: "attachment stubble < attachment hay"
    and second: "attachment hay < attachment wood"
    and orderRule: "\<forall>a b. attachment a < attachment b \<longrightarrow> duration a < duration b"
    and offense: "grave unrepentant"
    and remains: "\<not> remitted unrepentant"
    and restriction: "\<forall>p. included p \<longrightarrow> grave p \<longrightarrow> remitted p"
  shows "(duration stubble < duration hay \<and> duration hay < duration wood \<and> duration stubble < duration wood) \<and> \<not> included unrepentant \<and> \<not> (\<forall>p. grave p \<longrightarrow> included p)"
proof -
 note times = the_ordering_of_wood_hay_and_stubble_marks_different_durations_of_purification_under_the_interpretation[where wood=wood and hay=hay and stubble=stubble and attachment=attachment and duration=duration, OF first second orderRule]
 show ?thesis using times remains restriction offense by blast
qed

lemma the_living_person_who_neglected_a_promise_after_recovery_is_blamed_while_the_possibility_of_a_later_return_keeps_exhortation_open:
  fixes illness recovery maturity :: "'stage"
    and precedes :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
    and requested neglects fulfills alive :: "'stage \<Rightarrow> bool"
    and despair :: "bool"
  assumes earlier: "precedes illness recovery \<and> precedes recovery maturity"
    and petition: "requested illness"
    and failure: "neglects recovery \<and> alive recovery"
    and later: "fulfills maturity"
    and finality: "despair \<longrightarrow> (\<forall>t. precedes recovery t \<longrightarrow> \<not> fulfills t)"
  shows "(requested illness \<and> alive recovery \<and> neglects recovery \<and> \<not> despair) \<and> (\<exists>t. precedes recovery t \<and> fulfills t) \<and> \<not> (\<forall>t v. neglects t \<longrightarrow> precedes t v \<longrightarrow> \<not> fulfills v)"
  using assms by metis

lemma an_evening_offering_can_be_perfect_at_the_end_whether_the_penitential_course_began_early_or_late:
  fixes thief steady :: "'person"
    and atEnd beganLate pardoned mayDelay :: "'person \<Rightarrow> bool"
  assumes thiefAtEnd: "atEnd thief \<and> beganLate thief \<and> pardoned thief"
    and perseverance: "atEnd steady \<and> \<not> beganLate steady"
    and practical: "\<not> mayDelay steady"
  shows "(\<exists>p. atEnd p \<and> beganLate p \<and> pardoned p) \<and> (\<exists>p. atEnd p \<and> \<not> beganLate p) \<and> \<not> (\<forall>p. atEnd p \<longrightarrow> beganLate p) \<and> \<not> (\<forall>p. beganLate p \<longrightarrow> pardoned p \<longrightarrow> (\<forall>q. mayDelay q))"
proof -
 note thiefCase = the_good_thiefs_late_pardon_establishes_possibility_but_supplies_no_license_to_delay_conversion[where thief=thief and other=steady and late=beganLate and pardoned=pardoned and mayDelay=mayDelay, OF conjunct1[OF conjunct2[OF thiefAtEnd]] conjunct2[OF conjunct2[OF thiefAtEnd]] practical]
 show ?thesis using thiefCase thiefAtEnd perseverance by blast
qed

lemma the_hope_of_eventual_salvation_does_not_make_a_finite_purgation_lighter_than_every_suffering_borne_in_this_life:
  fixes penitent :: "'person"
    and purging martyrdom criminalPenalty :: "'suffering"
    and trulyTurns liableEternally debtUnmet temporalPurgation :: "'person \<Rightarrow> bool"
    and inThisLife :: "'suffering \<Rightarrow> bool"
    and severity :: "'suffering \<Rightarrow> nat"
  assumes conversion: "trulyTurns penitent"
    and mercy: "\<forall>p. trulyTurns p \<longrightarrow> \<not> liableEternally p"
    and shortfall: "debtUnmet penitent"
    and justice: "\<forall>p. trulyTurns p \<longrightarrow> debtUnmet p \<longrightarrow> temporalPurgation p"
    and examples: "inThisLife martyrdom \<and> inThisLife criminalPenalty"
    and comparison: "\<forall>s. inThisLife s \<longrightarrow> severity s < severity purging"
  shows "(\<not> liableEternally penitent \<and> temporalPurgation penitent) \<and> (severity martyrdom < severity purging \<and> severity criminalPenalty < severity purging) \<and> \<not> inThisLife purging"
proof -
 note release = the_remission_of_eternal_penalty_can_coexist_with_a_remaining_temporal_penalty[where penitent=penitent and trulyTurns=trulyTurns and liableEternally=liableEternally and debtUnmet=debtUnmet and temporalPurgation=temporalPurgation, OF conversion mercy shortfall justice]
 have grades: "severity martyrdom < severity purging \<and> severity criminalPenalty < severity purging" using comparison examples by blast
 have outside: "\<not> inThisLife purging" using comparison by (metis less_irrefl)
 show ?thesis using release grades outside by blast
qed

end
