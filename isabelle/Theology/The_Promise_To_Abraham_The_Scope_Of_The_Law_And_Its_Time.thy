theory The_Promise_To_Abraham_The_Scope_Of_The_Law_And_Its_Time
  imports Relevant_Qualifications_And_Stewardship_Of_Office_Disputed Lombard_Institution_And_Prefiguration_Arguments The_Goodness_Of_The_Mosaic_Law_And_The_Office_Of_Its_Messengers
begin

lemma isaiahs_light_to_the_nations_requires_every_nation_to_receive_the_same_preparatory_law_only_if_means_and_end_have_identical_recipients:
  fixes includedInEnd receivesPreparation :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. includedInEnd p"
    "\<forall> p. includedInEnd p \<longrightarrow> receivesPreparation p"
  shows "\<forall> p. receivesPreparation p"
  using assms by blast

lemma one_people_can_be_the_historical_source_of_christs_human_lineage_while_people_beyond_it_share_the_promised_end:
  fixes israel other :: "'p"
    and givesLineage includedInEnd :: "'p \<Rightarrow> bool"
  assumes "givesLineage israel"
    "\<not> givesLineage other"
    "\<forall> p. includedInEnd p"
  shows "(givesLineage israel \<and> includedInEnd other) \<and> \<not> (\<forall> p. includedInEnd p \<longrightarrow> givesLineage p)"
  using assms by blast

lemma peters_recognition_of_the_god_fearing_in_every_nation_would_exclude_particular_election_if_acceptance_demanded_the_same_grant:
  fixes outsider :: "'p"
    and fears doesRight acceptable receivesSpecialGrant :: "'p \<Rightarrow> bool"
  assumes "fears outsider \<and> doesRight outsider"
    "\<forall> p. fears p \<longrightarrow> doesRight p \<longrightarrow> acceptable p"
    "\<forall> p. acceptable p \<longrightarrow> receivesSpecialGrant p"
  shows "receivesSpecialGrant outsider"
  using assms by blast

lemma an_unowed_gift_of_election_does_not_fall_under_the_stewards_obligation_to_distribute_preexisting_common_claims:
  fixes election share :: "'g"
    and gratuitous owed settlesDebt :: "'g \<Rightarrow> bool"
  assumes "gratuitous election"
    "\<forall> g. gratuitous g \<longrightarrow> \<not> owed g"
    "\<forall> g. settlesDebt g \<longrightarrow> owed g"
    "settlesDebt share"
  shows "(gratuitous election \<and> \<not> settlesDebt election) \<and> owed share \<and> election \<noteq> share"
proof -
  note gift = a_gratuitous_divine_gift_and_an_amount_owed_in_justice_have_different_conditions_of_claim[where grace=election and gratuitous=gratuitous and alreadyOwed=owed and settlesDebt=settlesDebt, OF assms(1-3)]
  from gift assms(3,4) show ?thesis by metis
qed

lemma assigning_angelic_ministries_to_every_nation_entails_the_same_legislation_only_if_one_benefit_brings_all_others:
  fixes hasGuardian receivesProvision receivesLaw :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. hasGuardian p"
    "\<forall> p. receivesProvision p"
    "\<forall> p. hasGuardian p \<longrightarrow> receivesProvision p \<longrightarrow> receivesLaw p"
  shows "\<forall> p. receivesLaw p"
  using assms by blast

lemma the_psalms_provision_for_humans_and_animals_exhibits_a_wider_class_of_benefits_than_a_specific_gift_of_grace:
  fixes person beast :: "'p"
    and naturallySupported guardian specialGrant :: "'p \<Rightarrow> bool"
  assumes "naturallySupported person \<and> naturallySupported beast"
    "guardian person"
    "\<not> specialGrant beast"
  shows "(naturallySupported person \<and> guardian person) \<and> \<not> (\<forall> p. naturallySupported p \<longrightarrow> specialGrant p)"
  using assms by blast

lemma pauls_oracles_entrusted_to_israel_and_the_psalms_distinction_of_nations_identify_a_particular_trust:
  fixes israel other :: "'p"
    and entrustedOracles receivedJudgments :: "'p \<Rightarrow> bool"
  assumes "entrustedOracles israel"
    "receivedJudgments israel \<and> \<not> receivedJudgments other"
  shows "(entrustedOracles israel \<and> receivedJudgments israel) \<and> \<not> (\<forall> p. receivedJudgments p)"
  using assms by blast

lemma the_law_despite_the_golden_calf_does_not_support_the_claim_that_its_recipients_earned_it_by_unbroken_fidelity:
  fixes israel :: "'p"
    and inheritsPromise setApart receivesLaw faithfulThroughout :: "'p \<Rightarrow> bool"
  assumes "inheritsPromise israel"
    "\<forall> p. inheritsPromise p \<longrightarrow> setApart p"
    "\<forall> p. setApart p \<longrightarrow> receivesLaw p"
    "\<not> faithfulThroughout israel"
  shows "(receivesLaw israel \<and> \<not> faithfulThroughout israel) \<and> \<not> (\<forall> p. receivesLaw p \<longrightarrow> faithfulThroughout p)"
proof -
  note law = the_historical_choice_of_a_people_follows_the_prior_promise[where people=israel and inheritsPromise=inheritsPromise and setApart=setApart and receivesLaw=receivesLaw, OF assms(1-3)]
  from law assms(4) show ?thesis by blast
qed

lemma the_universal_kingship_of_god_in_the_psalm_implies_universal_obligation_under_each_enactment_only_by_ignoring_its_addressees:
  fixes subjects boundYet :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. subjects p"
    "\<forall> p. subjects p \<longrightarrow> boundYet p"
  shows "\<forall> p. boundYet p"
  using assms by blast

lemma a_subject_outside_the_special_household_remains_bound_by_a_common_precept_without_being_bound_by_the_household_ordinance:
  fixes other :: "'p"
    and belongs common particular :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. common p"
    "\<forall> p. particular p \<longrightarrow> belongs p"
    "\<not> belongs other"
  shows "(common other \<and> \<not> particular other) \<and> \<not> (\<forall> p. common p \<longrightarrow> particular p)"
proof -
  note domains = the_natural_and_positive_precepts_have_different_domains[where outsider=other and inCommunity=belongs and naturalDuty=common and specialDuty=particular, OF assms]
  from domains show ?thesis by blast
qed

lemma the_objection_from_deuteronomys_curse_compares_burdens_under_an_additional_standard_for_who_is_worse_off:
  fixes israel gentile :: "'p"
    and owesRite canReachEnd :: "'p \<Rightarrow> bool"
    and worse :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "owesRite israel \<and> \<not> owesRite gentile"
    "canReachEnd gentile"
    "\<forall> a b. owesRite a \<longrightarrow> \<not> owesRite b \<longrightarrow> canReachEnd b \<longrightarrow> worse a b"
  shows "worse israel gentile"
  using assms by blast

lemma the_obligations_of_a_special_calling_can_exhibit_the_prerogative_of_closeness_in_divine_worship:
  fixes people :: "'p"
    and addedDuty closerInWorship honoredInThisRespect :: "'p \<Rightarrow> bool"
  assumes "addedDuty people"
    "\<forall> p. addedDuty p \<longrightarrow> closerInWorship p"
    "\<forall> p. closerInWorship p \<longrightarrow> honoredInThisRespect p"
  shows "(addedDuty people \<and> honoredInThisRespect people) \<and> \<not> (\<forall> p. addedDuty p \<longrightarrow> \<not> honoredInThisRespect p)"
  using assms by blast

lemma a_foreigners_admission_to_passover_under_a_condition_establishes_universal_necessity_only_if_every_helpful_admission_is_necessary_for_salvation:
  fixes stranger :: "'p"
    and mayEnter canBenefit requiresRite :: "'p \<Rightarrow> bool"
  assumes "mayEnter stranger"
    "\<forall> p. mayEnter p \<longrightarrow> canBenefit p"
    "\<forall> p. canBenefit p \<longrightarrow> requiresRite p"
  shows "requiresRite stranger"
  using assms by blast

lemma a_more_secure_way_can_explain_admission_without_making_that_particular_way_a_necessary_condition_of_the_end:
  fixes outsider :: "'p"
    and mayEnter profitsFromEntry canAttainOutside requiresEntry :: "'p \<Rightarrow> bool"
  assumes "mayEnter outsider"
    "\<forall> p. mayEnter p \<longrightarrow> profitsFromEntry p"
    "canAttainOutside outsider"
    "\<forall> p. requiresEntry p \<longrightarrow> \<not> canAttainOutside p"
  shows "(profitsFromEntry outsider \<and> \<not> requiresEntry outsider) \<and> \<not> (\<forall> p. profitsFromEntry p \<longrightarrow> requiresEntry p)"
  using assms by blast

lemma a_gentile_guided_to_god_without_the_special_observances_defeats_their_universal_necessity:
  fixes stranger :: "'p"
    and guided reachesGod keepsSpecialRites :: "'p \<Rightarrow> bool"
  assumes "guided stranger"
    "\<forall> p. guided p \<longrightarrow> reachesGod p"
    "\<not> keepsSpecialRites stranger"
  shows "(\<exists> p. reachesGod p \<and> \<not> keepsSpecialRites p) \<and> \<not> (\<forall> p. reachesGod p \<longrightarrow> keepsSpecialRites p)"
  using assms by blast

lemma the_immediate_need_of_a_remedy_after_the_fall_determines_the_date_of_mosaic_law_only_if_every_preparation_must_be_given_as_soon_as_the_end_is_needed:
  fixes first :: "'t"
    and needsSalvation fittingTimeForLaw :: "'t \<Rightarrow> bool"
  assumes "needsSalvation first"
    "\<forall> t. needsSalvation t \<longrightarrow> fittingTimeForLaw t"
  shows "fittingTimeForLaw first"
  using assms by blast

lemma the_need_of_a_saving_remedy_after_the_first_sin_can_precede_the_conditions_that_make_written_instruction_fitting:
  fixes first :: "'t"
    and needsRemedy recognizesNeed obscured fittedForInstruction :: "'t \<Rightarrow> bool"
  assumes "needsRemedy first"
    "\<not> recognizesNeed first \<and> \<not> obscured first"
    "\<forall> t. fittedForInstruction t \<longrightarrow> recognizesNeed t \<or> obscured t"
  shows "(needsRemedy first \<and> \<not> fittedForInstruction first) \<and> \<not> (\<forall> t. needsRemedy t \<longrightarrow> fittedForInstruction t)"
  using assms by blast

lemma the_promise_to_abrahams_seed_requires_a_law_at_abrahams_call_only_if_promise_and_public_institution_must_coincide:
  fixes abraham :: "'t"
    and promise publicLaw :: "'t \<Rightarrow> bool"
  assumes "promise abraham"
    "\<forall> t. promise t \<longrightarrow> publicLaw t"
  shows "publicLaw abraham"
  using assms by blast

lemma a_household_can_receive_commands_before_its_descendants_have_become_a_people_ready_for_a_common_law:
  fixes abraham moses :: "'t"
    and domesticCommands assembled freePeople publicLegislationFits :: "'t \<Rightarrow> bool"
  assumes "domesticCommands abraham \<and> \<not> assembled abraham"
    "assembled moses \<and> freePeople moses"
    "\<forall> t. publicLegislationFits t \<longrightarrow> assembled t"
    "\<forall> t. assembled t \<longrightarrow> freePeople t \<longrightarrow> publicLegislationFits t"
  shows "(domesticCommands abraham \<and> \<not> publicLegislationFits abraham) \<and> publicLegislationFits moses \<and> abraham \<noteq> moses"
  using assms by metis

lemma a_law_for_only_the_immediate_line_of_christ_would_have_to_await_the_renewal_of_the_promise_to_david:
  fixes beforeDavid :: "'t"
    and davidicBranchNamed fittingForLaw :: "'t \<Rightarrow> bool"
  assumes "\<not> davidicBranchNamed beforeDavid"
    "\<forall> t. fittingForLaw t \<longrightarrow> davidicBranchNamed t"
  shows "\<not> fittingForLaw beforeDavid"
  using assms by blast

lemma the_seal_of_abrahams_prior_faith_marks_a_people_to_whom_law_can_be_given_before_davids_branch_is_identified:
  fixes earlier later beforeDavid :: "'t"
    and justByFaith circumcised sealed assembledUnderSign fitForLaw davidicBranchNamed :: "'t \<Rightarrow> bool"
  assumes "justByFaith earlier \<and> \<not> circumcised earlier"
    "circumcised later"
    "\<forall> s. circumcised s \<longrightarrow> justByFaith earlier \<longrightarrow> sealed s"
    "assembledUnderSign beforeDavid"
    "\<forall> t. sealed later \<longrightarrow> assembledUnderSign t \<longrightarrow> fitForLaw t"
    "\<not> davidicBranchNamed beforeDavid"
  shows "(justByFaith earlier \<and> \<not> circumcised earlier) \<and> (sealed later \<and> fitForLaw beforeDavid) \<and> \<not> (\<forall> t. fitForLaw t \<longrightarrow> davidicBranchNamed t)"
proof -
  note periods = abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had[where earlier=earlier and later=later and justByFaith=justByFaith and circumcised=circumcised and sealed=sealed, OF assms(1-3)]
  from periods assms(4-6) show ?thesis by blast
qed

lemma the_gloss_on_galatians_places_the_written_law_after_the_experience_of_natural_weakness_and_before_the_promised_seed:
  fixes experience law seed :: "'t"
    and precedes :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "precedes experience law"
    "precedes law seed"
    "\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z"
    "\<forall> x. \<not> precedes x x"
  shows "(precedes experience seed \<and> law \<noteq> seed) \<and> experience \<noteq> law"
  using assms by metis

end
