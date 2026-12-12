theory Jurisdiction_And_Care_Disputed
  imports Kinds_And_Disputation_Disputed
begin

lemma pauls_permission_to_accept_an_invitation_supplies_a_counterexample_to_a_universal_ban_on_contact:
  fixes association permissible :: "'a \<Rightarrow> bool"
    and sharedMeal :: "'a"
  assumes "association sharedMeal"
    "permissible sharedMeal"
  shows "\<not> (\<forall> a. association a \<longrightarrow> \<not> permissible a)"
  using assms by blast

lemma a_penalty_requiring_jurisdiction_cannot_be_applied_to_an_outsider_on_the_same_membership_ground:
  fixes outsider withinJurisdiction subjectToMembershipPenalty :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "outsider person"
    "\<forall> p. outsider p \<longrightarrow> \<not> withinJurisdiction p"
    "\<forall> p. subjectToMembershipPenalty p \<longrightarrow> withinJurisdiction p"
  shows "\<not> subjectToMembershipPenalty person"
  using assms by blast

lemma a_relation_requiring_spoken_instruction_presupposes_some_communication:
  fixes givesInstructions involvesCommunication :: "'r \<Rightarrow> bool"
    and task :: "'r"
  assumes "givesInstructions task"
    "\<forall> r. givesInstructions r \<longrightarrow> involvesCommunication r"
  shows "\<exists> r. givesInstructions r \<and> involvesCommunication r"
  using assms by blast

lemma the_scope_of_the_cited_prohibition_in_deuteronomy_includes_a_named_covenant:
  fixes amongCovenantsNamed prohibitedInText :: "'a \<Rightarrow> bool"
    and pact :: "'a"
  assumes "amongCovenantsNamed pact"
    "\<forall> a. amongCovenantsNamed a \<longrightarrow> prohibitedInText a"
  shows "\<exists> a. amongCovenantsNamed a \<and> prohibitedInText a"
  using assms by blast

lemma the_reason_given_for_the_deuteronomic_command_is_indexed_to_its_original_audience:
  fixes addressedCommunity facesNamedRisk reasonApplies :: "'c \<Rightarrow> bool"
    and ancientIsrael :: "'c"
  assumes "addressedCommunity ancientIsrael"
    "facesNamedRisk ancientIsrael"
    "\<forall> c. addressedCommunity c \<longrightarrow> facesNamedRisk c \<longrightarrow> reasonApplies c"
  shows "reasonApplies ancientIsrael"
  using assms by blast

lemma the_limit_on_spiritual_jurisdiction_survives_the_distinction_between_temporal_and_spiritual_matters:
  fixes member underSpiritualJudgment subjectToSpiritualExclusion :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> member person"
    "\<forall> p. underSpiritualJudgment p \<longrightarrow> member p"
    "\<forall> p. subjectToSpiritualExclusion p \<longrightarrow> underSpiritualJudgment p"
  shows "\<not> subjectToSpiritualExclusion person"
  using assms by (rule prior_membership_limits_the_penal_argument)

lemma a_comparative_expectation_does_not_exclude_a_particular_countervailing_case:
  fixes usualExpectation exceptionalRisk :: "'c \<Rightarrow> bool"
    and first second :: "'c"
  assumes "usualExpectation first"
    "exceptionalRisk second"
    "\<forall> c. exceptionalRisk c \<longrightarrow> \<not> usualExpectation c"
  shows "(\<exists> c. usualExpectation c) \<and> \<not> (\<forall> c. usualExpectation c)"
  using assms by blast

lemma the_apostolic_addresses_to_household_members_presuppose_the_relation_described:
  fixes believer sharesFaith :: "'p \<Rightarrow> bool"
    and underCivilAuthority :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person superior :: "'p"
  assumes "believer person"
    "underCivilAuthority person superior"
    "\<not> sharesFaith superior"
  shows "\<exists> p q. believer p \<and> underCivilAuthority p q \<and> \<not> sharesFaith q"
  using assms by blast

lemma the_greeting_from_caesars_household_supplies_a_case_of_an_existing_civil_relation:
  fixes believer inImperialHousehold underEmperor :: "'p \<Rightarrow> bool"
    and namedBeliever :: "'p"
  assumes "believer namedBeliever \<and> inImperialHousehold namedBeliever"
    "\<forall> p. inImperialHousehold p \<longrightarrow> underEmperor p"
  shows "\<exists> p. believer p \<and> underEmperor p"
  using assms by blast

lemma the_analogy_from_a_crafts_assistant_to_a_general_superior_depends_on_an_extension_of_scope:
  fixes particularService comprehensiveAuthority permissible :: "'r \<Rightarrow> bool"
    and craft broader :: "'r"
  assumes "particularService craft \<and> permissible craft"
    "comprehensiveAuthority broader"
    "\<forall> x y. particularService x \<longrightarrow> permissible x \<longrightarrow> comprehensiveAuthority y \<longrightarrow> permissible y"
  shows "permissible broader"
  using assms by blast

lemma a_judicial_requirement_excludes_an_office_only_where_the_relevant_judgment_is_excluded:
  fixes holdsRelevantOffice competentToJudge :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "\<forall> p. holdsRelevantOffice p \<longrightarrow> competentToJudge p"
    "\<not> competentToJudge candidate"
  shows "\<not> holdsRelevantOffice candidate"
  using assms by blast

lemma a_prior_civil_title_can_continue_under_the_human_ground_that_supports_it:
  fixes groundAfter validAfter :: "'t \<Rightarrow> bool"
    and title :: "'t"
  assumes "groundAfter title"
    "\<forall> t. groundAfter t \<longrightarrow> validAfter t"
  shows "\<exists> t. validAfter t \<and> groundAfter t"
  using assms by (rule an_existing_title_can_survive_a_change_of_confession)

lemma a_change_in_the_religion_of_one_household_member_does_not_itself_change_a_preexisting_office:
  fixes titlePersists :: "'t \<Rightarrow> bool"
    and converted memberCanAidOthers :: "'p \<Rightarrow> bool"
    and post :: "'t"
    and person :: "'p"
  assumes "titlePersists post"
    "converted person"
    "memberCanAidOthers person"
  shows "titlePersists post \<and> (\<exists> p. converted p \<and> memberCanAidOthers p)"
  using assms by blast

lemma delegation_for_a_particular_task_does_not_amount_to_control_over_a_whole_life:
  fixes underParticularTask underGeneralRule :: "'t \<Rightarrow> bool"
    and craftWork anotherMatter :: "'t"
  assumes "underParticularTask craftWork"
    "\<not> underParticularTask anotherMatter"
    "underGeneralRule anotherMatter"
  shows "underParticularTask craftWork \<and> \<not> (\<forall> t. underGeneralRule t \<longleftrightarrow> underParticularTask t)"
  using assms by blast

lemma equating_deliberate_nonintervention_with_consent_creates_the_first_objection_to_toleration:
  fixes canPrevent allows endorses :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "canPrevent practice"
    "allows practice"
    "\<forall> a. canPrevent a \<longrightarrow> allows a \<longrightarrow> endorses a"
  shows "endorses practice"
  using assms by blast

lemma the_proposed_analogy_between_two_rites_requires_a_separate_rule_transferring_a_legal_response:
  fixes comparedInGloss :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and historicallyProhibited :: "'r \<Rightarrow> bool"
    and first second :: "'r"
  assumes "comparedInGloss first second"
    "historicallyProhibited first"
    "\<forall> r s. comparedInGloss r s \<longrightarrow> historicallyProhibited r \<longrightarrow> historicallyProhibited s"
  shows "historicallyProhibited second"
  using assms by blast

lemma moving_from_a_rank_of_faults_to_a_uniform_civil_response_requires_an_enforcement_premise:
  fixes graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and legallyRestricted :: "'f \<Rightarrow> bool"
    and earlier disputed :: "'f"
  assumes "graver disputed earlier"
    "legallyRestricted earlier"
    "\<forall> f g. graver f g \<longrightarrow> legallyRestricted g \<longrightarrow> legallyRestricted f"
  shows "legallyRestricted disputed"
  using assms by blast

lemma gregorys_protection_of_jewish_festivals_supplies_a_counterexample_to_a_general_ban:
  fixes jewishFestival permittedUnderInstruction :: "'r \<Rightarrow> bool"
    and observance :: "'r"
  assumes "jewishFestival observance"
    "\<forall> r. jewishFestival r \<longrightarrow> permittedUnderInstruction r"
  shows "\<not> (\<forall> r. jewishFestival r \<longrightarrow> \<not> permittedUnderInstruction r)"
  using assms by blast

lemma toleration_can_preserve_a_good_borne_by_a_practice_under_the_historical_testimony_premise:
  fixes observance historicalWitness :: "'w \<Rightarrow> bool"
    and condition :: "'w"
  assumes "\<forall> w. historicalWitness w \<longrightarrow> observance w"
    "\<not> observance condition"
  shows "\<not> historicalWitness condition"
  using assms by (rule preventing_a_practice_can_remove_a_good_dependent_on_it)

lemma transfer_from_the_consent_of_adult_spouses_to_children_requires_an_analogy_about_agency:
  fixes canChangeOnOwnAssent :: "'r \<Rightarrow> bool"
    and marriedAdult youngChild :: "'r"
  assumes "canChangeOnOwnAssent marriedAdult"
    "canChangeOnOwnAssent marriedAdult \<longrightarrow> canChangeOnOwnAssent youngChild"
  shows "canChangeOnOwnAssent youngChild"
  using assms by blast

lemma ranking_two_dangers_does_not_itself_establish_an_outsiders_right_to_intervene:
  fixes moreSerious :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and outsiderAuthorized :: "'d \<Rightarrow> bool"
    and spiritual temporal :: "'d"
  assumes "moreSerious spiritual temporal"
    "outsiderAuthorized temporal"
    "\<forall> d e. moreSerious d e \<longrightarrow> outsiderAuthorized e \<longrightarrow> outsiderAuthorized d"
  shows "outsiderAuthorized spiritual"
  using assms by blast

lemma a_claim_to_civil_rule_would_imply_unlimited_familial_authority_only_if_distinct_domains_were_collapsed:
  fixes civilClaim unlimitedParentalPower :: "'r \<Rightarrow> bool"
    and ruler :: "'r"
  assumes "civilClaim ruler"
    "\<forall> r. civilClaim r \<longrightarrow> unlimitedParentalPower r"
  shows "unlimitedParentalPower ruler"
  using assms by blast

lemma a_childs_dependence_on_god_does_not_by_itself_identify_the_person_authorized_to_act:
  fixes dependsOnGod outsiderAuthorized :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "dependsOnGod child"
    "\<forall> p. dependsOnGod p \<longrightarrow> outsiderAuthorized p"
  shows "outsiderAuthorized child"
  using assms by blast

lemma the_watchmans_omission_argument_requires_that_the_duty_is_entrusted_to_the_person_in_question:
  fixes entrusted omitted liableForOmission :: "'p \<Rightarrow> bool"
    and watchman :: "'p"
  assumes "entrusted watchman"
    "omitted watchman"
    "\<forall> p. entrusted p \<longrightarrow> omitted p \<longrightarrow> liableForOmission p"
  shows "liableForOmission watchman"
  using assms by blast

lemma a_general_prohibition_of_injury_rules_out_violating_the_parental_claim_assumed_in_the_argument:
  fixes injuresCareRight permissible :: "'a \<Rightarrow> bool"
    and unauthorizedAct :: "'a"
  assumes "injuresCareRight unauthorizedAct"
    "\<forall> a. permissible a \<longrightarrow> \<not> injuresCareRight a"
  shows "\<not> permissible unauthorizedAct"
  using assms by blast

lemma the_capacity_for_ones_own_assent_distinguishes_the_case_of_the_spouse_from_the_young_child:
  fixes canAssentIndependently :: "'p \<Rightarrow> bool"
    and spouse youngChild :: "'p"
  assumes "canAssentIndependently spouse"
    "\<not> canAssentIndependently youngChild"
  shows "spouse \<noteq> youngChild"
  using assms by auto

lemma the_desire_to_protect_a_child_does_not_remove_the_condition_of_rightful_care:
  fixes seeksBenefit respectsCareRight permissible :: "'a \<Rightarrow> bool"
    and unauthorizedAct :: "'a"
  assumes "seeksBenefit unauthorizedAct"
    "\<not> respectsCareRight unauthorizedAct"
    "\<forall> a. permissible a \<longrightarrow> respectsCareRight a"
  shows "\<exists> a. seeksBenefit a \<and> \<not> permissible a"
  using assms by blast

lemma civil_authority_does_not_supersede_the_natural_order_of_parental_care:
  fixes civilAuthority mayOverrideNaturalCare subjectToNaturalRight :: "'r \<Rightarrow> bool"
    and ruler :: "'r"
  assumes "civilAuthority ruler"
    "subjectToNaturalRight ruler"
    "\<forall> r. subjectToNaturalRight r \<longrightarrow> \<not> mayOverrideNaturalCare r"
  shows "\<not> (\<forall> r. civilAuthority r \<longrightarrow> mayOverrideNaturalCare r)"
  using assms by blast

lemma before_independent_reason_a_childs_religious_care_is_mediated_by_the_parents:
  fixes beforeReason entrustedToParents requiresParentalDirection :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "beforeReason child"
    "\<forall> p. beforeReason p \<longrightarrow> entrustedToParents p"
    "\<forall> p. entrustedToParents p \<longrightarrow> requiresParentalDirection p"
  shows "requiresParentalDirection child"
  using assms by blast

lemma accountability_for_the_watchmans_omission_cannot_be_transferred_without_the_responsible_office:
  fixes entrustedToWatch culpableForWatchmansOmission :: "'p \<Rightarrow> bool"
    and outsider :: "'p"
  assumes "\<not> entrustedToWatch outsider"
    "\<forall> p. culpableForWatchmansOmission p \<longrightarrow> entrustedToWatch p"
  shows "\<not> culpableForWatchmansOmission outsider"
  using assms by blast

end
