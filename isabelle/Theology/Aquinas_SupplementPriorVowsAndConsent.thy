theory Aquinas_SupplementPriorVowsAndConsent
  imports Aquinas_SupplementRightsAfterContract
begin

lemma greater_dignity_of_the_recipient_defeats_the_other_bond_only_if_every_priority_tracks_that_dignity:
  fixes vow marriage :: "'e"
    and dignity :: "'e \<Rightarrow> nat"
    and prevailsAgainst :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "dignity marriage < dignity vow"
      "(\<forall> x y. dignity x < dignity y \<longrightarrow> prevailsAgainst y x)"
  shows "prevailsAgainst vow marriage"
  using assms by blast

lemma the_kinship_rule_sets_a_precedent_for_vows_only_if_invalidation_follows_the_authority_of_the_command:
  fixes kinship vow :: "'e"
    and atLeastAsAuthoritative :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and nullifies :: "'e \<Rightarrow> bool"
  assumes "nullifies kinship"
      "atLeastAsAuthoritative vow kinship"
      "(\<forall> x y. atLeastAsAuthoritative x y \<longrightarrow> nullifies y \<longrightarrow> nullifies x)"
  shows "nullifies vow"
  using assms by blast

lemma a_continuing_prohibition_of_every_marital_act_would_conflict_with_the_objections_condition_for_a_valid_marriage:
  fixes firstAct :: "'e"
    and subsequent :: "'e \<Rightarrow> bool"
    and wrongful :: "'e \<Rightarrow> bool"
    and validUnion :: "bool"
  assumes "wrongful firstAct"
      "(\<forall> x. subsequent x \<longrightarrow> wrongful x)"
      "validUnion \<longrightarrow> (\<exists> x. (x = firstAct \<or> subsequent x) \<and> \<not> wrongful x)"
  shows "\<not> validUnion"
  using assms by blast

lemma an_obligation_of_reciprocity_excludes_responding_only_if_requesting_and_responding_are_subject_to_the_same_rule:
  fixes requesting responding :: "'e"
    and forbidden :: "'e \<Rightarrow> bool"
  assumes "forbidden requesting"
      "forbidden requesting \<longleftrightarrow> forbidden responding"
  shows "forbidden responding"
  using assms by blast

lemma the_distinction_attributed_to_clement_qualifies_prospective_prohibition_by_recognizing_the_established_union:
  fixes simpleVow :: "'e"
    and forbidsContract invalidatesUnion :: "'e \<Rightarrow> bool"
  assumes "forbidsContract simpleVow \<and> \<not> invalidatesUnion simpleVow"
  shows "((\<exists> v. forbidsContract v \<and> \<not> invalidatesUnion v)) \<and> \<not> ((\<forall> v. forbidsContract v \<longrightarrow> invalidatesUnion v))"
  using assms by blast

lemma the_recipient_and_the_mode_of_obligation_can_reverse_the_priority_ranking:
  fixes vow marriage :: "'e"
    and dignityOfRecipient presentConveyance :: "'e \<Rightarrow> nat"
  assumes "dignityOfRecipient marriage < dignityOfRecipient vow"
      "presentConveyance vow < presentConveyance marriage"
  shows "\<not> ((\<forall> x y. dignityOfRecipient x < dignityOfRecipient y \<longrightarrow> presentConveyance x \<le> presentConveyance y))"
  using assms by fastforce

lemma the_vow_and_kinship_prohibitions_diverge_in_whether_the_parties_can_effect_a_transfer:
  fixes kinship simpleVow :: "'e"
    and forbidden canTransfer :: "'e \<Rightarrow> bool"
  assumes "forbidden kinship \<and> \<not> canTransfer kinship"
      "forbidden simpleVow \<and> canTransfer simpleVow"
  shows "((\<exists> x. forbidden x \<and> \<not> canTransfer x)) \<and> \<not> ((\<forall> x. forbidden x \<longrightarrow> \<not> canTransfer x))"
  using assms by blast

lemma the_vow_can_still_be_fulfilled_before_consummation_while_a_later_request_calls_for_performance_of_an_existing_duty:
  fixes first laterResponse :: "'e"
    and canStillFulfilVow owesResponse wrongful :: "'e \<Rightarrow> bool"
  assumes "canStillFulfilVow first"
      "(\<forall> x. canStillFulfilVow x \<longrightarrow> wrongful x)"
      "owesResponse laterResponse"
      "(\<forall> x. owesResponse x \<longrightarrow> \<not> wrongful x)"
  shows "wrongful first \<and> \<not> wrongful laterResponse"
  using assms by blast

lemma an_outstanding_vow_can_restrict_an_unrequired_request_while_permitting_a_response_to_the_spouses_expressed_or_inferred_request:
  fixes initiative explicitRequest inferredRequest :: "'e"
    and responding required allowed :: "'e \<Rightarrow> bool"
  assumes "\<not> responding initiative \<and> \<not> allowed initiative"
      "required explicitRequest \<and> required inferredRequest"
      "(\<forall> x. required x \<longrightarrow> responding x \<and> allowed x)"
  shows "\<not> allowed initiative \<and> (responding explicitRequest \<and> allowed explicitRequest) \<and> (responding inferredRequest \<and> allowed inferredRequest)"
  using assms by blast

lemma equal_obligation_before_god_implies_equal_marital_effect_only_if_obligation_and_civil_capacity_are_measured_in_the_same_respect:
  fixes simple solemn :: "'e"
    and forfeitsCommunion nullifiesMarriage :: "'e \<Rightarrow> bool"
  assumes "forfeitsCommunion simple \<and> forfeitsCommunion solemn"
      "\<not> nullifiesMarriage simple"
      "(\<forall> x y. forfeitsCommunion x \<longrightarrow> forfeitsCommunion y \<longrightarrow> \<not> nullifiesMarriage x \<longrightarrow> \<not> nullifiesMarriage y)"
  shows "\<not> nullifiesMarriage solemn"
  using assms by blast

lemma adding_solemnity_is_no_weaker_than_an_oath_only_under_a_single_ordering_of_obligatory_force:
  fixes swornSimple solemn :: "'e"
    and strength :: "'e \<Rightarrow> nat"
    and nullifiesMarriage :: "'e \<Rightarrow> bool"
  assumes "strength solemn \<le> strength swornSimple"
      "\<not> nullifiesMarriage swornSimple"
      "(\<forall> x y. strength x \<le> strength y \<longrightarrow> nullifiesMarriage x \<longrightarrow> nullifiesMarriage y)"
  shows "\<not> nullifiesMarriage solemn"
  using assms by blast

lemma shared_publicity_and_possible_legislation_explain_equal_effects_only_if_they_exhaust_the_relevant_differences:
  fixes publicSimple solemn :: "'e"
    and public possibleStatute nullifies :: "'e \<Rightarrow> bool"
  assumes "public publicSimple \<and> public solemn"
      "possibleStatute publicSimple \<and> possibleStatute solemn"
      "\<not> nullifies publicSimple"
      "(\<forall> x y. public x \<longrightarrow> public y \<longrightarrow> possibleStatute x \<longrightarrow> possibleStatute y \<longrightarrow> \<not> nullifies x \<longrightarrow> \<not> nullifies y)"
  shows "\<not> nullifies solemn"
  using assms by blast

lemma the_prior_spiritual_marriage_supports_an_analogy_to_a_prior_exclusive_claim:
  fixes ordinary solemn :: "'e"
    and priorExclusive excludesAnother :: "'e \<Rightarrow> bool"
  assumes "priorExclusive ordinary \<and> excludesAnother ordinary"
      "priorExclusive solemn"
      "(\<forall> x y. priorExclusive x \<longrightarrow> excludesAnother x \<longrightarrow> priorExclusive y \<longrightarrow> excludesAnother y)"
  shows "excludesAnother solemn"
  using assms by blast

lemma the_authorities_collected_by_lombard_distinguish_an_earlier_dedication_from_a_later_attempt_to_marry:
  fixes profession attemptedUnion :: "'e"
    and alreadyDedicated incompatible :: "'e \<Rightarrow> bool"
    and earlierThan :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "alreadyDedicated profession"
      "earlierThan profession attemptedUnion"
      "(\<forall> x y. alreadyDedicated x \<longrightarrow> earlierThan x y \<longrightarrow> incompatible y)"
  shows "incompatible attemptedUnion"
  using assms by blast

lemma two_violations_can_belong_to_the_same_kind_of_grave_sin_while_differing_in_degree_and_in_rights_conveyed:
  fixes simple solemn :: "'e"
    and grave actualConveyance :: "'e \<Rightarrow> bool"
    and gravity :: "'e \<Rightarrow> nat"
  assumes "grave simple \<and> grave solemn"
      "gravity simple < gravity solemn"
      "\<not> actualConveyance simple \<and> actualConveyance solemn"
  shows "((\<exists> x y. grave x \<and> grave y \<and> gravity x < gravity y)) \<and> \<not> ((\<forall> x. grave x \<longrightarrow> actualConveyance x))"
  using assms by blast

lemma the_confirmation_supplied_by_an_oath_leaves_open_the_distinct_question_of_actual_delivery:
  fixes swornPromise solemnVow :: "'e"
    and invokesWitness deliversObject :: "'e \<Rightarrow> bool"
  assumes "invokesWitness swornPromise \<and> \<not> deliversObject swornPromise"
      "deliversObject solemnVow"
  shows "((\<exists> x. invokesWitness x \<and> \<not> deliversObject x)) \<and> ((\<exists> x. deliversObject x))"
  using assms by blast

lemma publicity_can_be_common_to_two_vows_whose_act_of_conveyance_differs:
  fixes publicSimple solemn :: "'e"
    and observed actualExhibition :: "'e \<Rightarrow> bool"
  assumes "observed publicSimple \<and> observed solemn"
      "\<not> actualExhibition publicSimple \<and> actualExhibition solemn"
  shows "((\<exists> x. observed x \<and> actualExhibition x)) \<and> ((\<exists> x. observed x \<and> \<not> actualExhibition x))"
  using assms by blast

end
