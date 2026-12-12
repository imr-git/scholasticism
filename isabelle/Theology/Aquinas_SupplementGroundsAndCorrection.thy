theory Aquinas_SupplementGroundsAndCorrection
  imports Aquinas_SupplementProfessionAndBond
begin

lemma a_general_prohibition_on_retaliation_reaches_separation_only_if_its_intention_really_is_retaliatory:
  fixes action :: "'e"
    and retaliation permissible :: "'e \<Rightarrow> bool"
  assumes "retaliation action"
      "(\<forall> x. retaliation x \<longrightarrow> \<not> permissible x)"
  shows "\<not> permissible action"
  using assms by blast

lemma a_greater_total_offense_implies_a_stronger_case_for_separation_only_if_the_standing_of_the_accuser_is_ignored:
  fixes both one :: "'e"
    and wrong :: "'e \<Rightarrow> nat"
    and mayProceed :: "'e \<Rightarrow> bool"
  assumes "wrong one < wrong both"
      "\<not> mayProceed both"
      "(\<forall> x y. wrong x < wrong y \<longrightarrow> mayProceed x \<longrightarrow> mayProceed y)"
  shows "\<not> mayProceed one"
  using assms by blast

lemma absolute_gravity_orders_faults_without_determining_which_directly_injure_a_particular_good_of_marriage:
  fixes first second :: "'e"
    and totalGravity :: "'e \<Rightarrow> nat"
    and grounds :: "'e \<Rightarrow> bool"
  assumes "totalGravity first < totalGravity second"
      "\<not> grounds second"
      "(\<forall> x y. totalGravity x < totalGravity y \<longrightarrow> grounds x \<longrightarrow> grounds y)"
  shows "\<not> grounds first"
  using assms by blast

lemma greater_remoteness_from_a_good_entails_greater_prominence_in_a_text_only_with_an_additional_selection_rule:
  fixes namedOffense otherOffense :: "'e"
    and degreeOfDeparture :: "'e \<Rightarrow> nat"
    and deservesMention :: "'e \<Rightarrow> bool"
  assumes "degreeOfDeparture namedOffense < degreeOfDeparture otherOffense"
      "deservesMention namedOffense"
      "(\<forall> x y. degreeOfDeparture x < degreeOfDeparture y \<longrightarrow> deservesMention x \<longrightarrow> deservesMention y)"
  shows "deservesMention otherOffense"
  using assms by blast

lemma the_exception_in_matthew_qualifies_the_prohibition_of_dismissal_without_stating_a_permission_to_remarry:
  fixes caseAtIssue :: "'e"
    and fallsUnderException maySeparate :: "'e \<Rightarrow> bool"
  assumes "fallsUnderException caseAtIssue"
      "(\<forall> x. fallsUnderException x \<longrightarrow> maySeparate x)"
  shows "maySeparate caseAtIssue"
  using assms by blast

lemma the_reciprocity_argument_uses_the_breach_of_fidelity_and_a_rule_relating_the_breach_to_the_other_spouses_owed_performance:
  fixes spouse other :: "'e"
    and breaksFaith owesPerformance :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "breaksFaith spouse other"
      "(\<forall> x y. breaksFaith x y \<longrightarrow> \<not> owesPerformance y x)"
  shows "\<not> owesPerformance other spouse"
  using assms by blast

datatype exception_to_separation = NoExceptionReported | BothSpousesAtFault | ClaimantResponsible |
 ReasonableBeliefOfDeath | MistakenIdentity | AssaultException | SubsequentReconciliation | PreviousRepudiation
fun separation_on_alleged_ground :: "bool \<Rightarrow> exception_to_separation \<Rightarrow> bool" where
 "separation_on_alleged_ground established NoExceptionReported = established" |
 "separation_on_alleged_ground established _ = False"
lemma the_seven_exceptions_preclude_dismissal_even_when_the_alleged_marital_ground_is_invoked:
 "separation_on_alleged_ground established circumstances \<longleftrightarrow> (established \<and> circumstances = NoExceptionReported)"
 by (cases circumstances) auto

lemma the_motive_of_vengeance_is_distinct_from_any_of_the_three_other_ends_the_reply_lists:
  fixes evadingComplicity correction certaintyOfDescent vengeance :: "'e"
    and approvedEnd :: "'e \<Rightarrow> bool"
  assumes "approvedEnd evadingComplicity \<and> approvedEnd correction \<and> approvedEnd certaintyOfDescent"
      "\<not> approvedEnd vengeance"
  shows "evadingComplicity \<noteq> vengeance \<and> correction \<noteq> vengeance \<and> certaintyOfDescent \<noteq> vengeance"
  using assms by auto

lemma when_both_possible_accusers_are_disqualified_there_exists_no_spouse_with_standing_to_proceed:
  fixes husband wife :: "'e"
    and eligible :: "'e \<Rightarrow> bool"
  assumes "\<not> eligible husband"
      "\<not> eligible wife"
  shows "\<not> ((\<exists> x. (x = husband \<or> x = wife) \<and> eligible x))"
  using assms by auto

lemma one_instance_satisfies_the_bodily_ground_while_the_spiritual_ground_requires_a_habit_evidencing_persistence:
  fixes bodily religious :: "'e"
    and singleAct persistentHabit eligibleGround :: "'e \<Rightarrow> bool"
  assumes "singleAct bodily"
      "\<not> persistentHabit religious"
      "singleAct bodily \<longrightarrow> eligibleGround bodily"
      "eligibleGround religious \<longrightarrow> persistentHabit religious"
  shows "eligibleGround bodily \<and> \<not> eligibleGround religious"
  using assms by blast

lemma admissibility_as_a_ground_can_survive_the_absence_of_explicit_mention:
  fixes otherGround :: "'e"
    and mentioned acceptedGround :: "'e \<Rightarrow> bool"
  assumes "acceptedGround otherGround"
      "\<not> mentioned otherGround"
  shows "\<not> ((\<forall> x. acceptedGround x \<longrightarrow> mentioned x))"
  using assms by blast

lemma an_obligatory_end_requires_a_particular_means_only_if_that_means_is_indispensable:
  fixes correction separation :: "'e"
    and obligatory :: "'e \<Rightarrow> bool"
    and requiredFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "obligatory correction"
      "requiredFor separation correction"
      "(\<forall> x y. obligatory y \<longrightarrow> requiredFor x y \<longrightarrow> obligatory x)"
  shows "obligatory separation"
  using assms by blast

lemma the_inference_from_retaining_a_spouse_to_consenting_to_the_offense_requires_that_the_spouse_remain_unamended:
  fixes spouse :: "'e"
    and retains consents sharesBlame :: "'e \<Rightarrow> bool"
  assumes "retains spouse"
      "(\<forall> x. retains x \<longrightarrow> consents x)"
      "(\<forall> x. consents x \<longrightarrow> sharesBlame x)"
  shows "sharesBlame spouse"
  using assms by blast

lemma the_pauline_inference_depends_on_classifying_the_present_union_under_the_description_used_in_first_corinthians:
  fixes union :: "'e"
    and joinedAsProstitute oneBodyThere memberOfChrist :: "'e \<Rightarrow> bool"
  assumes "joinedAsProstitute union"
      "(\<forall> x. joinedAsProstitute x \<longrightarrow> oneBodyThere x)"
      "(\<forall> x. oneBodyThere x \<longrightarrow> \<not> memberOfChrist x)"
  shows "\<not> memberOfChrist union"
  using assms by blast

lemma two_grounds_with_different_effects_on_the_marital_bond_do_not_support_an_automatic_transfer_of_all_consequences:
  fixes kinship adultery :: "'e"
    and invalidatesBond :: "'e \<Rightarrow> bool"
  assumes "invalidatesBond kinship"
      "\<not> invalidatesBond adultery"
  shows "kinship \<noteq> adultery"
  using assms by auto

lemma permission_excludes_a_binding_precept_only_if_the_word_permission_is_given_an_exclusive_sense:
  fixes act :: "'e"
    and permitted commanded :: "'e \<Rightarrow> bool"
  assumes "permitted act"
      "(\<forall> x. permitted x \<longrightarrow> \<not> commanded x)"
  shows "\<not> commanded act"
  using assms by blast

lemma the_power_to_remit_an_offense_against_oneself_reaches_total_remission_only_if_there_are_no_additional_interests:
  fixes spouse :: "'e"
    and exclusivelyPersonal remittable :: "'e \<Rightarrow> bool"
  assumes "exclusivelyPersonal spouse"
      "(\<forall> x. exclusivelyPersonal x \<longrightarrow> remittable x)"
  shows "remittable spouse"
  using assms by blast

lemma availability_of_another_sufficient_corrective_means_precludes_necessity_of_separation_as_the_only_means:
  fixes speech separation :: "'e"
    and canCorrect :: "'e \<Rightarrow> bool"
  assumes "canCorrect speech"
      "speech \<noteq> separation"
  shows "\<not> ((\<forall> x. canCorrect x \<longrightarrow> x = separation))"
  using assms by blast

lemma retaining_a_spouse_who_has_amended_is_a_counterexample_to_an_unconditional_presumption_of_complicity:
  fixes spouse :: "'e"
    and retains endorsesFault :: "'e \<Rightarrow> bool"
  assumes "retains spouse \<and> \<not> endorsesFault spouse"
  shows "\<not> ((\<forall> x. retains x \<longrightarrow> endorsesFault x))"
  using assms by blast

lemma either_amendment_or_the_marital_description_blocks_the_objections_application_of_pauls_term:
  fixes person union :: "'e"
    and appliesPastDescription joinedUnderThatDescription classifiedByFirstRoute classifiedBySecondRoute :: "'e \<Rightarrow> bool"
  assumes "\<not> appliesPastDescription person"
      "\<not> joinedUnderThatDescription union"
      "(\<forall> x. classifiedByFirstRoute x \<longrightarrow> appliesPastDescription person)"
      "(\<forall> x. classifiedBySecondRoute x \<longrightarrow> joinedUnderThatDescription x)"
  shows "\<not> classifiedByFirstRoute union \<and> \<not> classifiedBySecondRoute union"
  using assms by blast

lemma a_persisting_bond_leaves_the_ordinary_act_licit_in_itself_while_a_further_ground_may_affect_its_moral_status:
  fixes act :: "'e"
    and licitInItself blameByComplicity :: "'e \<Rightarrow> bool"
  assumes "licitInItself act"
      "blameByComplicity act"
  shows "\<not> ((\<forall> x. licitInItself x \<longrightarrow> \<not> blameByComplicity x))"
  using assms by blast

lemma permission_understood_as_absence_of_prohibition_is_consistent_with_command:
  fixes act :: "'e"
    and commanded forbidden :: "'e \<Rightarrow> bool"
  assumes "commanded act"
      "(\<forall> x. commanded x \<longrightarrow> \<not> forbidden x)"
  shows "commanded act \<and> \<not> forbidden act"
  using assms by blast

lemma remission_by_one_injured_party_does_not_exhaust_the_sources_additional_claims:
  fixes spouse other :: "'e"
    and forgives outstandingClaim :: "'e \<Rightarrow> bool"
  assumes "forgives spouse"
      "outstandingClaim other"
  shows "\<not> ((\<forall> x. forgives x \<longrightarrow> (\<forall> y. \<not> outstandingClaim y)))"
  using assms by blast

end
