theory A_Standard_In_Reason_And_The_Common_End_Of_Action
  imports Moral_Law
begin

lemma the_law_in_the_members_refutes_an_unqualified_rational_location_only_if_the_principle_and_its_presence_in_the_regulated_are_counted_alike:
  fixes inclination :: "'x"
    and namedLaw inMembers rationalPrinciple :: "'x \<Rightarrow> bool"
  assumes "namedLaw inclination \<and> inMembers inclination"
    "\<forall> x. inMembers x \<longrightarrow> \<not> rationalPrinciple x"
  shows "\<exists> x. namedLaw x \<and> \<not> rationalPrinciple x"
  using assms by blast

lemma the_measure_in_reason_and_the_inclination_in_the_measured_subject_give_two_senses_of_the_name_law:
  fixes rule inclination :: "'x"
    and measures :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and isRationalStandard sharesName :: "'x \<Rightarrow> bool"
  assumes "measures rule inclination"
    "isRationalStandard rule"
    "\<forall> r x. isRationalStandard r \<longrightarrow> measures r x \<longrightarrow> sharesName x"
    "\<not> isRationalStandard inclination"
  shows "(isRationalStandard rule \<and> sharesName inclination) \<and> rule \<noteq> inclination \<and> \<not> (\<forall> x. sharesName x \<longrightarrow> isRationalStandard x)"
  using assms by blast

lemma the_exhaustion_of_reason_by_power_habit_and_current_act_would_exclude_a_law_that_persists_through_sleep:
  fixes norm :: "'p"
    and inReason powerOfReason virtue occurrent persistsAsleep :: "'p \<Rightarrow> bool"
  assumes "\<not> powerOfReason norm"
    "\<not> virtue norm"
    "persistsAsleep norm"
    "\<forall> x. occurrent x \<longrightarrow> \<not> persistsAsleep x"
    "\<forall> x. inReason x \<longrightarrow> powerOfReason x \<or> virtue x \<or> occurrent x"
  shows "\<not> inReason norm"
  using assms by blast

lemma a_universal_practical_proposition_can_be_held_while_its_current_consideration_ceases:
  fixes norm :: "'q"
    and waking sleep :: "'t"
    and practical universal :: "'q \<Rightarrow> bool"
    and considers retains :: "'t \<Rightarrow> 'q \<Rightarrow> bool"
    and availableRule :: "'t \<Rightarrow> 'q \<Rightarrow> bool"
  assumes "practical norm \<and> universal norm"
    "considers waking norm"
    "retains sleep norm \<and> \<not> considers sleep norm"
    "\<forall> t q. practical q \<longrightarrow> universal q \<longrightarrow> retains t q \<longrightarrow> availableRule t q"
  shows "(considers waking norm \<and> availableRule sleep norm \<and> \<not> considers sleep norm) \<and> \<not> (\<forall> t q. availableRule t q \<longrightarrow> considers t q)"
  using assms by blast

lemma the_inference_from_moving_subjects_to_will_alone_requires_the_exclusion_of_any_rational_moving_principle:
  fixes directive :: "'a"
    and law moves belongsToWill rational :: "'a \<Rightarrow> bool"
  assumes "law directive"
    "\<forall> a. law a \<longrightarrow> moves a"
    "\<forall> a. moves a \<longrightarrow> belongsToWill a"
    "\<forall> a. belongsToWill a \<longrightarrow> \<not> rational a"
  shows "belongsToWill directive \<and> \<not> rational directive"
  using assms by blast

lemma the_motive_force_of_the_princes_will_cannot_supply_the_rational_direction_missing_from_an_arbitrary_decree:
  fixes directive caprice :: "'a"
    and command orders moves rational presupposesWill princelyWilling legal :: "'a \<Rightarrow> bool"
  assumes "\<forall> x. command x \<longrightarrow> orders x \<and> moves x"
    "\<forall> x. orders x \<longrightarrow> rational x"
    "\<forall> x. moves x \<longrightarrow> presupposesWill x"
    "command directive"
    "princelyWilling caprice \<and> \<not> rational caprice"
    "\<forall> x. legal x \<longrightarrow> rational x"
  shows "(rational directive \<and> presupposesWill directive) \<and> (princelyWilling caprice \<and> \<not> legal caprice) \<and> \<not> (\<forall> x. princelyWilling x \<longrightarrow> legal x)"
proof -
  note source = command_as_rational_motion[where a=directive and command=command and orders=orders and moves=moves and rational=rational and presupposesWill=presupposesWill, OF assms(1,2,3,4)]
  from source assms(5,6) show ?thesis by blast
qed

lemma the_power_to_prescribe_or_prohibit_as_an_exercise_of_command_grounds_the_attribution_of_law_to_reason:
  fixes norm :: "'a"
    and prescribes prohibits command rational :: "'a \<Rightarrow> bool"
  assumes "prescribes norm \<or> prohibits norm"
    "\<forall> a. prescribes a \<longrightarrow> command a"
    "\<forall> a. prohibits a \<longrightarrow> command a"
    "\<forall> a. command a \<longrightarrow> rational a"
  shows "command norm \<and> rational norm"
  using assms by blast

lemma a_command_about_a_particular_good_excludes_a_common_end_only_if_nearer_and_further_ends_are_mutually_exclusive:
  fixes precept :: "'n"
    and directsParticular directsCommon :: "'n \<Rightarrow> bool"
  assumes "directsParticular precept"
    "\<forall> n. directsParticular n \<longrightarrow> \<not> directsCommon n"
  shows "\<exists> n. directsParticular n \<and> \<not> directsCommon n"
  using assms by blast

lemma applying_a_law_to_a_singular_end_can_order_that_end_to_the_common_good:
  fixes law precept :: "'n"
    and nearer common :: "'e"
    and governs aimsAt :: "'n \<Rightarrow> 'e \<Rightarrow> bool"
    and applies :: "'n \<Rightarrow> 'n \<Rightarrow> bool"
    and orderedTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "aimsAt precept nearer"
    "applies precept law"
    "governs law common"
    "\<forall> n r x y. applies n r \<longrightarrow> aimsAt n x \<longrightarrow> governs r y \<longrightarrow> orderedTo x y"
  shows "aimsAt precept nearer \<and> orderedTo nearer common"
  using assms by blast

lemma direction_to_a_particular_deed_yields_a_particular_end_under_the_identification_of_acts_with_their_ends:
  fixes ordinance :: "'n"
    and deed :: "'a"
    and directs :: "'n \<Rightarrow> 'a \<Rightarrow> bool"
    and particular :: "'a \<Rightarrow> bool"
    and onlyPrivateEnd :: "'n \<Rightarrow> bool"
  assumes "directs ordinance deed"
    "particular deed"
    "\<forall> n a. directs n a \<longrightarrow> particular a \<longrightarrow> onlyPrivateEnd n"
  shows "onlyPrivateEnd ordinance"
  using assms by blast

lemma two_actions_of_different_kinds_can_share_one_end_without_sharing_a_species:
  fixes one other :: "'a"
    and civic :: "'e"
    and species :: "'a \<Rightarrow> 'k"
    and endOf :: "'a \<Rightarrow> 'e"
  assumes "species one \<noteq> species other"
    "endOf one = civic \<and> endOf other = civic"
  shows "(endOf one = endOf other \<and> species one \<noteq> species other) \<and> \<not> (\<forall> a b. endOf a = endOf b \<longrightarrow> species a = species b)"
  using assms by metis

lemma the_isidorian_maxim_produces_a_private_law_if_any_rationally_defensible_private_act_fulfils_its_antecedent:
  fixes privateRule :: "'n"
    and reasonable legal privateOnly :: "'n \<Rightarrow> bool"
  assumes "reasonable privateRule \<and> privateOnly privateRule"
    "\<forall> n. reasonable n \<longrightarrow> legal n"
  shows "\<exists> n. legal n \<and> privateOnly n"
  using assms by blast

lemma the_resolution_of_a_practical_standard_to_its_first_end_explains_which_sense_of_reason_can_confer_legal_character:
  fixes directive :: "'d"
    and endOf :: "'d \<Rightarrow> 'e"
    and common :: "'e"
    and firmlyGrounded :: "'d \<Rightarrow> bool"
    and leadsTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and hasLegalCharacter :: "'d \<Rightarrow> bool"
  assumes "firmlyGrounded directive"
    "\<forall> d. firmlyGrounded d \<longrightarrow> leadsTo (endOf d) common"
    "\<forall> d. firmlyGrounded d \<longrightarrow> leadsTo (endOf d) common \<longrightarrow> hasLegalCharacter d"
  shows "leadsTo (endOf directive) common \<and> hasLegalCharacter directive"
  using assms by blast

lemma isidores_condition_of_common_civic_utility_excludes_a_rule_framed_solely_for_private_advantage:
  fixes measure :: "'n"
    and properLaw publicUtility privateOnly :: "'n \<Rightarrow> bool"
  assumes "\<forall> n. properLaw n \<longrightarrow> publicUtility n"
    "\<forall> n. privateOnly n \<longrightarrow> \<not> publicUtility n"
    "privateOnly measure"
  shows "\<not> properLaw measure"
  using assms by blast

end
