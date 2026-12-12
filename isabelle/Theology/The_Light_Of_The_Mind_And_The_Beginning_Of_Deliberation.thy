theory The_Light_Of_The_Mind_And_The_Beginning_Of_Deliberation
  imports Lombard_Signs_And_Permission_Arguments Moral_Need_For_Grace Preparation_Of_The_Heart_And_The_Scope_Of_Evangelical_Counsel
begin

lemma the_gloss_on_naming_jesus_lord_implies_indwelling_grace_for_every_true_saying_only_if_every_operation_of_the_spirit_is_indwelling:
  fixes trueSaying fromSpirit indwelling :: "'u \<Rightarrow> bool"
  assumes "\<forall> u. trueSaying u \<longrightarrow> fromSpirit u"
    "\<forall> u. fromSpirit u \<longrightarrow> indwelling u"
  shows "\<forall> u. trueSaying u \<longrightarrow> indwelling u"
  using assms by blast

lemma the_true_confession_in_ambrosiaster_and_an_ordinary_truth_can_both_depend_on_the_spirit_without_the_same_predicate_of_special_illumination:
  fixes confession acclaim ordinary :: "'u"
    and assignsDivineTitle corresponds trueSaying fromSpirit addedHabit :: "'u \<Rightarrow> bool"
  assumes "assignsDivineTitle confession \<and> assignsDivineTitle acclaim"
    "corresponds confession \<and> \<not> corresponds acclaim"
    "\<forall> u. assignsDivineTitle u \<longrightarrow> (trueSaying u \<longleftrightarrow> corresponds u)"
    "\<forall> u. trueSaying u \<longrightarrow> fromSpirit u"
    "trueSaying ordinary \<and> \<not> addedHabit ordinary"
  shows "(fromSpirit confession \<and> \<not> trueSaying acclaim) \<and> (fromSpirit ordinary \<and> \<not> addedHabit ordinary) \<and> \<not> (\<forall> u. fromSpirit u \<longrightarrow> addedHabit u)"
proof -
  note reading = calling_christ_lord_and_giving_an_idol_a_divine_name_share_a_form_of_address_but_differ_in_truth[where confession=confession and acclaim=acclaim and assignsDivineTitle=assignsDivineTitle and corresponds=corresponds and trueSaying=trueSaying and fromSpirit=fromSpirit, OF assms(1-4)]
  from reading assms(4,5) show ?thesis by blast
qed

lemma the_solar_analogy_in_the_soliloquies_supports_a_need_for_illumination_while_an_added_light_requires_a_further_transfer:
  fixes reasoning :: "'a"
    and seesByMind illuminated added :: "'a \<Rightarrow> bool"
  assumes "seesByMind reasoning"
    "\<forall> a. seesByMind a \<longrightarrow> illuminated a"
    "\<forall> a. illuminated a \<longrightarrow> added a"
  shows "added reasoning"
  using assms by blast

lemma an_implanted_light_can_explain_an_ordinary_act_while_a_truth_beyond_its_reach_calls_for_a_strengthening:
  fixes ordinary mystery :: "'a"
    and byNaturalLight illuminated needsAdditional beyondReach :: "'a \<Rightarrow> bool"
  assumes "byNaturalLight ordinary \<and> \<not> needsAdditional ordinary"
    "\<forall> a. byNaturalLight a \<longrightarrow> illuminated a"
    "beyondReach mystery"
    "\<forall> a. beyondReach a \<longrightarrow> needsAdditional a"
  shows "(illuminated ordinary \<and> \<not> needsAdditional ordinary) \<and> needsAdditional mystery \<and> ordinary \<noteq> mystery"
  using assms by metis

lemma from_the_need_for_aid_in_thought_the_objector_derives_a_need_for_aid_in_every_actual_knowledge:
  fixes knowsInAct thinks fromSelfAlone :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. knowsInAct a \<longrightarrow> thinks a"
    "\<forall> a. thinks a \<longrightarrow> \<not> fromSelfAlone a"
  shows "\<forall> a. knowsInAct a \<longrightarrow> \<not> fromSelfAlone a"
  using assms by blast

lemma a_capacity_for_intellection_and_its_actual_exercise_must_be_distinguished_when_thinking_is_attributed_to_the_first_mover:
  fixes ordinary :: "'a"
    and actuallyUnderstands thinks moved newHabit :: "'a \<Rightarrow> bool"
  assumes "actuallyUnderstands ordinary"
    "\<forall> a. actuallyUnderstands a \<longrightarrow> thinks a"
    "\<forall> a. thinks a \<longrightarrow> moved a"
    "\<not> newHabit ordinary"
  shows "(thinks ordinary \<and> moved ordinary) \<and> \<not> (\<forall> a. moved a \<longrightarrow> newHabit a)"
  using assms by blast

lemma augustines_retraction_of_a_restriction_to_the_clean_provides_an_existential_counterexample_without_calling_every_kind_of_knowledge_impure:
  fixes knower :: "'p"
    and truth :: "'t"
    and knows :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and pure :: "'p \<Rightarrow> bool"
  assumes "knows knower truth \<and> \<not> pure knower"
  shows "(\<exists> p t. knows p t \<and> \<not> pure p) \<and> \<not> (\<forall> p t. knows p t \<longrightarrow> pure p)"
  using assms by blast

lemma needing_the_first_mover_for_both_ordinary_and_revealed_knowledge_does_not_make_an_added_light_necessary_for_both:
  fixes ordinary higher :: "'a"
    and understands moved added beyond :: "'a \<Rightarrow> bool"
  assumes "understands ordinary"
    "\<forall> a. understands a \<longrightarrow> moved a"
    "\<not> added ordinary"
    "understands higher \<and> beyond higher"
    "\<forall> a. understands a \<longrightarrow> beyond a \<longrightarrow> added a"
  shows "(moved ordinary \<and> \<not> added ordinary) \<and> (moved higher \<and> added higher) \<and> \<not> (\<forall> a. moved a \<longrightarrow> added a)"
proof -
  note ordinaryAct = divine_motion_and_further_illumination_have_different_scopes[where understands=understands and divineMotion=moved and addedLight=added and ordinary=ordinary, OF assms(1-3)]
  from ordinaryAct assms(2,4,5) show ?thesis by blast
qed

lemma dominion_over_the_choice_of_willing_would_establish_unaided_power_only_if_self_governance_excludes_every_higher_mover:
  fixes choice :: "'a"
    and governs willsGood independentOfAid :: "'a \<Rightarrow> bool"
  assumes "governs choice \<and> willsGood choice"
    "\<forall> a. governs a \<longrightarrow> independentOfAid a"
  shows "willsGood choice \<and> independentOfAid choice"
  using assms by blast

lemma if_every_deliberation_not_moved_from_above_depends_on_an_earlier_deliberation_in_the_chain_a_finite_descent_reaches_a_moved_act:
  fixes start :: "'d"
    and rank :: "'d \<Rightarrow> nat"
    and inChain movedFromAbove :: "'d \<Rightarrow> bool"
  assumes "inChain start"
    "\<forall> d. inChain d \<longrightarrow> \<not> movedFromAbove d \<longrightarrow> (\<exists> e. inChain e \<and> rank e < rank d)"
  shows "\<exists> d. inChain d \<and> movedFromAbove d"
proof -
  have descend: "\<forall> d. rank d = n \<longrightarrow> inChain d \<longrightarrow> (\<exists> e. inChain e \<and> movedFromAbove e)" for n
  proof (induction n rule: less_induct)
    case (less n)
    show ?case using less.IH assms(2) by metis
  qed
  from descend[of "rank start"] assms(1) show ?thesis by blast
qed

lemma the_ability_to_fail_in_a_contrary_act_supports_ability_to_do_the_good_only_under_a_comparison_of_active_powers:
  fixes good fault :: "'a"
    and contrary fitting canWithoutAid :: "'a \<Rightarrow> bool"
  assumes "contrary fault \<and> fitting good"
    "canWithoutAid fault"
    "\<forall> a b. contrary a \<longrightarrow> fitting b \<longrightarrow> canWithoutAid a \<longrightarrow> canWithoutAid b"
  shows "canWithoutAid good"
  using assms by blast

lemma a_possible_defection_from_good_does_not_itself_supply_the_positive_conservation_that_continuing_in_good_requires:
  fixes abandoned sustained :: "'s"
    and deficient preserved continuesInGood :: "'s \<Rightarrow> bool"
  assumes "deficient abandoned \<and> \<not> preserved abandoned"
    "preserved sustained"
    "\<forall> s. continuesInGood s \<longrightarrow> preserved s"
  shows "(deficient abandoned \<and> \<not> continuesInGood abandoned) \<and> preserved sustained \<and> \<not> (\<forall> s. deficient s \<longrightarrow> continuesInGood s)"
  using assms by blast

lemma from_the_intellects_natural_truth_the_objector_transfers_self_sufficiency_to_the_appetites_operation:
  fixes agent :: "'p"
    and knowsTruth willsGoodUnaided :: "'p \<Rightarrow> bool"
  assumes "knowsTruth agent"
    "\<forall> p. knowsTruth p \<longrightarrow> willsGoodUnaided p"
  shows "willsGoodUnaided agent"
  using assms by blast

lemma an_act_of_natural_knowing_already_dependent_on_motion_supplies_no_example_of_an_act_wholly_independent_of_divine_aid:
  fixes ordinary :: "'a"
    and understands moved added independent :: "'a \<Rightarrow> bool"
  assumes "understands ordinary"
    "\<forall> a. understands a \<longrightarrow> moved a"
    "\<not> added ordinary"
    "\<forall> a. independent a \<longrightarrow> \<not> moved a"
  shows "(moved ordinary \<and> \<not> added ordinary) \<and> \<not> independent ordinary"
proof -
  note ordinaryAct = divine_motion_and_further_illumination_have_different_scopes[where understands=understands and divineMotion=moved and addedLight=added and ordinary=ordinary, OF assms(1-3)]
  from ordinaryAct assms(4) show ?thesis by blast
qed

lemma pauls_willing_and_running_and_augustines_account_of_good_action_deny_their_independence_from_divine_mercy:
  fixes runner :: "'p"
    and runsGood needsMercy autonomous :: "'p \<Rightarrow> bool"
  assumes "runsGood runner"
    "\<forall> p. runsGood p \<longrightarrow> needsMercy p"
    "\<forall> p. autonomous p \<longrightarrow> \<not> needsMercy p"
  shows "(runsGood runner \<and> needsMercy runner) \<and> \<not> autonomous runner"
  using assms by blast

end
