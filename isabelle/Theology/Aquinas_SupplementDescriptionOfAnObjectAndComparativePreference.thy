theory Aquinas_SupplementDescriptionOfAnObjectAndComparativePreference
  imports Aquinas_SupplementObjectsReasonsAndRegret
begin

lemma the_natural_good_of_existence_excludes_a_contrary_preference_only_under_a_single_unqualified_order:
  fixes existence absence :: "nat"
    and preference :: "nat \<Rightarrow> nat"
  assumes "absence < existence"
    "\<forall> x y. x < y \<longrightarrow> preference x < preference y"
  shows "preference absence < preference existence"
  using assms by auto

lemma a_preference_requires_an_eligible_object_under_some_description:
  fixes asSuchEligible asSuchPreferred :: "bool"
  assumes "\<not> asSuchEligible"
    "asSuchPreferred \<longrightarrow> asSuchEligible"
  shows "\<not> asSuchPreferred"
  using assms by auto

lemma an_ordering_by_total_privation_of_being_yields_an_avoidance_ranking_under_that_criterion:
  fixes partialLoss total :: "nat"
    and avoided :: "nat \<Rightarrow> nat"
  assumes "partialLoss < total"
    "\<forall> x y. x < y \<longrightarrow> avoided x < avoided y"
  shows "avoided partialLoss < avoided total"
  using assms by auto

lemma a_desire_that_the_apocalyptic_text_describes_as_unfulfilled_is_distinct_from_actual_attainment:
  fixes person :: "'person"
    and desires attains :: "'person \<Rightarrow> bool"
  assumes "desires person \<and> \<not> attains person"
  shows "\<not> (\<forall> p. desires p \<longrightarrow> attains p)"
  using assms by auto

lemma the_argument_from_sirach_to_the_final_state_requires_a_monotonicity_assumption_about_a_reported_preference:
  fixes first last :: "nat"
    and reported :: "nat \<Rightarrow> bool"
  assumes "first \<le> last"
    "reported first"
    "\<forall> x y. x \<le> y \<longrightarrow> reported x \<longrightarrow> reported y"
  shows "reported last"
  using assms by auto

lemma pure_privation_and_the_cessation_of_a_specific_condition_give_two_different_descriptions_to_deliberation:
  fixes bare cessation :: "'kind"
    and appearsGood preferred :: "'kind \<Rightarrow> bool"
  assumes "\<not> appearsGood bare \<and> appearsGood cessation"
    "preferred cessation"
    "\<forall> k. preferred k \<longrightarrow> appearsGood k"
  shows "bare \<noteq> cessation \<and> \<not> preferred bare \<and> preferred cessation"
  using assms by auto

lemma a_general_natural_appetite_does_not_prescribe_every_deliberative_comparison_made_under_further_descriptions:
  fixes naturalAppetite modifiedState preferredAsEnd :: "bool"
  assumes "naturalAppetite"
    "modifiedState \<and> \<not> preferredAsEnd"
  shows "naturalAppetite \<and> \<not> (modifiedState \<longrightarrow> preferredAsEnd)"
  using assms by auto

lemma rejecting_privation_as_an_end_does_not_remove_the_reported_conditional_description:
  fixes person :: "'person"
    and prefersEndOfMisery prefersPrivation asMeans :: "'person \<Rightarrow> bool"
  assumes "prefersEndOfMisery person"
    "\<forall> p. prefersEndOfMisery p \<longrightarrow> asMeans p"
    "\<not> prefersPrivation person"
  shows "asMeans person \<and> \<not> prefersPrivation person"
  using a_preference_for_nonbeing_can_be_conditional_on_escaping_an_evil[where person=person and prefersEscape=prefersEndOfMisery and prefersNonbeingAsEnd=prefersPrivation and canPreferMeans=asMeans, OF assms] .

lemma two_evaluations_ordered_by_distinct_objects_can_return_opposite_comparisons:
  fixes one two :: "'kind"
    and beingAssessment miseryAssessment :: "'kind \<Rightarrow> nat"
  assumes "beingAssessment one < beingAssessment two"
    "miseryAssessment two < miseryAssessment one"
  shows "\<not> (\<forall> k. beingAssessment k = miseryAssessment k)"
  proof
    assume eq: "\<forall>k. beingAssessment k = miseryAssessment k"
    have "miseryAssessment one < miseryAssessment two" using assms(1) eq by simp
    thus False using assms(2) by simp
  qed

lemma the_rich_mans_plea_is_a_counterexample_to_a_universal_unqualified_wish_for_every_relatives_condemnation:
  fixes brother :: "'person"
    and wishesCondemnation :: "'person \<Rightarrow> bool"
  assumes "\<not> wishesCondemnation brother"
  shows "\<not> (\<forall> p. wishesCondemnation p)"
  using assms by auto

lemma retaining_the_same_attachment_would_preclude_wishing_harm_only_if_it_preserved_friendship_to_the_person:
  fixes friend :: "'person"
    and attached loves wishesHarm :: "'person \<Rightarrow> bool"
  assumes "attached friend"
    "\<forall> p. attached p \<longrightarrow> loves p"
    "\<forall> p. loves p \<longrightarrow> \<not> wishesHarm p"
  shows "\<not> wishesHarm friend"
  using assms by auto

lemma rejecting_an_increase_in_ones_own_penalty_excludes_a_social_outcome_only_if_that_cost_decides_the_choice:
  fixes many alone :: "nat"
    and preferred :: "nat \<Rightarrow> bool"
  assumes "alone < many"
    "\<forall> x y. x < y \<longrightarrow> \<not> preferred y"
  shows "\<not> preferred many"
  using assms by auto

lemma the_gloss_on_isaiah_treats_company_as_a_good_under_one_description_of_the_choice:
  fixes company consoling desiredAspect :: "bool"
  assumes "company"
    "company \<longrightarrow> consoling"
    "consoling \<longrightarrow> desiredAspect"
  shows "desiredAspect"
  using assms by auto

lemma envy_can_make_anothers_happiness_an_object_of_distress_without_changing_its_goodness_for_that_person:
  fixes observer :: "'person"
    and sees regardsAsRival distressed :: "'person \<Rightarrow> bool"
  assumes "sees observer"
    "regardsAsRival observer"
    "\<forall> p. sees p \<longrightarrow> regardsAsRival p \<longrightarrow> distressed p"
  shows "distressed observer"
  using envy_explains_why_anothers_good_can_be_apprehended_as_afflicting[where envious=observer and seesOthersHappiness=sees and regardsItAsRival=regardsAsRival and suffersFromComparison=distressed, OF assms] .

lemma universally_envying_others_goods_implies_the_claimed_wish_only_with_an_additional_motive_of_removal:
  fixes blessed envied grieved wishesLoss :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. blessed p \<longrightarrow> envied p"
    "\<forall> p. envied p \<longrightarrow> grieved p"
    "\<forall> p. grieved p \<longrightarrow> wishesLoss p"
  shows "\<forall> p. blessed p \<longrightarrow> wishesLoss p"
  using assms by auto

lemma a_conditional_preference_for_ones_relatives_can_coexist_with_a_different_first_choice_over_all_outcomes:
  fixes allShare kinSpared othersOnly :: "nat"
  assumes "kinSpared < allShare"
    "othersOnly < kinSpared"
  shows "othersOnly < allShare \<and> othersOnly < kinSpared"
  using assms by auto

lemma retaining_the_ground_of_a_previous_attachment_does_not_preserve_every_friendship_that_arose_from_it:
  fixes motive friend :: "'kind"
    and valued :: "'kind \<Rightarrow> bool"
  assumes "valued motive \<and> \<not> valued friend"
  shows "motive \<noteq> friend \<and> \<not> (\<forall> k. valued k)"
  using assms by auto

lemma two_opposing_motives_allow_a_more_costly_social_outcome_to_be_ranked_higher:
  fixes companyWeight addedCost base :: "nat"
  assumes "addedCost < companyWeight"
  shows "base + addedCost < base + companyWeight"
  using assms by simp

lemma the_good_as_universally_desirable_excludes_hatred_only_under_the_same_description_that_makes_it_desirable:
  fixes god :: "'kind"
    and goodAsSuch lovable hatedAsSuch :: "'kind \<Rightarrow> bool"
  assumes "goodAsSuch god"
    "\<forall> k. goodAsSuch k \<longrightarrow> lovable k"
    "\<forall> k. lovable k \<longrightarrow> \<not> hatedAsSuch k"
  shows "\<not> hatedAsSuch god"
  using assms by auto

lemma identity_with_goodness_excludes_hatred_of_it_precisely_as_goodness:
  fixes god goodness :: "'kind"
    and hatedAsSuch :: "'kind \<Rightarrow> bool"
  assumes "god = goodness"
    "\<not> hatedAsSuch goodness"
  shows "\<not> hatedAsSuch god"
  using assms by auto

lemma the_psalms_attribution_of_hatred_rejects_universal_denial_at_the_level_of_its_ordinary_predication:
  fixes speaker :: "'person"
    and hates :: "'person \<Rightarrow> bool"
  assumes "hates speaker"
  shows "\<not> (\<forall> p. \<not> hates p)"
  using assms by auto

lemma opposition_to_a_divine_effect_can_leave_goodness_itself_outside_the_object_of_hatred:
  fixes adverseEffect goodness :: "'kind"
    and hated :: "'kind \<Rightarrow> bool"
  assumes "hated adverseEffect \<and> \<not> hated goodness"
  shows "adverseEffect \<noteq> goodness \<and> \<not> (\<forall> k. hated k)"
  using opposition_to_a_divine_command_is_not_identical_with_opposition_to_goodness_as_such[where command=adverseEffect and goodness=goodness and hated=hated, OF assms] .

lemma natural_attraction_to_a_good_object_can_be_accompanied_by_a_deliberative_defect:
  fixes choice :: "'kind"
    and natural particular ordered goodWill :: "'kind \<Rightarrow> bool"
  assumes "natural choice"
    "particular choice"
    "\<not> ordered choice"
    "\<forall> k. goodWill k \<longrightarrow> ordered k"
  shows "natural choice \<and> \<not> goodWill choice"
  using natural_goodness_of_inclination_and_failure_of_deliberate_order_to_the_end_can_coexist[where choice=choice and naturallyInclined=natural and particularGood=particular and orderedToEnd=ordered and goodWill=goodWill, OF assms] by blast

lemma the_second_objections_inference_applies_to_vision_of_essence_under_its_own_condition:
  fixes person :: "'person"
    and seesEssence resistsEffect :: "'person \<Rightarrow> bool"
  assumes "\<not> seesEssence person \<and> resistsEffect person"
  shows "\<not> (\<forall> p. resistsEffect p \<longrightarrow> seesEssence p)"
  using assms by auto

end
