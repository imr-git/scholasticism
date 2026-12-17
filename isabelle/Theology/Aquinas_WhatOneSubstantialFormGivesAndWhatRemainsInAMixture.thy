theory Aquinas_WhatOneSubstantialFormGivesAndWhatRemainsInAMixture
  imports Aquinas_TheGradesOfLifeAndTheUnityOfTheAnimal
begin

lemma the_definition_of_soul_as_act_of_a_body_would_require_another_substantial_form_if_it_presupposed_an_actually_existing_body_without_soul:
  fixes soul :: "'kind"
    and makesBody alreadyPresent :: "'kind \<Rightarrow> bool"
  assumes "\<exists> f. makesBody f \<and> alreadyPresent f"
    "\<not> alreadyPresent soul"
  shows "\<exists> f. makesBody f \<and> f \<noteq> soul"
  using assms by metis

lemma the_self_movers_distinct_moved_part_would_need_a_prior_form_if_it_were_already_a_body_before_the_soul_acts_as_form:
  fixes soul :: "'kind"
    and actualizesMoved priorToSoul :: "'kind \<Rightarrow> bool"
  assumes "\<exists> f. actualizesMoved f"
    "\<forall> f. actualizesMoved f \<longrightarrow> priorToSoul f"
    "\<not> priorToSoul soul"
  shows "\<exists> f. actualizesMoved f \<and> priorToSoul f \<and> f \<noteq> soul"
  using assms by metis

lemma immediate_actualization_of_matter_only_entails_minimum_rank_if_all_immediate_forms_have_the_same_lowest_rank:
  fixes soul :: "'kind"
    and immediate :: "'kind \<Rightarrow> bool"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "0 < rank soul"
    "\<forall> f. immediate f \<longrightarrow> rank f = 0"
  shows "\<not> immediate soul \<and> rank soul \<noteq> 0"
  using assms by auto

lemma distinguishing_mixture_from_complete_corruption_yields_other_actual_forms_only_if_surviving_powers_require_the_forms_themselves_as_substances:
  fixes element soul :: "'kind"
    and survivesInPower actualForm :: "'kind \<Rightarrow> bool"
  assumes "element \<noteq> soul"
    "survivesInPower element"
    "\<forall> x. survivesInPower x \<longrightarrow> actualForm x"
  shows "actualForm element \<and> (\<exists> x. actualForm x \<and> x \<noteq> soul)"
  using assms by blast

lemma the_uniqueness_of_a_humans_substantial_act_of_being_gives_one_substantial_form_under_the_nonduplication_principle:
  fixes soul :: "'kind"
    and substantial :: "'kind \<Rightarrow> bool"
    and gives :: "'kind \<Rightarrow> 'kind"
    and sharedBeing :: "'kind"
  assumes "substantial soul"
    "\<forall> f. substantial f \<longrightarrow> gives f = sharedBeing"
    "\<forall> f g. substantial f \<longrightarrow> substantial g \<longrightarrow> gives f = gives g \<longrightarrow> f = g"
  shows "(\<forall> f. substantial f \<longrightarrow> f = soul) \<and> \<not> (\<exists> f. substantial f \<and> f \<noteq> soul)"
  using assms by metis

lemma heating_an_existing_subject_changes_its_qualification_without_generating_the_subject_which_remains:
  fixes cold heated :: "'kind"
    and existsAt hot :: "'kind \<Rightarrow> bool"
  assumes "existsAt cold \<and> \<not> hot cold"
    "existsAt heated \<and> hot heated"
  shows "(cold \<noteq> heated \<and> existsAt cold \<and> existsAt heated) \<and> \<not> (\<forall> x y. \<not> hot x \<longrightarrow> hot y \<longrightarrow> \<not> existsAt x)"
  using assms by metis

lemma an_already_substantial_substrate_would_reduce_the_arrival_of_the_human_soul_to_a_qualified_change:
  fixes soul :: "'kind"
    and prior actualBefore givesBeing substantial :: "'kind \<Rightarrow> bool"
  assumes "substantial soul"
    "\<forall> f. substantial f \<longrightarrow> givesBeing f"
    "\<forall> f. prior f \<longrightarrow> actualBefore f"
    "\<forall> f. actualBefore f \<longrightarrow> \<not> givesBeing f"
  shows "(substantial soul \<and> givesBeing soul) \<and> \<not> prior soul"
  proof -
  note h = a_prior_substantial_form_would_make_the_soul_accidental[where soul=soul and priorForm=prior and actualBefore=actualBefore and givesUnqualifiedBeing=givesBeing and substantial=substantial, OF assms]
  show ?thesis using h assms by blast
qed

lemma one_rational_form_can_supply_a_bodily_power_through_its_retention_of_the_lower_grade_which_has_that_power:
  fixes higher animal bodily :: "'person"
    and power :: "'kind"
    and exercises :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and retains :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "retains higher animal"
    "retains animal bodily"
    "\<forall> x y f. retains x y \<longrightarrow> exercises y f \<longrightarrow> exercises x f"
    "exercises bodily power"
  shows "exercises higher power \<and> exercises animal power"
  proof -
  note h = the_intellectual_souls_ability_to_supply_both_subordinate_grades_of_operation_transfers_through_the_sensitive_grade[where mind=higher and sense=animal and growth=bodily and exercises=exercises and containsPower=retains, OF assms(1-3)]
  show ?thesis using h assms by blast
qed

lemma the_ability_of_the_living_body_to_exercise_a_second_act_can_remain_while_its_first_actuality_is_already_present:
  fixes sleeping acting :: "'kind"
    and alive usesSense canExercise :: "'kind \<Rightarrow> bool"
  assumes "alive sleeping \<and> alive acting"
    "\<not> usesSense sleeping \<and> usesSense acting"
    "\<forall> t. alive t \<longrightarrow> canExercise t"
  shows "(alive sleeping \<and> canExercise sleeping \<and> \<not> usesSense sleeping) \<and> \<not> (\<forall> t. canExercise t \<longrightarrow> \<not> alive t)"
  using assms by blast

lemma the_bodys_prior_actuality_for_motion_is_explained_by_the_very_soul_whose_motive_power_later_moves_it:
  fixes formation motion :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and source :: "'kind \<Rightarrow> 'kind"
    and soul :: "'kind"
  assumes "prior formation motion"
    "\<forall> t. \<not> prior t t"
    "source formation = soul"
    "source motion = soul"
  shows "(formation \<noteq> motion \<and> source formation = source motion) \<and> \<not> (\<forall> x y. prior x y \<longrightarrow> source x \<noteq> source y)"
  using assms by metis

lemma two_immediate_forms_can_differ_in_rank_by_the_additional_perfection_one_supplies:
  fixes lower higher :: "'kind"
    and immediate givesBeing understands :: "'kind \<Rightarrow> bool"
  assumes "immediate lower \<and> immediate higher"
    "givesBeing lower \<and> \<not> understands lower"
    "givesBeing higher \<and> understands higher"
  shows "(immediate lower \<and> immediate higher \<and> lower \<noteq> higher) \<and> \<not> (\<forall> x y. immediate x \<longrightarrow> immediate y \<longrightarrow> (understands x \<longleftrightarrow> understands y))"
  using assms by metis

lemma two_intact_elementary_bodies_that_require_distinct_places_cannot_each_be_present_throughout_a_homogeneous_mixture:
  fixes fire water :: "'person"
    and point :: "'kind"
    and occupies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and throughout :: "'person \<Rightarrow> bool"
  assumes "fire \<noteq> water"
    "\<forall> b. throughout b \<longrightarrow> occupies b point"
    "\<forall> x y k. occupies x k \<longrightarrow> occupies y k \<longrightarrow> x = y"
  shows "\<not> (throughout fire \<and> throughout water) \<and> \<not> (\<forall> b. throughout b)"
  using assms by blast

lemma graded_amounts_of_some_quality_and_the_kinds_of_substantial_forms_have_different_rules_for_preserving_identity:
  fixes first second :: "'kind"
    and degree kind :: "'kind \<Rightarrow> nat"
    and substantive accidental :: "'kind \<Rightarrow> bool"
  assumes "degree first \<noteq> degree second"
    "kind first = kind second"
    "\<forall> x y. substantive x \<longrightarrow> substantive y \<longrightarrow> degree x \<noteq> degree y \<longrightarrow> kind x \<noteq> kind y"
    "\<forall> x. substantive x \<or> accidental x"
  shows "\<not> (substantive first \<and> substantive second) \<and> \<not> (\<exists> x. \<not> substantive x \<and> \<not> accidental x)"
  using assms by blast

lemma a_tempered_quality_can_retain_an_elements_power_while_the_actual_substantial_form_is_the_mixtures_own:
  fixes element mixture :: "'kind"
    and quality :: "'kind"
    and retainsPower disposes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and actualForm :: "'kind \<Rightarrow> bool"
  assumes "retainsPower quality element"
    "disposes quality mixture"
    "actualForm mixture \<and> \<not> actualForm element"
  shows "(retainsPower quality element \<and> disposes quality mixture \<and> element \<noteq> mixture) \<and> \<not> (\<forall> q e. retainsPower q e \<longrightarrow> actualForm e)"
  using assms by metis

end
