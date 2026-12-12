theory Aquinas_SupplementExtentAndDegreesOfBeatitude
  imports Aquinas_SupplementExtentOfBlessedKnowledge Embodiment_And_Happiness Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments
begin

lemma ranking_likeness_by_separation_from_body_would_rank_the_intermediate_state_above_the_resurrected_state:
  fixes before after :: "'kind"
    and likeness happiness :: "'kind \<Rightarrow> nat"
  assumes "likeness after < likeness before"
    "\<forall> x y. likeness x < likeness y \<longrightarrow> happiness x < happiness y"
  shows "happiness after < happiness before"
  using assms(1) assms(2)[rule_format, where x=after and y=before] by blast

lemma a_gain_in_unity_would_give_greater_happiness_under_the_two_proposed_monotonicities:
  fixes joined apart :: "'kind"
    and unity strength joy :: "'kind \<Rightarrow> nat"
  assumes "unity joined < unity apart"
    "\<forall> x y. unity x < unity y \<longrightarrow> strength x < strength y"
    "\<forall> x y. strength x < strength y \<longrightarrow> joy x < joy y"
  shows "joy joined < joy apart"
  using assms(1) assms(2,3)[rule_format, where x=joined and y=apart] by blast

lemma the_absence_of_a_bodily_organ_excludes_an_increase_only_if_all_bodily_cooperation_is_directly_organic:
  fixes increases cooperates usesOrgan :: "bool"
  assumes "\<not> usesOrgan"
    "increases \<longrightarrow> cooperates"
    "cooperates \<longrightarrow> usesOrgan"
  shows "\<not> increases"
  using assms by auto

lemma fixing_joy_entirely_by_its_highest_object_would_leave_it_unchanged_when_another_good_is_added:
  fixes before after :: "'kind"
    and highest :: "'kind \<Rightarrow> nat"
    and joy :: "'kind \<Rightarrow> nat"
  assumes "highest before = highest after"
    "\<forall> x y. highest x = highest y \<longrightarrow> joy x = joy y"
  shows "joy before = joy after"
  using assms by blast

lemma the_gloss_on_the_souls_beneath_the_altar_yields_a_future_increase_if_lesser_dignity_marks_a_lesser_share:
  fixes now after :: "'kind"
    and dignity share :: "'kind \<Rightarrow> nat"
  assumes "dignity now < dignity after"
    "\<forall> x y. dignity x < dignity y \<longrightarrow> share x < share y"
  shows "share now < share after"
  using assms by blast

lemma the_extension_to_the_body_in_the_case_of_punishment_supports_a_parallel_extension_in_reward_only_with_the_analogy:
  fixes body :: "'kind"
    and punishedBefore punishedAfter rewardedBefore rewardedAfter :: "'kind \<Rightarrow> bool"
  assumes "\<not> punishedBefore body \<and> \<not> rewardedBefore body"
    "punishedAfter body"
    "punishedAfter body \<longrightarrow> rewardedAfter body"
  shows "(\<exists> k. punishedAfter k \<and> \<not> punishedBefore k) \<and> (\<exists> k. rewardedAfter k \<and> \<not> rewardedBefore k)"
  using assms by auto

lemma the_reunited_body_adds_both_a_subject_of_happiness_and_an_object_of_the_souls_joy:
  fixes body goodOfBody :: "'kind"
    and sharedBefore sharedAfter rejoicedBefore rejoicedAfter :: "'kind \<Rightarrow> bool"
  assumes "(\<forall> k. sharedBefore k \<longrightarrow> sharedAfter k) \<and> (\<forall> k. rejoicedBefore k \<longrightarrow> rejoicedAfter k)"
    "sharedAfter body \<and> \<not> sharedBefore body"
    "rejoicedAfter goodOfBody \<and> \<not> rejoicedBefore goodOfBody"
  shows "((\<forall> k. sharedBefore k \<longrightarrow> sharedAfter k) \<and> (\<exists> k. sharedAfter k \<and> \<not> sharedBefore k)) \<and> ((\<forall> k. rejoicedBefore k \<longrightarrow> rejoicedAfter k) \<and> (\<exists> k. rejoicedAfter k \<and> \<not> rejoicedBefore k))"
  using assms by auto

lemma increased_intensity_follows_on_the_earlier_accounts_additional_premises_about_natural_completeness_and_operation:
  fixes apart risen :: "'kind"
    and completeness operation joy :: "'kind \<Rightarrow> nat"
  assumes "completeness apart < completeness risen"
    "\<forall> x y. completeness x < completeness y \<longrightarrow> operation x < operation y"
    "\<forall> x y. operation x < operation y \<longrightarrow> joy x < joy y"
  shows "joy apart < joy risen"
  using assms(1) assms(2,3)[rule_format, where x=apart and y=risen] by blast

lemma strict_extension_of_participation_does_not_entail_strict_intensity_without_the_additional_premise:
  shows "\<not> (\<forall>(degree::bool \<Rightarrow> nat)(shares::bool \<Rightarrow> bool \<Rightarrow> bool). (\<not> shares False True) \<longrightarrow> shares True True \<longrightarrow> degree False < degree True)"
  proof -
    obtain degree :: "bool \<Rightarrow> nat" and shares :: "bool \<Rightarrow> bool \<Rightarrow> bool" where equal: "degree False = degree True" and earlier: "\<not> shares False True" and later: "shares True True" using bodily_participation_can_increase_the_extension_with_equal_intensity by blast
    show ?thesis
    proof
      assume rule: "\<forall>(d::bool \<Rightarrow> nat)(s::bool \<Rightarrow> bool \<Rightarrow> bool). (\<not> s False True) \<longrightarrow> s True True \<longrightarrow> d False < d True"
      have "degree False < degree True" using rule[rule_format, where d=degree and s=shares] earlier later by blast
      with equal show False by simp
    qed
  qed

lemma lombards_increase_of_joy_after_reunion_is_compatible_with_a_soul_already_joyful_in_the_intermediate_state:
  fixes apart risen :: "'kind"
    and joy knowledge :: "'kind \<Rightarrow> nat"
  assumes "0 < joy apart"
    "joy apart < joy risen"
    "knowledge apart < knowledge risen"
  shows "0 < joy risen \<and> knowledge apart < knowledge risen"
  using the_joy_of_the_intermediate_state_leaves_room_for_the_glory_of_resurrection[where intermediate=apart and risen=risen and joy=joy and knowledge=knowledge, OF assms] by blast

lemma the_motion_of_a_healthy_heart_shows_that_likeness_by_perfection_need_not_copy_immobility:
  fixes beating still :: "'kind"
    and perfection likeness :: "'kind \<Rightarrow> nat"
  assumes "perfection still < perfection beating"
    "\<forall> x y. perfection x < perfection y \<longrightarrow> likeness x < likeness y"
  shows "likeness still < likeness beating"
  using assms by blast

lemma a_power_naturally_ordered_to_matter_can_operate_more_strongly_in_matter_than_apart:
  fixes power :: "'kind"
    and apart joined :: "'kind \<Rightarrow> nat"
  assumes "apart power < joined power"
  shows "\<not> (\<forall> k. joined k \<le> apart k)"
  using assms by (metis not_less)

lemma the_improvement_of_the_whole_subject_can_aid_intellectual_activity_without_making_the_body_its_direct_organ:
  fixes body :: "'kind"
    and completes aids directOrgan :: "'kind \<Rightarrow> bool"
  assumes "completes body"
    "\<forall> k. completes k \<longrightarrow> aids k"
    "\<not> directOrgan body"
  shows "aids body \<and> \<not> directOrgan body"
  using assms by auto

lemma adding_a_distinct_finite_good_gives_two_objects_of_joy_without_enlarging_the_infinite_object:
  fixes god bodyGood :: "'kind"
    and joyfulBefore joyfulAfter :: "'kind \<Rightarrow> bool"
  assumes "joyfulBefore god \<and> joyfulAfter god"
    "joyfulAfter bodyGood \<and> \<not> joyfulBefore bodyGood"
  shows "god \<noteq> bodyGood \<and> (\<exists> x y. x \<noteq> y \<and> joyfulAfter x \<and> joyfulAfter y)"
  proof -
    have neq: "god \<noteq> bodyGood" using assms by auto
    have witness: "\<exists>x y. x \<noteq> y \<and> joyfulAfter x \<and> joyfulAfter y" by (rule exI[where x=god], rule exI[where x=bodyGood], use neq assms in auto)
    show ?thesis using neq witness by blast
  qed

lemma a_term_lacking_every_relation_to_reward_would_fail_as_a_name_for_grades_of_reward:
  fixes mansion :: "'kind"
    and namesGrade signifiesReward :: "'kind \<Rightarrow> bool"
  assumes "\<not> signifiesReward mansion"
    "\<forall> k. namesGrade k \<longrightarrow> signifiesReward k"
  shows "\<not> namesGrade mansion"
  using assms by auto

lemma one_spiritual_place_allows_only_one_dwelling_if_every_dwelling_is_individuated_by_its_place_alone:
  fixes first second :: "'kind"
    and place :: "'kind \<Rightarrow> nat"
  assumes "place first = place second"
    "\<forall> x y. place x = place y \<longrightarrow> x = y"
  shows "first = second"
  using assms by blast

lemma inferring_no_final_dwellings_from_their_absence_in_purgatory_requires_equivalence_across_the_two_states:
  fixes intermediate final :: "bool"
  assumes "\<not> intermediate"
    "final \<longrightarrow> intermediate"
  shows "\<not> final"
  using assms by auto

lemma augustines_reading_of_many_mansions_gives_a_real_difference_of_reward:
  fixes first second :: "'person"
    and dignity grade :: "'person \<Rightarrow> nat"
  assumes "dignity first \<noteq> dignity second"
    "\<forall> x y. grade x = grade y \<longrightarrow> dignity x = dignity y"
  shows "grade first \<noteq> grade second"
  using assms by blast

lemma the_city_analogy_provides_an_ordered_distinction_if_its_relevant_structure_is_preserved:
  fixes low high :: "'kind"
    and civic heavenly :: "'kind \<Rightarrow> nat"
  assumes "civic low < civic high"
    "\<forall> x y. civic x < civic y \<longrightarrow> heavenly x < heavenly y"
  shows "heavenly low \<noteq> heavenly high"
  using assms by (metis less_irrefl)

lemma one_final_object_allows_distinct_modes_of_repose_in_it:
  fixes first second :: "'person"
    and god :: "'kind"
    and endOf :: "'person \<Rightarrow> 'kind"
    and degree :: "'person \<Rightarrow> nat"
  assumes "endOf first = god \<and> endOf second = god"
    "degree first < degree second"
  shows "endOf first = endOf second \<and> degree first \<noteq> degree second"
  using assms by auto

lemma dwelling_connotes_reward_through_the_end_to_which_merit_is_ordered:
  fixes attained reward :: "'kind"
    and denotesEnd :: "'kind \<Rightarrow> bool"
  assumes "denotesEnd attained"
    "attained = reward"
  shows "denotesEnd reward"
  using assms by auto

lemma unequal_degrees_of_approach_do_not_multiply_the_spiritual_terminus:
  shows "\<exists>(first::nat)(second::nat). first < second \<and> 0 < first"
  by (rule exI[where x=1], rule exI[where x=2], simp)

lemma a_state_that_is_still_on_the_way_fails_the_finality_required_by_a_permanent_dwelling:
  fixes purgatory limbo :: "'kind"
    and atEnd hasMansion :: "'kind \<Rightarrow> bool"
  assumes "\<not> atEnd purgatory \<and> \<not> atEnd limbo"
    "\<forall> k. hasMansion k \<longrightarrow> atEnd k"
  shows "\<not> hasMansion purgatory \<and> \<not> hasMansion limbo"
  using assms by auto

lemma a_natural_rank_would_determine_the_grade_if_virtue_in_the_parable_meant_natural_capacity_alone:
  fixes low high :: "'person"
    and capacity gift :: "'person \<Rightarrow> nat"
  assumes "\<forall> x y. capacity x < capacity y \<longrightarrow> gift x < gift y"
    "capacity low < capacity high"
  shows "gift low < gift high"
  using assms by blast

lemma recompense_according_to_works_excludes_charity_as_a_source_of_difference_only_if_works_are_considered_apart_from_it:
  fixes first second :: "'person"
    and externalAct reward :: "'person \<Rightarrow> nat"
  assumes "externalAct first = externalAct second"
    "\<forall> x y. externalAct x = externalAct y \<longrightarrow> reward x = reward y"
  shows "reward first = reward second"
  using assms by blast

lemma crowning_the_contestant_gives_a_necessary_act_without_yet_identifying_its_meritorious_principle:
  fixes athlete :: "'person"
    and strong contested crowned :: "'person \<Rightarrow> bool"
  assumes "strong athlete \<and> \<not> contested athlete"
    "\<forall> p. crowned p \<longrightarrow> contested p"
  shows "strong athlete \<and> \<not> crowned athlete"
  using assms by auto

lemma charity_orders_beatitude_through_the_intermediate_relation_of_union_with_god:
  fixes first second :: "'person"
    and charity union joy :: "'person \<Rightarrow> nat"
  assumes "charity first < charity second"
    "\<forall> x y. charity x < charity y \<longrightarrow> union x < union y"
    "\<forall> x y. union x < union y \<longrightarrow> joy x < joy y"
  shows "joy first < joy second"
  using assms(1) assms(2,3)[rule_format, where x=first and y=second] by blast

lemma mere_implication_from_charity_to_beatitude_does_not_supply_the_strict_grade_principle:
  shows "\<exists>reward::nat \<Rightarrow> nat. (\<forall> n. 0 < n \<longrightarrow> 0 < reward n) \<and> \<not> (\<forall> x y. x < y \<longrightarrow> reward x < reward y)"
  by (rule exI[where x="\<lambda>n::nat. 1::nat"], simp, rule exI[where x="0::nat"], rule exI[where x="1::nat"], simp)

lemma the_immediate_grade_of_vision_and_its_remote_meritorious_ground_use_charity_in_different_states:
  fixes first second :: "'person"
    and moreLove desire light clearer earthlyLove meritorious :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "moreLove first second"
    "\<forall> x y. moreLove x y \<longrightarrow> desire x y"
    "\<forall> x y. desire x y \<longrightarrow> light x y"
    "\<forall> x y. light x y \<longrightarrow> clearer x y"
    "earthlyLove first second"
    "\<forall> x y. earthlyLove x y \<longrightarrow> meritorious x y"
  shows "clearer first second \<and> meritorious first second"
  using charity_and_degrees_of_vision[where moreCharity=moreLove and moreDesire=desire and moreLight=light and clearerVision=clearer, OF assms(2,3,4)] assms(1,5) assms(6)[rule_format, where x=first and y=second] by blast

lemma a_disposition_of_capacity_and_striving_does_not_replace_charity_as_the_form_of_merit:
  fixes person :: "'person"
    and capacity strives love merits :: "'person \<Rightarrow> bool"
  assumes "capacity person \<and> strives person"
    "\<not> love person"
    "\<forall> p. merits p \<longrightarrow> love p"
  shows "(capacity person \<and> strives person) \<and> \<not> merits person"
  using assms by auto

lemma reward_for_works_can_depend_on_charity_through_what_makes_the_works_meritorious:
  fixes formed meritorious repaid :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. repaid k \<longrightarrow> meritorious k"
    "\<forall> k. meritorious k \<longrightarrow> formed k"
  shows "\<forall> k. \<not> formed k \<longrightarrow> \<not> repaid k"
  using assms by auto

lemma different_accidental_rewards_can_accompany_an_equal_essential_reward_for_acts_of_different_kinds:
  fixes first second :: "'kind"
    and charity essential incidental :: "'kind \<Rightarrow> nat"
  assumes "charity first = charity second"
    "\<forall> x y. charity x = charity y \<longrightarrow> essential x = essential y"
    "incidental first \<noteq> incidental second"
  shows "essential first = essential second \<and> incidental first \<noteq> incidental second"
  using assms by blast

end
