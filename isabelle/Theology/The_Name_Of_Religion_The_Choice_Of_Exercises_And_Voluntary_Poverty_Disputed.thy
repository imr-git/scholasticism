theory The_Name_Of_Religion_The_Choice_Of_Exercises_And_Voluntary_Poverty_Disputed
  imports Religious_Profession The_Communitys_Need_The_Goods_Entrusted_And_The_Prior_Profession_Disputed
begin

lemma augustines_common_sense_of_religion_and_its_special_use_for_a_professed_life_can_have_different_extensions:
  fixes directs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and worshiper :: "'p"
    and actOfPrayer otherAct :: "'a"
  assumes "directs worshiper actOfPrayer"
    "\<not> directs worshiper otherAct"
  shows "(\<exists> a. directs worshiper a) \<and> \<not> (\<forall> a. directs worshiper a)"
  using assms by blast

lemma offering_something_to_worship_and_dedicating_the_whole_life_differ_in_the_scope_of_the_predicate:
  fixes directs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and worshiper :: "'p"
    and actOfPrayer otherAct :: "'a"
  assumes "directs worshiper actOfPrayer"
    "\<not> directs worshiper otherAct"
  shows "(\<exists> a. directs worshiper a) \<and> \<not> (\<forall> a. directs worshiper a)"
  by (rule augustines_common_sense_of_religion_and_its_special_use_for_a_professed_life_can_have_different_extensions[where directs=directs and worshiper=worshiper and actOfPrayer=actOfPrayer and otherAct=otherAct, OF assms])

lemma ciceros_definition_mentions_worship_without_restricting_worship_to_the_external_acts_of_an_ordained_minister:
  fixes worship sacredOffice :: "'a \<Rightarrow> bool"
    and piousDeed :: "'a"
  assumes "worship piousDeed"
    "\<not> sacredOffice piousDeed"
  shows "\<not> (\<forall> a. worship a \<longrightarrow> sacredOffice a)"
  using assms by blast

lemma a_life_dedicated_to_god_can_order_the_acts_of_many_other_virtues_to_religion:
  fixes professed :: "'p \<Rightarrow> bool"
    and undertakes serves :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and religious :: "'p"
  assumes "professed religious"
    "\<forall> p a. professed p \<longrightarrow> undertakes p a \<longrightarrow> serves p a"
  shows "\<forall> a. undertakes religious a \<longrightarrow> serves religious a"
  by (rule a_stable_dedication_can_order_many_distinct_acts_to_divine_service[where professed=professed and undertakes=undertakes and directsToService=serves and religious=religious, OF assms])

lemma beginners_in_a_religious_community_can_be_truthful_in_professing_an_end_they_have_not_yet_reached:
  fixes profession intends attained sincere :: "'p \<Rightarrow> bool"
    and novice :: "'p"
  assumes "profession novice \<and> intends novice"
    "\<not> attained novice"
    "\<forall> p. profession p \<longrightarrow> intends p \<longrightarrow> sincere p"
  shows "sincere novice \<and> \<not> (\<forall> p. sincere p \<longrightarrow> attained p)"
  by (rule pauls_pursuit_in_philippians_can_make_a_profession_truthful_before_the_promised_end_is_attained[where professesPursuit=profession and intends=intends and attained=attained and sincere=sincere and pilgrim=novice, OF assms])

lemma the_renunciation_in_origens_reading_of_matthew_can_begin_the_work_which_leads_toward_perfection:
  fixes profession intends attained sincere :: "'p \<Rightarrow> bool"
    and novice :: "'p"
  assumes "profession novice \<and> intends novice"
    "\<not> attained novice"
    "\<forall> p. profession p \<longrightarrow> intends p \<longrightarrow> sincere p"
  shows "sincere novice \<and> \<not> (\<forall> p. sincere p \<longrightarrow> attained p)"
  by (rule beginners_in_a_religious_community_can_be_truthful_in_professing_an_end_they_have_not_yet_reached[where profession=profession and intends=intends and attained=attained and sincere=sincere and novice=novice, OF assms])

lemma a_school_for_perfect_charity_can_also_be_a_place_of_penance_if_its_exercises_remove_occasions_of_fault:
  fixes removesObstacle cutsOccasion helpsGrowth helpsPenance :: "'a \<Rightarrow> bool"
    and discipline :: "'a"
  assumes "removesObstacle discipline \<and> cutsOccasion discipline"
    "\<forall> a. removesObstacle a \<longrightarrow> helpsGrowth a"
    "\<forall> a. cutsOccasion a \<longrightarrow> helpsPenance a"
  shows "helpsGrowth discipline \<and> helpsPenance discipline"
  using assms by blast

lemma removal_of_an_occasion_of_sin_explains_the_additional_penitential_use_of_a_formative_practice:
  fixes removesObstacle cutsOccasion helpsGrowth helpsPenance :: "'a \<Rightarrow> bool"
    and discipline :: "'a"
  assumes "removesObstacle discipline \<and> cutsOccasion discipline"
    "\<forall> a. removesObstacle a \<longrightarrow> helpsGrowth a"
    "\<forall> a. cutsOccasion a \<longrightarrow> helpsPenance a"
  shows "helpsGrowth discipline \<and> helpsPenance discipline"
  by (rule a_school_for_perfect_charity_can_also_be_a_place_of_penance_if_its_exercises_remove_occasions_of_fault[where removesObstacle=removesObstacle and cutsOccasion=cutsOccasion and helpsGrowth=helpsGrowth and helpsPenance=helpsPenance and discipline=discipline, OF assms])

lemma abbot_mosess_exercises_take_their_place_in_the_religious_life_from_the_end_of_charity_pursued_through_them:
  fixes directed :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and reading fasting :: "'a"
    and charity :: "'e"
  assumes "directed reading charity"
    "directed fasting charity"
    "reading \<noteq> fasting"
  shows "\<exists> a d. a \<noteq> d \<and> directed a charity \<and> directed d charity"
  using assms by blast

lemma a_profession_to_pursue_perfection_does_not_as_such_assign_every_available_instrument:
  fixes useful prescribed bound :: "'a \<Rightarrow> bool"
    and exercise :: "'a"
  assumes "useful exercise"
    "\<not> prescribed exercise"
    "\<forall> a. bound a \<longrightarrow> prescribed a"
  shows "\<not> (\<forall> a. useful a \<longrightarrow> bound a)"
  by (rule undertaking_one_rule_need_not_bind_a_person_to_every_permissible_exercise[where useful=useful and writtenInRule=prescribed and bindingByProfession=bound and exercise=exercise, OF assms])

lemma pythagorass_name_of_lover_of_wisdom_gives_an_example_of_sincere_study_before_possession_of_wisdom:
  fixes studies professesAim alreadyWise :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "studies learner \<and> \<not> alreadyWise learner"
    "\<forall> p. studies p \<longrightarrow> professesAim p"
  shows "professesAim learner \<and> \<not> (\<forall> p. professesAim p \<longrightarrow> alreadyWise p)"
  using assms by blast

lemma gregorys_image_of_leaving_egypt_commends_earnest_work_without_making_every_feasible_good_an_actual_duty:
  fixes possible required despised :: "'a \<Rightarrow> bool"
    and extra :: "'a"
  assumes "possible extra \<and> \<not> required extra"
    "\<not> despised extra"
  shows "\<not> (\<forall> a. possible a \<longrightarrow> required a) \<and> \<not> despised extra"
  using assms by blast

lemma the_omission_of_a_feasible_extra_work_need_not_show_contempt_for_spiritual_progress:
  fixes possible required despised :: "'a \<Rightarrow> bool"
    and extra :: "'a"
  assumes "possible extra \<and> \<not> required extra"
    "\<not> despised extra"
  shows "\<not> (\<forall> a. possible a \<longrightarrow> required a) \<and> \<not> despised extra"
  by (rule gregorys_image_of_leaving_egypt_commends_earnest_work_without_making_every_feasible_good_an_actual_duty[where possible=possible and required=required and despised=despised and extra=extra, OF assms])

lemma the_secular_person_who_keeps_one_counsel_distinguishes_a_particular_good_act_from_a_whole_profession:
  fixes observes professed :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "observes person"
    "\<not> professed person"
  shows "\<not> (\<forall> p. observes p \<longrightarrow> professed p)"
  using assms by blast

lemma a_secular_instance_of_continence_rules_out_identifying_one_counsel_with_a_whole_state:
  fixes observes professed :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "observes person"
    "\<not> professed person"
  shows "\<not> (\<forall> p. observes p \<longrightarrow> professed p)"
  by (rule the_secular_person_who_keeps_one_counsel_distinguishes_a_particular_good_act_from_a_whole_profession[where observes=observes and professed=professed and person=person, OF assms])

lemma two_professed_rules_can_bind_their_members_to_different_works_while_having_one_end:
  fixes promised boundByRule :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'p"
    and practice :: "'a"
  assumes "promised first practice"
    "\<not> promised second practice"
    "\<forall> p a. boundByRule p a \<longleftrightarrow> promised p a"
  shows "boundByRule first practice \<and> \<not> boundByRule second practice"
  using assms by blast

lemma pauls_concern_for_the_weak_giver_does_not_make_every_complete_gift_unlawful:
  fixes needsReserve mayRenounce :: "'p \<Rightarrow> bool"
    and weak prepared :: "'p"
  assumes "needsReserve weak"
    "mayRenounce prepared"
    "\<forall> p. needsReserve p \<longrightarrow> \<not> mayRenounce p"
  shows "\<not> mayRenounce weak \<and> \<not> (\<forall> p. \<not> mayRenounce p)"
  using assms by blast

lemma a_qualification_of_pauls_appeal_to_the_corinthians_distinguishes_nonobligation_from_an_unqualified_prohibition:
  fixes needsReserve mayRenounce :: "'p \<Rightarrow> bool"
    and weak prepared :: "'p"
  assumes "needsReserve weak"
    "mayRenounce prepared"
    "\<forall> p. needsReserve p \<longrightarrow> \<not> mayRenounce p"
  shows "\<not> mayRenounce weak \<and> \<not> (\<forall> p. \<not> mayRenounce p)"
  by (rule pauls_concern_for_the_weak_giver_does_not_make_every_complete_gift_unlawful[where needsReserve=needsReserve and mayRenounce=mayRenounce and weak=weak and prepared=prepared, OF assms])

lemma the_objection_from_proverbs_identifies_a_risk_of_desire_in_want_before_applying_it_to_every_case_of_poverty:
  fixes poor covets :: "'p \<Rightarrow> bool"
    and unwilling voluntary :: "'p"
  assumes "poor unwilling \<and> covets unwilling"
    "poor voluntary \<and> \<not> covets voluntary"
  shows "(\<exists> p. poor p \<and> covets p) \<and> \<not> (\<forall> p. poor p \<longrightarrow> covets p)"
  using assms by blast

lemma the_risk_traced_to_a_desire_to_be_rich_is_not_entailed_by_having_few_possessions:
  fixes wantsWealth hasFew dangerFromDesire :: "'p \<Rightarrow> bool"
    and giver :: "'p"
  assumes "hasFew giver \<and> \<not> wantsWealth giver"
    "\<forall> p. dangerFromDesire p \<longrightarrow> wantsWealth p"
  shows "hasFew giver \<and> \<not> dangerFromDesire giver"
  using assms by blast

lemma an_extreme_quantity_falls_outside_the_virtuous_mean_only_if_the_measure_of_virtue_is_a_quantitative_midpoint:
  fixes total reasonable :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "total gift"
    "reasonable gift"
  shows "\<not> (\<forall> a. total a \<longrightarrow> \<not> reasonable a)"
  using assms by blast

lemma two_complete_dispositions_of_wealth_can_have_equal_quantity_but_different_relations_to_reason:
  fixes amount :: "'a \<Rightarrow> 'q"
    and reasonable :: "'a \<Rightarrow> bool"
    and following waste :: "'a"
  assumes "amount following = amount waste"
    "reasonable following"
    "\<not> reasonable waste"
  shows "\<not> (\<forall> a d. amount a = amount d \<longrightarrow> (reasonable a \<longleftrightarrow> reasonable d))"
  using assms by blast

lemma risks_of_wealth_for_contemplative_attention_can_coexist_with_its_usefulness_for_outward_works:
  fixes activeAid distracts assistsStudy :: "'g \<Rightarrow> bool"
    and possession :: "'g"
  assumes "activeAid possession \<and> distracts possession"
    "\<forall> g. distracts g \<longrightarrow> \<not> assistsStudy g"
  shows "activeAid possession \<and> \<not> (\<forall> g. activeAid g \<longrightarrow> assistsStudy g)"
  using assms by blast

lemma the_instrument_of_some_outward_works_can_require_attention_that_is_unavailable_for_contemplation:
  fixes activeAid distracts assistsStudy :: "'g \<Rightarrow> bool"
    and possession :: "'g"
  assumes "activeAid possession \<and> distracts possession"
    "\<forall> g. distracts g \<longrightarrow> \<not> assistsStudy g"
  shows "activeAid possession \<and> \<not> (\<forall> g. activeAid g \<longrightarrow> assistsStudy g)"
  by (rule risks_of_wealth_for_contemplative_attention_can_coexist_with_its_usefulness_for_outward_works[where activeAid=activeAid and distracts=distracts and assistsStudy=assistsStudy and possession=possession, OF assms])

lemma a_bishops_freedom_from_a_particular_poverty_obligation_does_not_remove_its_role_in_a_different_profession:
  fixes vowed needed bound :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "\<not> vowed bishop"
    "\<not> needed bishop"
    "\<forall> p. bound p \<longrightarrow> vowed p \<or> needed p"
  shows "\<not> bound bishop"
  by (rule a_counsel_about_poverty_would_bind_every_bishop_only_if_vowed_or_necessary_to_the_pastoral_work[where vowed=vowed and requiredByOffice=needed and bound=bound and bishop=bishop, OF assms])

lemma the_pastoral_use_of_goods_and_the_formative_renunciation_of_goods_belong_to_distinct_undertakings:
  fixes vowed needed bound :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "\<not> vowed bishop"
    "\<not> needed bishop"
    "\<forall> p. bound p \<longrightarrow> vowed p \<or> needed p"
  shows "\<not> bound bishop"
  by (rule a_bishops_freedom_from_a_particular_poverty_obligation_does_not_remove_its_role_in_a_different_profession[where vowed=vowed and needed=needed and bound=bound and bishop=bishop, OF assms])

lemma the_continued_giving_of_alms_requires_some_good_to_give_while_a_person_can_already_have_given_the_goods_away:
  fixes holds gives :: "'t \<Rightarrow> bool"
    and donation later :: "'t"
  assumes "gives donation"
    "\<not> holds later"
    "\<forall> t. gives t \<longrightarrow> holds t"
  shows "gives donation \<and> \<not> gives later \<and> donation \<noteq> later"
  using assms by metis

lemma gregorys_sacrifice_and_whole_offering_differ_in_what_remains_available_to_the_giver:
  fixes offered retained :: "'g \<Rightarrow> bool"
    and first second :: "'g"
  assumes "offered first"
    "retained second"
    "\<forall> g. retained g \<longrightarrow> \<not> offered g"
  shows "(\<exists> g. offered g) \<and> (\<exists> g. \<not> offered g) \<and> first \<noteq> second"
  using assms by metis

lemma gregorys_description_of_the_just_who_lay_goods_aside_takes_renunciation_as_an_exercise_toward_an_inward_end:
  fixes renounces removes activates :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "renounces gift"
    "\<forall> a. renounces a \<longrightarrow> removes a"
    "\<forall> a. removes a \<longrightarrow> activates a"
  shows "activates gift"
  by (rule renouncing_property_can_remove_a_source_of_distraction_in_training_for_charity[where renouncesProperty=renounces and removesCare=removes and aidsAttention=activates and poverty=gift, OF assms])

end
