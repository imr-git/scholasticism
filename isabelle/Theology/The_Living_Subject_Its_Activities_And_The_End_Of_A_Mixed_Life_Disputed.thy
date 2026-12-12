theory The_Living_Subject_Its_Activities_And_The_End_Of_A_Mixed_Life_Disputed
  imports Ordering_A_Life Elishas_Bones_The_Publicans_Prayer_And_What_A_Sign_Confirms_Disputed
begin

datatype principal_end_of_life = KnowingTruth | DirectingWork
fun alternating_end :: "bool \<Rightarrow> principal_end_of_life" where
 "alternating_end False=KnowingTruth" | "alternating_end True=DirectingWork"

lemma an_operation_can_reveal_a_living_subject_through_a_power_that_derives_from_the_subjects_form:
  fixes givesBeing :: "'f \<Rightarrow> 's \<Rightarrow> bool"
    and groundsPower :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and exercises :: "'s \<Rightarrow> 'p \<Rightarrow> 'a \<Rightarrow> bool"
    and characteristic :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and soul :: "'f"
    and living :: "'s"
    and power :: "'p"
    and actOfLife :: "'a"
  assumes "givesBeing soul living"
    "groundsPower soul power"
    "exercises living power actOfLife"
    "\<forall> f s p a. givesBeing f s \<longrightarrow> groundsPower f p \<longrightarrow> exercises s p a \<longrightarrow> characteristic s a"
  shows "\<exists> p. groundsPower soul p \<and> exercises living p actOfLife \<and> characteristic living actOfLife"
  using assms by blast

lemma a_classification_of_rational_lives_does_not_divide_every_instance_of_living:
  fixes alive rational active contemplative :: "'s \<Rightarrow> bool"
    and plant :: "'s"
  assumes "alive plant \<and> \<not> rational plant"
    "\<forall> s. active s \<longrightarrow> rational s"
    "\<forall> s. contemplative s \<longrightarrow> rational s"
  shows "alive plant \<and> \<not> (\<forall> s. alive s \<longrightarrow> active s \<or> contemplative s)"
  using assms by blast

lemma rest_from_external_movement_can_coexist_with_an_act_of_intellect:
  fixes thinking outwardChange vitalAct :: "'e \<Rightarrow> bool"
    and contemplation :: "'e"
  assumes "thinking contemplation \<and> \<not> outwardChange contemplation"
    "\<forall> e. thinking e \<longrightarrow> vitalAct e"
  shows "\<exists> e. vitalAct e \<and> \<not> outwardChange e"
  using assms by blast

lemma gregorys_two_names_of_life_leave_room_for_the_activities_an_individual_also_pursues:
  fixes chiefly alsoDoes named :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person :: "'p"
    and contemplation work :: "'a"
  assumes "chiefly person contemplation"
    "alsoDoes person work"
    "\<forall> p a. chiefly p a \<longrightarrow> named p a"
  shows "named person contemplation \<and> alsoDoes person work"
  by (rule a_dominant_end_can_name_a_life_amid_other_activities[where chieflyPursues=chiefly and sometimesPursues=alsoDoes and receivesNameFrom=named and person=person and contemplation=contemplation and action=work, OF assms])

lemma the_form_which_gives_a_thing_life_can_also_ground_its_characteristic_work:
  fixes givesBeing :: "'f \<Rightarrow> 's \<Rightarrow> bool"
    and groundsPower :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and exercises :: "'s \<Rightarrow> 'p \<Rightarrow> 'a \<Rightarrow> bool"
    and characteristic :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and soul :: "'f"
    and living :: "'s"
    and power :: "'p"
    and actOfLife :: "'a"
  assumes "givesBeing soul living"
    "groundsPower soul power"
    "exercises living power actOfLife"
    "\<forall> f s p a. givesBeing f s \<longrightarrow> groundsPower f p \<longrightarrow> exercises s p a \<longrightarrow> characteristic s a"
  shows "\<exists> p. groundsPower soul p \<and> exercises living p actOfLife \<and> characteristic living actOfLife"
  by (rule an_operation_can_reveal_a_living_subject_through_a_power_that_derives_from_the_subjects_form[where givesBeing=givesBeing and groundsPower=groundsPower and exercises=exercises and characteristic=characteristic and soul=soul and living=living and power=power and actOfLife=actOfLife, OF assms])

lemma vegetative_life_is_outside_the_restricted_division_by_the_human_intellects_ends:
  fixes alive rational active contemplative :: "'s \<Rightarrow> bool"
    and plant :: "'s"
  assumes "alive plant \<and> \<not> rational plant"
    "\<forall> s. active s \<longrightarrow> rational s"
    "\<forall> s. contemplative s \<longrightarrow> rational s"
  shows "alive plant \<and> \<not> (\<forall> s. alive s \<longrightarrow> active s \<or> contemplative s)"
  by (rule a_classification_of_rational_lives_does_not_divide_every_instance_of_living[where alive=alive and rational=rational and active=active and contemplative=contemplative and plant=plant, OF assms])

lemma intellectual_operation_gives_a_sense_to_motion_while_the_body_is_at_rest:
  fixes thinking outwardChange vitalAct :: "'e \<Rightarrow> bool"
    and contemplation :: "'e"
  assumes "thinking contemplation \<and> \<not> outwardChange contemplation"
    "\<forall> e. thinking e \<longrightarrow> vitalAct e"
  shows "\<exists> e. vitalAct e \<and> \<not> outwardChange e"
  by (rule rest_from_external_movement_can_coexist_with_an_act_of_intellect[where thinking=thinking and outwardChange=outwardChange and vitalAct=vitalAct and contemplation=contemplation, OF assms])

lemma the_life_aimed_solely_at_bodily_pleasure_can_fall_outside_the_division_of_characteristically_rational_ends:
  fixes pursuesPleasure properRationalEnd countsActive countsContemplative :: "'l \<Rightarrow> bool"
    and pleasureLife :: "'l"
  assumes "pursuesPleasure pleasureLife \<and> \<not> properRationalEnd pleasureLife"
    "\<forall> x. countsActive x \<longrightarrow> properRationalEnd x"
    "\<forall> x. countsContemplative x \<longrightarrow> properRationalEnd x"
  shows "pursuesPleasure pleasureLife \<and> \<not> countsActive pleasureLife \<and> \<not> countsContemplative pleasureLife"
  using assms by blast

lemma a_mixed_week_can_contain_both_kinds_of_operation_without_a_third_kind_of_rational_end:
 "(\<exists>t. alternating_end t=KnowingTruth) \<and> (\<exists>t. alternating_end t=DirectingWork) \<and> (\<forall>t. alternating_end t=KnowingTruth \<or> alternating_end t=DirectingWork)"
 by (metis alternating_end.simps bool.exhaust)

lemma different_professions_can_serve_one_practical_end_while_another_work_is_ordered_to_knowing:
  fixes aim :: "'a \<Rightarrow> 'e"
    and one another study :: "'a"
  assumes "one \<noteq> another"
    "aim one = aim another"
    "aim study \<noteq> aim one"
  shows "(\<exists> a b. a \<noteq> b \<and> aim a = aim b) \<and> aim study \<noteq> aim another"
  using assms by metis

lemma the_pairs_leah_and_rachel_and_martha_and_mary_can_illustrate_two_ends_but_exhaustiveness_requires_a_further_premise:
  fixes endOf :: "'p \<Rightarrow> 'e"
    and truth work :: "'e \<Rightarrow> bool"
    and contemplative active :: "'p \<Rightarrow> bool"
  assumes "\<forall> e. truth e \<or> work e"
    "\<forall> p. truth (endOf p) \<longrightarrow> contemplative p"
    "\<forall> p. work (endOf p) \<longrightarrow> active p"
  shows "\<forall> p. contemplative p \<or> active p"
  by (rule classifying_the_end_of_intellect_suffices_to_classify_its_principal_life[where endOfLife=endOf and truthAction=truth and outwardWork=work and contemplative=contemplative and active=active, OF assms])

lemma excluding_pleasure_as_the_ultimate_end_does_not_exclude_the_pleasure_accompanying_human_acts:
  fixes pursuesPleasure properRationalEnd countsActive countsContemplative :: "'l \<Rightarrow> bool"
    and pleasureLife :: "'l"
  assumes "pursuesPleasure pleasureLife \<and> \<not> properRationalEnd pleasureLife"
    "\<forall> x. countsActive x \<longrightarrow> properRationalEnd x"
    "\<forall> x. countsContemplative x \<longrightarrow> properRationalEnd x"
  shows "pursuesPleasure pleasureLife \<and> \<not> countsActive pleasureLife \<and> \<not> countsContemplative pleasureLife"
  by (rule the_life_aimed_solely_at_bodily_pleasure_can_fall_outside_the_division_of_characteristically_rational_ends[where pursuesPleasure=pursuesPleasure and properRationalEnd=properRationalEnd and countsActive=countsActive and countsContemplative=countsContemplative and pleasureLife=pleasureLife, OF assms])

lemma both_constituents_of_augustines_composite_can_be_present_without_an_additional_end_for_either_act:
 "\<forall>t. alternating_end t=KnowingTruth \<or> alternating_end t=DirectingWork"
 by (rule conjunct2[OF conjunct2[OF a_mixed_week_can_contain_both_kinds_of_operation_without_a_third_kind_of_rational_end]])

lemma rational_care_for_present_needs_can_give_distinct_exterior_tasks_a_single_principal_end:
  fixes aim :: "'a \<Rightarrow> 'e"
    and one another study :: "'a"
  assumes "one \<noteq> another"
    "aim one = aim another"
    "aim study \<noteq> aim one"
  shows "(\<exists> a b. a \<noteq> b \<and> aim a = aim b) \<and> aim study \<noteq> aim another"
  by (rule different_professions_can_serve_one_practical_end_while_another_work_is_ordered_to_knowing[where aim=aim and one=one and another=another and study=study, OF assms])

end
