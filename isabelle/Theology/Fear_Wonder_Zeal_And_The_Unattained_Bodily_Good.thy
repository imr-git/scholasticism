theory Fear_Wonder_Zeal_And_The_Unattained_Bodily_Good
  imports Lombard_Faith_In_The_Mediator_And_Hope_Arguments Passibility_Bodily_Pain_And_Sorrow
begin

lemma proverbs_excludes_sensory_fear_in_the_just_only_if_every_such_fear_counts_as_terror:
  fixes christ :: "'p"
    and just afraid terrified :: "'p \<Rightarrow> bool"
  assumes "just christ"
    "\<forall> p. just p \<longrightarrow> \<not> terrified p"
    "\<forall> p. afraid p \<longrightarrow> terrified p"
  shows "\<not> afraid christ"
  using assms by blast

lemma the_beginning_of_fear_can_occur_without_the_terror_that_turns_a_person_away_from_rational_good:
  fixes christ :: "'p"
    and beginsFear abandonsGood terrified :: "'p \<Rightarrow> bool"
  assumes "beginsFear christ"
    "\<not> abandonsGood christ"
    "\<forall> p. terrified p \<longrightarrow> abandonsGood p"
  shows "(beginsFear christ \<and> \<not> terrified christ) \<and> \<not> (\<forall> p. beginsFear p \<longrightarrow> terrified p)"
  using assms by blast

lemma delivering_the_martyrs_from_fear_rules_out_the_teachers_fear_if_his_exhortation_requires_his_own_complete_absence_of_fear:
  fixes christ apostle :: "'p"
    and removesFear :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and scaredOfDeath :: "'p \<Rightarrow> bool"
  assumes "removesFear christ apostle"
    "\<forall> p q. removesFear p q \<longrightarrow> \<not> scaredOfDeath p"
  shows "\<not> scaredOfDeath christ"
  using assms by blast

lemma freely_assumed_fear_can_manifest_true_humanity_without_a_compulsion_to_fear:
  fixes movement :: "'m"
    and freelyAssumed fear compelled manifests :: "'m \<Rightarrow> bool"
  assumes "freelyAssumed movement \<and> fear movement"
    "\<forall> m. freelyAssumed m \<longrightarrow> \<not> compelled m"
    "\<forall> m. freelyAssumed m \<longrightarrow> fear m \<longrightarrow> manifests m"
  shows "(fear movement \<and> manifests movement) \<and> \<not> compelled movement"
  using assms by blast

lemma a_divine_power_to_avoid_an_evil_excludes_natural_fear_only_if_avoidability_is_unqualified_across_powers:
  fixes feared avoidable :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. avoidable e"
    "\<forall> e. feared e \<longrightarrow> \<not> avoidable e"
  shows "\<forall> e. \<not> feared e"
  using assms by blast

lemma what_divine_power_can_prevent_can_remain_difficult_to_avoid_for_the_flesh:
  fixes passion :: "'e"
    and preventableByGod hardForFlesh naturallyFearful :: "'e \<Rightarrow> bool"
  assumes "preventableByGod passion"
    "hardForFlesh passion"
    "\<forall> e. hardForFlesh e \<longrightarrow> naturallyFearful e"
  shows "(preventableByGod passion \<and> naturallyFearful passion) \<and> \<not> (\<forall> e. preventableByGod e \<longrightarrow> \<not> naturallyFearful e)"
  using assms by blast

lemma marks_beginning_to_fear_attests_a_genuine_initial_affect_without_settling_whether_it_rules_reason:
  fixes garden :: "'m"
    and beginsFear fear :: "'m \<Rightarrow> bool"
  assumes "beginsFear garden"
    "\<forall> m. beginsFear m \<longrightarrow> fear m"
  shows "\<exists> m. beginsFear m \<and> fear m"
  using assms by blast

lemma wonder_is_excluded_by_absence_of_ignorance_if_every_wonder_arises_from_an_unknown_cause:
  fixes wonder unknownCause :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. wonder e \<longrightarrow> unknownCause e"
    "\<forall> e. \<not> unknownCause e"
  shows "\<not> (\<exists> e. wonder e)"
  using assms by blast

lemma magnanimity_excludes_all_wonder_if_every_instance_is_the_overpowering_kind_attributed_to_a_great_imagination:
  fixes christ :: "'p"
    and magnanimous wonders overawed :: "'p \<Rightarrow> bool"
  assumes "magnanimous christ"
    "\<forall> p. magnanimous p \<longrightarrow> \<not> overawed p"
    "\<forall> p. wonders p \<longrightarrow> overawed p"
  shows "\<not> wonders christ"
  using assms by blast

lemma the_power_to_make_great_things_excludes_wonder_if_what_one_can_make_cannot_be_wonderful_to_one_in_any_mode:
  fixes great canMake wondersAt :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. great x \<longrightarrow> canMake x"
    "\<forall> x. canMake x \<longrightarrow> \<not> wondersAt x"
  shows "\<forall> x. great x \<longrightarrow> \<not> wondersAt x"
  using assms by blast

lemma a_divine_ability_to_make_an_object_need_not_remove_its_novelty_for_human_experience:
  fixes encounter :: "'o"
    and canMake experienceNew humanWonder :: "'o \<Rightarrow> bool"
  assumes "canMake encounter"
    "experienceNew encounter"
    "\<forall> x. experienceNew x \<longrightarrow> humanWonder x"
  shows "(canMake encounter \<and> humanWonder encounter) \<and> \<not> (\<forall> x. canMake x \<longrightarrow> \<not> humanWonder x)"
  using assms by blast

lemma matthews_report_identifies_the_centurions_speech_as_an_occasion_of_wonder:
  fixes confession :: "'o"
    and heard marveled :: "'o \<Rightarrow> bool"
  assumes "heard confession \<and> marveled confession"
  shows "\<exists> x. heard x \<and> marveled x"
  using assms by blast

lemma james_excludes_every_anger_from_christ_if_all_anger_is_opposed_to_the_justice_attributed_to_him:
  fixes inChrist anger orderedToJustice :: "'m \<Rightarrow> bool"
  assumes "\<forall> m. inChrist m \<longrightarrow> orderedToJustice m"
    "\<forall> m. anger m \<longrightarrow> \<not> orderedToJustice m"
  shows "\<forall> m. inChrist m \<longrightarrow> \<not> anger m"
  using assms by blast

lemma anger_following_reason_can_be_an_instrument_of_justice_without_being_its_principal_agent:
  fixes zeal :: "'m"
    and followsReason instrumental :: "'m \<Rightarrow> bool"
    and principallyAnger :: "'m \<Rightarrow> bool"
  assumes "followsReason zeal"
    "\<forall> m. followsReason m \<longrightarrow> instrumental m"
    "\<forall> m. instrumental m \<longrightarrow> \<not> principallyAnger m"
  shows "instrumental zeal \<and> \<not> principallyAnger zeal"
  using assms by blast

lemma perfect_meekness_excludes_every_anger_if_all_anger_is_contrary_to_meekness:
  fixes christ :: "'p"
    and meek angry :: "'p \<Rightarrow> bool"
  assumes "meek christ"
    "\<forall> p. angry p \<longrightarrow> \<not> meek p"
  shows "\<not> angry christ"
  using assms by blast

lemma gregorys_two_effects_on_the_minds_eye_would_exclude_both_kinds_of_anger_if_both_effects_were_unavoidable:
  fixes particular :: "'m"
    and vicious zealous blinded distracted :: "'m \<Rightarrow> bool"
  assumes "\<forall> m. vicious m \<longrightarrow> blinded m"
    "\<forall> m. zealous m \<longrightarrow> distracted m"
    "\<not> blinded particular \<and> \<not> distracted particular"
  shows "\<not> (vicious particular \<or> zealous particular)"
  using assms by blast

lemma the_ordinary_interference_of_intense_anger_with_contemplation_is_not_required_when_distinct_powers_exercise_their_acts_freely:
  fixes occasion :: "'t"
    and zealous contemplation impeded :: "'t \<Rightarrow> bool"
  assumes "zealous occasion"
    "contemplation occasion"
    "\<forall> t. contemplation t \<longrightarrow> \<not> impeded t"
  shows "(zealous occasion \<and> \<not> impeded occasion) \<and> \<not> (\<forall> t. zealous t \<longrightarrow> impeded t)"
  using assms by blast

lemma john_applies_the_psalms_zeal_for_the_house_to_christ_and_its_classification_supplies_an_instance_of_anger:
  fixes christ :: "'p"
    and houseZeal justAnger :: "'p \<Rightarrow> bool"
  assumes "houseZeal christ"
    "\<forall> p. houseZeal p \<longrightarrow> justAnger p"
  shows "\<exists> p. houseZeal p \<and> justAnger p"
  using assms by blast

lemma being_on_the_way_to_an_end_excludes_rest_at_that_end_in_one_and_the_same_respect:
  fixes good :: "'g"
    and tends rests :: "'g \<Rightarrow> bool"
    and wayfarer comprehensor :: "bool"
  assumes "wayfarer \<longrightarrow> tends good"
    "comprehensor \<longrightarrow> rests good"
    "\<forall> g. tends g \<longrightarrow> \<not> rests g"
  shows "\<not> (wayfarer \<and> comprehensor)"
  using assms by blast

lemma enjoyment_in_the_mind_would_exclude_every_remaining_way_if_no_bodily_good_were_relevant_to_complete_beatitude:
  fixes possessesFruition lackingBodilyGlory wayfarer :: "bool"
  assumes "possessesFruition"
    "lackingBodilyGlory"
    "possessesFruition \<longrightarrow> lackingBodilyGlory \<longrightarrow> \<not> wayfarer"
  shows "\<not> wayfarer"
  using assms by blast

lemma an_expected_bodily_good_can_complete_beatitude_secondarily_while_the_principal_good_is_already_enjoyed:
  fixes christ :: "'p"
    and fruition resurrection :: "'g"
    and possesses expects :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and seesClearly faithVirtue hopeVirtue :: "'p \<Rightarrow> bool"
    and primary secondary :: "'g \<Rightarrow> bool"
  assumes "seesClearly christ"
    "expects christ resurrection"
    "possesses christ fruition"
    "\<not> possesses christ resurrection"
    "\<forall> p. faithVirtue p \<longrightarrow> \<not> seesClearly p"
    "\<forall> p. hopeVirtue p \<longrightarrow> \<not> possesses p fruition"
    "primary fruition"
    "secondary resurrection"
  shows "(primary fruition \<and> possesses christ fruition) \<and> (secondary resurrection \<and> expects christ resurrection) \<and> fruition \<noteq> resurrection \<and> \<not> hopeVirtue christ"
proof -
  note stages = present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds[where christ=christ and fruition=fruition and resurrection=resurrection and possesses=possesses and expects=expects and seesClearly=seesClearly and faithVirtue=faithVirtue and hopeVirtue=hopeVirtue, OF assms(1,2,3,4,5,6)]
  from stages assms(3,7,8) show ?thesis by blast
qed

lemma the_comparison_with_departed_saints_requires_enjoyment_and_mortality_to_exhaust_the_relevant_comparison:
  fixes christ saint :: "'p"
    and enjoys mortalBody wayfarer :: "'p \<Rightarrow> bool"
  assumes "enjoys saint \<and> mortalBody saint \<and> \<not> wayfarer saint"
    "enjoys christ \<and> mortalBody christ"
    "\<forall> p q. enjoys p \<longrightarrow> enjoys q \<longrightarrow> mortalBody p \<longrightarrow> mortalBody q \<longrightarrow> \<not> wayfarer p \<longrightarrow> \<not> wayfarer q"
  shows "\<not> wayfarer christ"
  using assms by blast

lemma active_passibility_in_christs_earthly_life_marks_a_difference_from_the_departed_saints:
  fixes christ saint :: "'p"
    and enjoys passible bodilyAction tends :: "'p \<Rightarrow> bool"
  assumes "enjoys christ \<and> enjoys saint"
    "passible christ \<and> bodilyAction christ"
    "\<not> passible saint \<and> \<not> bodilyAction saint"
    "\<forall> p. passible p \<longrightarrow> bodilyAction p \<longrightarrow> tends p"
  shows "(enjoys christ \<and> enjoys saint \<and> tends christ) \<and> (\<not> passible saint \<and> \<not> bodilyAction saint) \<and> christ \<noteq> saint"
  using assms by blast

lemma jeremiahs_image_of_the_sojourner_supplies_the_wayfarer_predication_on_its_christological_reading:
  fixes christ :: "'p"
    and addressed sojourner wayfarer :: "'p \<Rightarrow> bool"
  assumes "addressed christ"
    "\<forall> p. addressed p \<longrightarrow> sojourner p"
    "\<forall> p. sojourner p \<longrightarrow> wayfarer p"
  shows "sojourner christ \<and> wayfarer christ"
  using assms by blast

end
