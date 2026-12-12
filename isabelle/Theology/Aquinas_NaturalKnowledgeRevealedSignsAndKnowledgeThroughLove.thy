theory Aquinas_NaturalKnowledgeRevealedSignsAndKnowledgeThroughLove
  imports Aquinas_FrequencyIndividualsAndOrdersInTheAngelicFall
begin

lemma denying_all_recognition_of_truth_from_misery_requires_self_knowledge_to_confer_happiness_on_the_knower:
  fixes selfObject :: "'kind"
    and known :: "'kind \<Rightarrow> bool"
    and happy :: "bool"
  assumes "\<forall> f. known f \<longrightarrow> known selfObject"
    "known selfObject \<longrightarrow> happy"
    "\<not> happy"
  shows "\<not> known selfObject \<and> \<not> (\<exists> f. known f)"
  using assms by blast

lemma universal_ignorance_would_follow_only_if_knowledge_of_any_truth_required_the_pure_hearts_vision_of_the_most_manifest_object:
  fixes god :: "'kind"
    and known :: "'kind \<Rightarrow> bool"
    and seesGod pure :: "bool"
  assumes "\<forall> x. known x \<longrightarrow> known god"
    "known god \<longrightarrow> seesGod"
    "seesGod \<longrightarrow> pure"
    "\<not> pure"
  shows "\<not> seesGod \<and> (\<forall> x. \<not> known x)"
  using assms by blast

lemma excluding_morning_and_evening_rules_out_knowledge_of_creatures_only_under_an_exhaustive_twofold_classification:
  fixes known morning evening seesInWord praises :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. known x \<longrightarrow> morning x \<or> evening x"
    "\<forall> x. morning x \<longrightarrow> seesInWord x"
    "\<forall> x. evening x \<longrightarrow> praises x"
    "\<forall> x. \<not> seesInWord x \<and> \<not> praises x"
  shows "\<forall> x. \<not> known x"
  using assms by blast

lemma participation_in_the_crucifixion_can_exclude_a_specified_knowledge_without_excluding_other_knowledge_unless_the_loss_is_uniform:
  fixes mystery :: "'kind"
    and known :: "'kind \<Rightarrow> bool"
    and instigated :: "bool"
  assumes "known mystery \<longrightarrow> \<not> instigated"
    "instigated"
    "\<forall> x. \<not> known mystery \<longrightarrow> \<not> known x"
  shows "\<not> known mystery \<and> (\<forall> x. \<not> known x)"
  using assms by blast

lemma a_threefold_exclusion_of_nature_teaching_and_experience_depends_on_equating_intellectual_light_with_grace_and_experience_with_sensation:
  fixes knows natural taught experienced :: "'kind \<Rightarrow> bool"
    and light concord senses :: "bool"
  assumes "\<forall> x. knows x \<longrightarrow> natural x \<or> taught x \<or> experienced x"
    "\<forall> x. natural x \<longrightarrow> light"
    "\<forall> x. taught x \<longrightarrow> concord"
    "\<forall> x. experienced x \<longrightarrow> senses"
    "\<not> light \<and> \<not> concord \<and> \<not> senses"
  shows "\<forall> x. \<not> knows x"
  using assms by blast

lemma a_retained_natural_intellectual_gift_gives_an_instance_of_truth_even_when_the_will_no_longer_attends_to_its_good:
  fixes fallen :: "'person"
    and gift fact :: "'kind"
    and received retains :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and attends :: "'person \<Rightarrow> bool"
  assumes "received fallen gift"
    "\<forall> p g. received p g \<longrightarrow> retains p g"
    "\<forall> p. retains p gift \<longrightarrow> knows p fact"
    "\<not> attends fallen"
  shows "(\<exists> f. knows fallen f) \<and> \<not> (\<forall> p f. knows p f \<longrightarrow> attends p)"
  using assms by blast

lemma natural_intellection_restricted_speculative_revelation_and_the_loss_of_affective_wisdom_can_differ_in_one_spirit:
  fixes demon :: "'person"
    and disclosed withheld :: "'kind"
    and fallen capacity natural charity affective :: "'person \<Rightarrow> bool"
    and revealed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fallen demon"
    "\<forall> p. fallen p \<longrightarrow> capacity p"
    "\<forall> p. capacity p \<longrightarrow> natural p"
    "\<forall> p. fallen p \<longrightarrow> \<not> charity p"
    "\<forall> p. affective p \<longrightarrow> charity p"
    "revealed demon disclosed \<and> \<not> revealed demon withheld"
  shows "(natural demon \<and> \<not> affective demon) \<and> (\<exists> f. revealed demon f) \<and> \<not> (\<forall> f. revealed demon f)"
  using loss_of_charity_and_retention_of_natural_science[where fallen=fallen and naturalCapacity=capacity and naturalKnowledge=natural and charity=charity and affectiveVision=affective, OF assms(2,3,4,5)] assms(1,6) by blast

lemma the_loss_of_a_detachable_member_does_not_supply_a_model_for_diminishing_the_constitutive_intellect_of_a_simple_spirit:
  fixes human demon :: "'person"
    and losesPart losesPower simple :: "'person \<Rightarrow> bool"
  assumes "losesPart human \<and> losesPower human"
    "simple demon"
    "\<forall> p. simple p \<longrightarrow> \<not> losesPart p"
    "losesPower demon \<longrightarrow> losesPart demon"
  shows "(losesPower human \<and> \<not> losesPower demon) \<and> human \<noteq> demon"
  using assms by blast

lemma the_same_separate_nature_can_exceed_a_human_power_without_exceeding_the_angels_own_connatural_object:
  fixes human angel separate first :: "nat"
    and confers :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "human < separate \<and> angel = separate \<and> separate < first"
    "\<forall> p x. confers p x \<longrightarrow> p < x"
  shows "(human < separate \<and> \<not> confers angel separate) \<and> human < first"
  using assms by auto

lemma natural_purity_can_ground_knowledge_of_god_in_a_spirit_lacking_the_purity_required_for_the_vision_of_essence:
  fixes demon :: "'person"
    and god natural vision :: "'kind"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and pureNature pureGrace :: "'person \<Rightarrow> bool"
  assumes "pureNature demon"
    "\<forall> m. pureNature m \<longrightarrow> knows m god natural"
    "\<not> pureGrace demon"
    "\<forall> m. knows m god vision \<longrightarrow> pureGrace m"
  shows "(knows demon god natural \<and> \<not> knows demon god vision) \<and> natural \<noteq> vision"
  proof -
  have k: "knows demon god natural" using assms(1,2) by blast
  note h = the_same_divine_object_can_be_known_naturally_by_an_impure_person_without_granting_that_person_essential_vision[where inquirer=demon and god=god and natural=natural and vision=vision and knows=knows and pure=pureGrace, OF k assms(3,4)]
  show ?thesis using h k by blast
qed

lemma a_common_created_object_can_be_called_evening_knowledge_in_praise_and_night_knowledge_without_the_return_to_the_creator:
  fixes holy fallen :: "'person"
    and creature :: "'kind"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and praises evening night :: "'person \<Rightarrow> bool"
  assumes "knows holy creature \<and> knows fallen creature"
    "praises holy \<and> \<not> praises fallen"
    "\<forall> p. evening p \<longleftrightarrow> knows p creature \<and> praises p"
    "\<forall> p. night p \<longleftrightarrow> knows p creature \<and> \<not> praises p"
  shows "(evening holy \<and> night fallen) \<and> \<not> evening fallen \<and> \<not> (\<forall> p. knows p creature \<longrightarrow> evening p)"
  using assms by blast

lemma instigating_the_passion_excludes_joint_certainty_about_the_identity_of_the_son_and_the_effect_of_his_death:
  fixes identity effect instigated signs :: "bool"
  assumes "identity \<and> effect \<longrightarrow> \<not> instigated"
    "instigated"
    "signs"
  shows "(signs \<and> \<not> (identity \<and> effect)) \<and> (identity \<longrightarrow> \<not> effect) \<and> (effect \<longrightarrow> \<not> identity)"
  using assms by blast

lemma what_is_disclosed_in_created_signs_can_be_known_to_some_degree_without_the_equality_of_knowledge_or_fruition_of_the_word:
  fixes good fallen :: "'person"
    and degree :: "'person \<Rightarrow> nat"
    and enjoysWord :: "'person \<Rightarrow> bool"
  assumes "0 < degree fallen"
    "degree fallen < degree good"
    "enjoysWord good"
    "\<not> enjoysWord fallen"
  shows "(enjoysWord good \<and> 0 < degree good \<and> degree fallen \<noteq> degree good) \<and> \<not> (\<forall> p. 0 < degree p \<longrightarrow> enjoysWord p)"
  using assms by auto

lemma moral_disagreement_with_the_teacher_does_not_prevent_intellectual_reception_and_experience_need_not_be_a_disclosure_from_that_teacher:
  fixes holy fallen :: "'person"
    and observed reported :: "'kind"
    and experienced knows taughtByGod :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and goodWill :: "'person \<Rightarrow> bool"
    and discloses :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "experienced fallen observed"
    "\<forall> s f. experienced s f \<longrightarrow> knows s f"
    "\<not> goodWill fallen"
    "goodWill holy"
    "taughtByGod holy reported"
    "discloses holy fallen reported"
    "\<forall> h s f. taughtByGod h f \<longrightarrow> discloses h s f \<longrightarrow> knows s f"
    "\<not> discloses holy fallen observed"
  shows "(knows fallen observed \<and> knows fallen reported \<and> observed \<noteq> reported) \<and> (holy \<noteq> fallen \<and> \<not> (\<forall> f. knows fallen f \<longrightarrow> discloses holy fallen f))"
  using a_truth_known_by_experience_and_a_truth_disclosed_by_a_holy_angel_need_not_be_known_in_the_same_way[where holy=holy and fallen=fallen and observed=observed and reported=reported and experienced=experienced and knows=knows and taughtByGod=taughtByGod and goodWill=goodWill and discloses=discloses, OF assms] by blast

lemma a_preexisting_intelligible_species_can_disclose_which_contingent_event_is_now_actual_without_having_decided_between_the_possible_futures:
  fixes happens alternative :: "'kind"
    and underSpecies present recognized :: "'kind \<Rightarrow> bool"
  assumes "underSpecies happens \<and> underSpecies alternative"
    "present happens \<and> \<not> present alternative"
    "\<forall> f. underSpecies f \<longrightarrow> present f \<longrightarrow> recognized f"
  shows "recognized happens \<and> happens \<noteq> alternative \<and> \<not> (\<forall> f. underSpecies f \<longrightarrow> present f)"
  using assms by blast

end
