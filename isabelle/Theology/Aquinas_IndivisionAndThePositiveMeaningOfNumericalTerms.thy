theory Aquinas_IndivisionAndThePositiveMeaningOfNumericalTerms
  imports Aquinas_OpposedOriginsAndTheCommonActOfSpiration
begin

lemma repeating_the_unit_would_repeat_an_essential_predication_if_the_same_unit_were_used_in_both_senses:
  fixes unitAt :: "nat \<Rightarrow> 'kind"
    and essence unity :: "'kind"
  assumes "unity = essence"
    "\<forall> i. unitAt i = unity"
  shows "(\<forall> i. unitAt i = essence) \<and> (\<forall> i j. unitAt i = unitAt j)"
  using assms by simp

lemma the_argument_from_eminence_needs_positive_quantitative_content_to_be_a_transferable_perfection:
  fixes quantitativeContent :: "'kind"
    and creaturely transferable positivelyInGod :: "'kind \<Rightarrow> bool"
  assumes "creaturely quantitativeContent"
    "\<forall> x. creaturely x \<longrightarrow> transferable x"
    "\<forall> x. transferable x \<longrightarrow> positivelyInGod x"
  shows "transferable quantitativeContent \<and> positivelyInGod quantitativeContent"
  using assms by auto

lemma making_each_of_one_and_many_prior_to_the_other_conflicts_with_any_strict_order_of_explanation:
  fixes one many :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p q. prior p q \<longrightarrow> \<not> prior q p"
  shows "\<not> (prior one many \<and> prior many one)"
  using assms by auto

lemma hilarys_reading_of_the_creative_plural_excludes_solitude_and_an_alien_kind_of_collaborator:
  fixes speaker partner :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and invites image :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "invites speaker partner"
    "\<forall> p q. invites p q \<longrightarrow> p \<noteq> q"
    "image speaker partner"
    "\<forall> p q. image p q \<longrightarrow> nature p = nature q"
  shows "(\<exists> p. invites speaker p \<and> speaker \<noteq> p \<and> nature speaker = nature p) \<and> \<not> (\<forall> p q. invites p q \<longrightarrow> p = q)"
  using the_plural_utterance_and_the_shared_image_exclude_both_a_solitary_speaker_and_an_alien_partner[where speaker=speaker and partner=partner and nature=nature and invites=invites and joinsInOurImage=image, OF assms] assms(1) by blast

lemma ambroses_unity_of_power_and_lombards_exclusion_of_multiple_gods_require_no_quantitative_measure:
  fixes god :: "'kind"
    and divine quantitative :: "'kind \<Rightarrow> bool"
  assumes "divine god"
    "\<forall> p. divine p \<longrightarrow> p = god"
    "\<not> quantitative god"
  shows "\<not> (\<exists> x y. divine x \<and> divine y \<and> x \<noteq> y) \<and> (\<exists> x. divine x \<and> \<not> quantitative x)"
  by (rule singular_predication_of_deity_excludes_another_god_without_a_measure_of_size[where god=god and divine=divine and quantitative=quantitative, OF assms])

lemma the_indivision_of_an_immaterial_subject_does_not_make_it_a_unit_of_discrete_quantity:
  fixes immaterial :: "'kind"
    and one numerical quantitative :: "'kind \<Rightarrow> bool"
  assumes "one immaterial"
    "\<not> quantitative immaterial"
    "\<forall> p. numerical p \<longrightarrow> quantitative p"
  shows "\<not> numerical immaterial \<and> \<not> (\<forall> p. one p \<longleftrightarrow> numerical p)"
  using a_beginning_of_number_and_a_transcendental_condition_need_not_have_the_same_extension[where immaterial=immaterial and one=one and numerical=numerical and quantitative=quantitative, OF conjI[OF assms(1,2)] assms(3)] assms(2,3) by blast

lemma lombards_exclusion_of_an_additional_god_is_equivalent_to_uniqueness_once_the_bearer_is_given:
  fixes god :: "'kind"
    and divine quantitative :: "'kind \<Rightarrow> bool"
  assumes "divine god"
    "\<not> quantitative god"
    "\<not> (\<exists> p q. divine p \<and> divine q \<and> p \<noteq> q)"
  shows "(\<forall> p. divine p \<longleftrightarrow> p = god) \<and> (\<exists> p. divine p \<and> \<not> quantitative p)"
  proof -
  note h = one_god_preserves_the_bearer_and_excludes_a_second_without_adding_a_quantity[where god=god and divine=divine and quantitative=quantitative, OF assms(1,2)]
  have unique: "\<forall> p. divine p \<longrightarrow> p = god" using h assms(3) by blast
  show ?thesis using unique h assms(1) by blast
qed

lemma a_plural_transcendental_predication_signifies_distinct_real_bearers_with_indivision_in_each:
  fixes father son :: "'kind"
    and personal divided :: "'kind \<Rightarrow> bool"
  assumes "personal father"
    "personal son"
    "father \<noteq> son"
    "\<forall> p. personal p \<longrightarrow> \<not> divided p"
  shows "(\<exists> p q. p \<noteq> q \<and> \<not> divided p \<and> \<not> divided q) \<and> (\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q)"
  using numerical_plurality_of_undivided_subjects[where a=father and b=son and personal=personal and divided=divided, OF assms] assms(1-3) by blast

lemma the_same_transcendental_condition_can_qualify_an_essence_or_a_personal_relation:
  fixes essence relation :: "'kind"
    and being undivided :: "'kind \<Rightarrow> bool"
  assumes "being essence \<and> being relation"
    "\<forall> p. being p \<longrightarrow> undivided p"
  shows "((being essence \<and> undivided essence) \<longleftrightarrow> being essence) \<and> ((being relation \<and> undivided relation) \<longleftrightarrow> being relation) \<and> (undivided essence \<and> undivided relation)"
  using adding_the_condition_of_indivision_can_change_a_description_without_adding_another_thing[where existsHere=being and undivided=undivided, OF assms(2)] assms by blast

lemma the_presence_of_a_quantitative_accident_in_one_created_plurality_does_not_make_it_necessary_for_every_plurality:
  fixes aggregate persons :: "'kind"
    and many quantitative undividedMembers :: "'kind \<Rightarrow> bool"
  assumes "many aggregate \<and> quantitative aggregate"
    "many persons \<and> undividedMembers persons \<and> \<not> quantitative persons"
  shows "(\<exists> x. many x \<and> quantitative x) \<and> (\<exists> x. many x \<and> undividedMembers x \<and> \<not> quantitative x) \<and> \<not> (\<forall> x. many x \<longrightarrow> quantitative x)"
  using assms by auto

lemma division_before_unity_and_the_indivision_of_each_before_multitude_break_the_proposed_circle:
  fixes being division unity multitude :: "nat"
  assumes "being < division"
    "division < unity"
    "unity < multitude"
  shows "division < multitude \<and> \<not> (multitude < division) \<and> \<not> (unity < division)"
  using division_can_precede_unity_while_the_apprehension_of_a_multitude_follows_unity[where being=being and division=division and unity=unity and collection=multitude, OF assms] assms by arith

lemma excluding_blackness_does_not_exhaust_the_meaning_of_white:
  fixes red :: "'kind"
    and white black :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. white x \<longrightarrow> \<not> black x"
    "\<not> white red \<and> \<not> black red"
  shows "(\<forall> x. white x \<longrightarrow> \<not> black x) \<and> \<not> (\<forall> x. white x \<longleftrightarrow> \<not> black x)"
  using assms by auto

end
