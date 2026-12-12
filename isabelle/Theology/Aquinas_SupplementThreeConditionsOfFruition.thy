theory Aquinas_SupplementThreeConditionsOfFruition
  imports Aquinas_SupplementWhoReceivesBridalGifts
begin

datatype endowment_list95 = First95 | Second95 | Third95
datatype endowment_office95 = Knowledge95 | Affection95 | Presence95
datatype endowment_word95 = Vision95 | Love95 | Fruition95 | Possession95 | Delight95

fun word_for_endowment95 :: "endowment_list95 \<Rightarrow> endowment_office95 \<Rightarrow> endowment_word95" where
  "word_for_endowment95 l Knowledge95 = Vision95"
| "word_for_endowment95 First95 Affection95 = Love95"
| "word_for_endowment95 First95 Presence95 = Fruition95"
| "word_for_endowment95 Second95 Affection95 = Fruition95"
| "word_for_endowment95 Second95 Presence95 = Possession95"
| "word_for_endowment95 Third95 Affection95 = Delight95"
| "word_for_endowment95 Third95 Presence95 = Possession95"

lemma assigning_a_distinct_gift_to_each_faculty_would_require_another_item_for_memory_if_the_list_supplies_none:
  fixes memory :: "'kind"
    and served faculty :: "'kind \<Rightarrow> bool"
  assumes "faculty memory"
    "\<not> served memory"
  shows "\<not> (\<forall> k. faculty k \<longrightarrow> served k)"
  using assms by auto

lemma assigning_the_affective_reading_of_fruition_to_charity_would_leave_the_successor_of_hope_unaccounted_for:
  fixes hope :: "'kind"
    and needsSuccessor covered :: "'kind \<Rightarrow> bool"
  assumes "needsSuccessor hope"
    "\<not> covered hope"
  shows "\<not> (\<forall> k. needsSuccessor k \<longrightarrow> covered k)"
  using assms by auto

lemma requiring_love_for_fruition_does_not_by_itself_identify_their_ranges:
  fixes hopedFor :: "'kind"
    and loved enjoyed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. enjoyed k \<longrightarrow> loved k"
    "loved hopedFor \<and> \<not> enjoyed hopedFor"
  shows "(\<forall> k. enjoyed k \<longrightarrow> loved k) \<and> \<not> (\<forall> k. loved k \<longrightarrow> enjoyed k)"
  using assms by auto

lemma pauls_exhortation_requires_a_fourth_function_only_if_apprehension_is_absent_from_the_existing_three:
  fixes takingHold :: "'kind"
    and necessary included :: "'kind \<Rightarrow> bool"
  assumes "necessary takingHold"
    "\<not> included takingHold"
  shows "\<exists> k. necessary k \<and> \<not> included k"
  using assms by auto

lemma anselms_seven_goods_expand_the_list_only_if_every_good_associated_with_beatitude_is_a_disposition_toward_its_act:
  fixes friendship honor :: "'kind"
    and good endowment :: "'kind \<Rightarrow> bool"
  assumes "good friendship \<and> good honor"
    "\<forall> k. good k \<longrightarrow> endowment k"
  shows "endowment friendship \<and> endowment honor"
  using assms by auto

lemma augustines_inclusion_of_praise_yields_an_additional_endowment_only_if_every_activity_in_glory_is_a_disposition:
  fixes praise :: "'kind"
    and inGlory disposition :: "'kind \<Rightarrow> bool"
  assumes "inGlory praise"
    "\<forall> k. inGlory k \<longrightarrow> disposition k"
  shows "disposition praise"
  using assms by auto

lemma boethiuss_five_conditions_count_as_endowments_only_with_a_rule_identifying_conditions_with_dispositions:
  fixes security renown :: "'kind"
    and condition disposition :: "'kind \<Rightarrow> bool"
  assumes "condition security \<and> condition renown"
    "\<forall> k. condition k \<longrightarrow> disposition k"
  shows "disposition security \<and> disposition renown"
  using assms by auto

lemma each_of_the_three_lists_names_three_distinct_offices_although_fruition_changes_its_office_between_lists:
  shows "(\<forall>l. inj (word_for_endowment95 l)) \<and> word_for_endowment95 First95 Presence95 = word_for_endowment95 Second95 Affection95"
  proof
  show "\<forall>l. inj (word_for_endowment95 l)" proof (intro allI injI)
    fix l x y
    assume eq: "word_for_endowment95 l x = word_for_endowment95 l y"
    show "x = y" using eq by (cases l; cases x; cases y; simp)
  qed
  show "word_for_endowment95 First95 Presence95 = word_for_endowment95 Second95 Affection95" by simp
qed

lemma a_delightful_vision_has_one_condition_on_the_act_and_two_on_its_object:
  fixes actDelight objectDelight knownByHabit loved present :: "bool"
  assumes "actDelight \<longrightarrow> knownByHabit"
    "objectDelight \<longrightarrow> loved"
    "objectDelight \<longrightarrow> present"
    "actDelight \<and> objectDelight"
  shows "knownByHabit \<and> loved \<and> present"
  using assms by auto

lemma one_actual_operation_of_retained_understanding_can_explain_one_gift_for_memory_and_intellect:
  fixes memory intellect :: "'kind"
    and actOf giftFor :: "'kind \<Rightarrow> 'kind"
  assumes "actOf memory = actOf intellect"
  shows "giftFor (actOf memory) = giftFor (actOf intellect)"
  using assms by auto

lemma presence_of_the_object_replaces_hope_in_its_character_as_a_good_still_absent:
  fixes god :: "'kind"
    and held hoped loved :: "'kind \<Rightarrow> bool"
  assumes "held god \<and> loved god"
    "\<forall> k. hoped k \<longrightarrow> \<not> held k"
  shows "loved god \<and> \<not> hoped god"
  using assms by auto

lemma the_removal_of_an_obstacle_gives_a_third_condition_without_a_third_distinct_positive_habit:
  fixes earlier later :: "'kind"
    and prepared absentObstacle :: "'kind \<Rightarrow> bool"
  assumes "prepared earlier \<and> prepared later"
    "\<not> absentObstacle earlier \<and> absentObstacle later"
  shows "\<not> (\<forall> k. prepared k \<longrightarrow> absentObstacle k) \<and> (\<exists> k. prepared k \<and> absentObstacle k)"
  using assms by auto

lemma the_first_lists_fruition_already_names_the_office_called_possession_in_the_second_list:
  shows "word_for_endowment95 First95 Presence95 = Fruition95 \<and> word_for_endowment95 Second95 Presence95 = Possession95 \<and> word_for_endowment95 First95 Presence95 = word_for_endowment95 Second95 Affection95"
  using each_of_the_three_lists_names_three_distinct_offices_although_fruition_changes_its_office_between_lists by simp

lemma dividing_companionship_authority_and_self_related_goods_does_not_make_them_all_immediate_principles_of_vision:
  fixes friendship honor :: "'kind"
    and accompanies immediate :: "'kind \<Rightarrow> bool"
  assumes "accompanies friendship"
    "accompanies honor \<and> \<not> immediate honor"
  shows "(\<exists> k. accompanies k) \<and> \<not> (\<forall> k. accompanies k \<longrightarrow> immediate k)"
  using assms by auto

lemma an_effect_of_beatific_union_does_not_serve_as_its_antecedent_disposition_in_the_same_order:
  fixes union praise :: "'kind"
    and grounds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "grounds union praise"
    "\<forall> x y. grounds x y \<longrightarrow> \<not> grounds y x"
  shows "\<not> grounds praise union"
  using assms by blast

lemma a_condition_characterizing_complete_happiness_need_not_be_a_disposition_producing_its_act:
  fixes reverence :: "'kind"
    and marksFulfillment prepares :: "'kind \<Rightarrow> bool"
  assumes "marksFulfillment reverence \<and> \<not> prepares reverence"
  shows "\<not> (\<forall> k. marksFulfillment k \<longrightarrow> prepares k)"
  using assms by auto

end
