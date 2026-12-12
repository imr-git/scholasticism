theory Aquinas_SupplementCrownAndFruit
  imports Aquinas_SupplementThreeConditionsOfFruition
begin

lemma the_collection_of_all_goods_absorbs_the_added_crown_only_if_each_good_is_an_essential_constituent:
  fixes crown :: "'kind"
    and heavenly essential :: "'kind \<Rightarrow> bool"
  assumes "heavenly crown"
    "\<forall> k. heavenly k \<longrightarrow> essential k"
  shows "essential crown"
  using assms by auto

lemma difference_of_degree_alone_would_fail_to_distinguish_two_species_of_reward:
  fixes counsel precept :: "'kind"
    and species grade :: "'kind \<Rightarrow> nat"
  assumes "species counsel = species precept"
    "grade precept < grade counsel"
  shows "species counsel = species precept \<and> grade counsel \<noteq> grade precept"
  using assms by auto

lemma a_single_root_of_merit_yields_only_one_reward_if_no_other_respect_of_the_act_is_rewarded:
  fixes rootReward golden :: "'kind"
    and reward fromRoot :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. reward k \<longrightarrow> fromRoot k"
    "\<forall> k. fromRoot k \<longrightarrow> k = rootReward"
    "rootReward = golden"
  shows "\<forall> k. reward k \<longrightarrow> k = golden"
  using assms by auto

lemma angels_sharing_every_kind_of_good_would_imply_the_same_of_humans_only_under_a_transfer_of_scope:
  fixes humanReward angelReward shared :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. humanReward k \<longrightarrow> angelReward k"
    "\<forall> k. angelReward k \<longrightarrow> shared k"
  shows "\<forall> k. humanReward k \<longrightarrow> shared k"
  using assms by auto

lemma calling_a_reward_lesser_would_be_inconsistent_with_ranking_it_above_the_common_reward_on_one_scale:
  fixes extra common :: "nat"
  assumes "common < extra"
    "extra < common"
  shows "False"
  using assms by auto

lemma a_reward_granted_to_everyone_and_one_granted_only_to_some_have_different_extensions:
  fixes person :: "'person"
    and blessed common special :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. blessed p \<longrightarrow> common p"
    "blessed person \<and> \<not> special person"
  shows "\<exists> p. common p \<and> \<not> special p"
  using assms by auto

lemma a_distinct_title_for_an_excellent_victory_supplies_a_special_crown_under_the_contest_analogy:
  fixes act :: "'kind"
    and lawful exceptional specialCrown :: "'kind \<Rightarrow> bool"
  assumes "lawful act \<and> exceptional act"
    "\<forall> k. lawful k \<longrightarrow> exceptional k \<longrightarrow> specialCrown k"
  shows "specialCrown act"
  using assms by auto

lemma the_analogy_of_the_two_cities_transfers_the_principle_of_special_honors_only_for_a_corresponding_special_work:
  fixes act :: "'kind"
    and honoredBelow counterpart honoredAbove :: "'kind \<Rightarrow> bool"
  assumes "honoredBelow act"
    "counterpart act"
    "\<forall> k. honoredBelow k \<longrightarrow> counterpart k \<longrightarrow> honoredAbove k"
  shows "honoredAbove act"
  using assms by auto

lemma one_work_can_be_referred_to_the_final_good_and_have_a_distinct_excellence_under_its_own_description:
  fixes god victory :: "'kind"
    and directedTo rejoicesIn :: "'kind \<Rightarrow> bool"
  assumes "directedTo god"
    "\<forall> k. directedTo k \<longrightarrow> rejoicesIn k"
    "rejoicesIn victory"
    "god \<noteq> victory"
  shows "\<exists> x y. x \<noteq> y \<and> rejoicesIn x \<and> rejoicesIn y"
  by (rule exI[where x=god], rule exI[where x=victory], use assms in auto)

lemma the_expanded_electronic_reply_rejects_identity_of_two_rewards_if_one_is_strictly_superadded_to_the_other:
  fixes special common :: "'kind"
    and superadded :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "superadded special common"
    "\<forall> k. \<not> superadded k k"
  shows "special \<noteq> common"
  using assms by auto

lemma the_earlier_distinction_between_constituents_and_goods_ordered_to_happiness_allows_an_additional_ornament:
  fixes crown :: "'kind"
    and orderedTo partOf :: "'kind \<Rightarrow> bool"
  assumes "orderedTo crown \<and> \<not> partOf crown"
  shows "\<not> (\<forall> k. orderedTo k \<longrightarrow> partOf k)"
  using ordination_to_a_common_end_is_a_wider_relation_than_essential_constituency[where disposition=crown and orderedTo=orderedTo and partOf=partOf, OF assms] .

lemma a_difference_in_the_type_of_work_does_not_fix_its_rank_by_charity:
  fixes keepsCounsel keepsPrecept :: "'person"
    and work charity :: "'person \<Rightarrow> nat"
  assumes "work keepsPrecept < work keepsCounsel"
    "charity keepsCounsel < charity keepsPrecept"
  shows "\<not> (\<forall> x y. work x < work y \<longrightarrow> charity x < charity y)"
  using assms by (metis less_asym)

lemma an_instrumental_contribution_to_merit_can_leave_room_for_a_reward_beside_the_one_from_charity:
  fixes charity act :: "'kind"
    and principal instrumental :: "'kind \<Rightarrow> bool"
  assumes "principal charity"
    "instrumental act \<and> \<not> principal act"
  shows "charity \<noteq> act \<and> (\<exists> k. instrumental k)"
  using assms by auto

lemma sharing_anothers_joy_by_charity_does_not_make_the_observer_the_recipient_of_the_victors_crown:
  fixes observer victor :: "'person"
    and rejoices won crowned :: "'person \<Rightarrow> bool"
  assumes "rejoices observer \<and> rejoices victor"
    "won victor \<and> \<not> won observer"
    "\<forall> p. crowned p \<longrightarrow> won p"
  shows "rejoices observer \<and> \<not> crowned observer"
  using assms by auto

lemma priority_of_the_end_over_what_is_ordered_to_it_yields_the_lesser_rank_under_the_articles_rule:
  fixes common extra :: "nat"
    and directedToEnd directedToMeans :: "bool"
  assumes "directedToEnd \<and> directedToMeans"
    "directedToEnd \<longrightarrow> directedToMeans \<longrightarrow> extra < common"
  shows "extra < common"
  using assms by auto

lemma one_meritorious_work_identifies_two_rewards_only_under_a_unique_reward_rule:
  fixes fruit crown :: "'kind"
    and due :: "'kind \<Rightarrow> bool"
  assumes "due fruit \<and> due crown"
    "\<forall> x y. due x \<longrightarrow> due y \<longrightarrow> x = y"
  shows "fruit = crown"
  using assms by blast

lemma two_rewards_due_to_the_same_classes_are_identical_only_if_recipient_extension_determines_reward_identity:
  fixes fruit crown :: "'kind"
    and receives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. receives p fruit \<longleftrightarrow> receives p crown"
    "\<forall> x y. (\<forall> p. receives p x \<longleftrightarrow> receives p y) \<longrightarrow> x = y"
  shows "fruit = crown"
  using assms(1) assms(2)[rule_format, where x=fruit and y=crown] by blast

lemma identifying_every_accidental_reward_with_the_aureole_collapses_the_division_onto_a_single_added_kind:
  fixes fruit crown :: "'kind"
    and essential added :: "'kind \<Rightarrow> bool"
  assumes "essential fruit \<or> added fruit"
    "\<not> essential fruit"
    "\<forall> k. added k \<longrightarrow> k = crown"
  shows "fruit = crown"
  using assms by auto

lemma a_difference_in_classification_can_distinguish_two_rewards_if_the_classes_are_exhaustive_and_exclusive:
  fixes fruit crown :: "'kind"
    and classes :: "'kind \<Rightarrow> nat"
  assumes "classes fruit \<noteq> classes crown"
  shows "fruit \<noteq> crown"
  using assms by auto

lemma a_widows_fruit_without_a_special_crown_distinguishes_the_two_titles:
  fixes widow :: "'person"
    and receivesFruit receivesCrown :: "'person \<Rightarrow> bool"
  assumes "receivesFruit widow \<and> \<not> receivesCrown widow"
  shows "\<not> (\<forall> p. receivesFruit p \<longleftrightarrow> receivesCrown p)"
  using assms by auto

lemma the_divine_good_the_excellence_of_a_work_and_the_growth_of_its_agent_are_three_different_objects_of_joy:
  fixes god victory growth :: "'kind"
    and finalGood excellentAct cultivatedState :: "'kind \<Rightarrow> bool"
  assumes "finalGood god \<and> \<not> excellentAct god \<and> \<not> cultivatedState god"
    "excellentAct victory \<and> \<not> cultivatedState victory"
    "cultivatedState growth"
  shows "god \<noteq> victory \<and> god \<noteq> growth \<and> victory \<noteq> growth"
  using assms by auto

lemma different_aspects_of_one_work_can_support_three_titles_of_reward:
  fixes act :: "'kind"
    and charity victory growth gold crown fruit :: "'kind \<Rightarrow> bool"
  assumes "charity act \<and> victory act \<and> growth act"
    "\<forall> k. charity k \<longrightarrow> gold k"
    "\<forall> k. victory k \<longrightarrow> crown k"
    "\<forall> k. growth k \<longrightarrow> fruit k"
  shows "gold act \<and> crown act \<and> fruit act"
  using assms by auto

lemma a_broad_hundredfold_recompense_need_not_carry_the_narrow_technical_title_of_fruit:
  fixes martyrdom :: "'kind"
    and broad narrow :: "'kind \<Rightarrow> bool"
  assumes "broad martyrdom"
    "\<not> narrow martyrdom"
  shows "\<not> (\<forall> k. broad k \<longrightarrow> narrow k)"
  using assms by auto

lemma the_special_joy_of_a_victory_is_a_proper_subclass_of_the_accidental_rewards_once_a_distinct_fruit_is_admitted:
  fixes fruit :: "'kind"
    and accidental aureole :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. aureole k \<longrightarrow> accidental k"
    "accidental fruit \<and> \<not> aureole fruit"
  shows "(\<forall> k. aureole k \<longrightarrow> accidental k) \<and> \<not> (\<forall> k. accidental k \<longrightarrow> aureole k)"
  using assms by auto

end
