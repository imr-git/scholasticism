theory Aquinas_SupplementWorksAndKindsOfHonor
  imports Aquinas_SupplementTeachingExemplarityAndAngelicLife
begin

lemma a_bodily_share_in_an_essential_good_reaches_the_accidental_title_only_by_a_transfer_rule:
  fixes endowment aureole :: "'kind"
    and sharedByBody :: "'kind \<Rightarrow> bool"
    and worth :: "'kind \<Rightarrow> nat"
  assumes "worth aureole < worth endowment"
    "sharedByBody endowment"
    "\<forall> x y. worth x < worth y \<longrightarrow> sharedByBody y \<longrightarrow> sharedByBody x"
  shows "sharedByBody aureole"
  using assms by auto

lemma the_analogy_between_punishment_and_reward_needs_a_common_distribution_over_the_bodily_agent:
  fixes offenseThroughBody meritThroughBody punishmentInBody rewardInBody :: "bool"
  assumes "offenseThroughBody \<and> meritThroughBody"
    "offenseThroughBody \<longrightarrow> punishmentInBody"
    "punishmentInBody \<longrightarrow> meritThroughBody \<longrightarrow> rewardInBody"
  shows "rewardInBody"
  using assms by auto

lemma an_outward_mark_of_virtue_would_locate_the_title_in_the_body_only_if_the_mark_were_its_primary_subject:
  fixes scar :: "'kind"
    and visible sign seat :: "'kind \<Rightarrow> bool"
  assumes "visible scar \<and> sign scar"
    "\<forall> k. visible k \<longrightarrow> sign k \<longrightarrow> seat k"
  shows "seat scar"
  using assms by auto

lemma a_separated_soul_with_an_aureole_refutes_present_bodily_possession_as_necessary:
  fixes soul :: "'person"
    and crown embodied :: "'person \<Rightarrow> bool"
  assumes "crown soul \<and> \<not> embodied soul"
  shows "\<not> (\<forall> p. crown p \<longrightarrow> embodied p)"
  using assms by auto

lemma locating_every_merit_in_the_soul_locates_every_reward_there_only_if_the_location_is_preserved:
  fixes origin rewardedInSoul :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. origin k"
    "\<forall> k. origin k \<longrightarrow> rewardedInSoul k"
  shows "\<forall> k. rewardedInSoul k"
  using assms by auto

lemma the_joy_of_a_work_can_be_primarily_in_the_mind_and_secondarily_manifested_in_the_body:
  fixes mind body :: "'kind"
    and enjoys manifests :: "'kind \<Rightarrow> bool"
  assumes "enjoys mind"
    "manifests body \<and> \<not> enjoys body"
  shows "mind \<noteq> body \<and> (\<exists> k. manifests k)"
  using assms by auto

lemma a_martyr_with_no_wound_scars_is_a_counterexample_to_identifying_the_crown_with_its_visible_mark:
  fixes prisoner :: "'person"
    and hasCrown hasScar :: "'person \<Rightarrow> bool"
  assumes "hasCrown prisoner \<and> \<not> hasScar prisoner"
  shows "\<not> (\<forall> p. hasCrown p \<longleftrightarrow> hasScar p)"
  using assms by auto

lemma the_fourth_cardinal_virtue_requires_a_fourth_crown_only_under_a_bijection_with_the_cardinal_virtues:
  fixes justice first second third :: "'kind"
    and crownOf :: "'kind \<Rightarrow> nat"
  assumes "justice \<noteq> first \<and> justice \<noteq> second \<and> justice \<noteq> third"
    "\<forall> x y. crownOf x = crownOf y \<longrightarrow> x = y"
  shows "crownOf justice \<noteq> crownOf first \<and> crownOf justice \<noteq> crownOf second \<and> crownOf justice \<noteq> crownOf third"
  using assms by auto

lemma the_glosss_description_of_voluntary_poverty_reaches_a_fourth_technical_title_only_on_a_narrow_reading_of_its_term:
  fixes poverty :: "'kind"
    and glossName technical :: "'kind \<Rightarrow> bool"
  assumes "glossName poverty"
    "\<forall> k. glossName k \<longrightarrow> technical k"
  shows "technical poverty"
  using assms by auto

lemma total_self_submission_supplies_another_title_only_if_every_such_perfection_is_sufficient:
  fixes obedience :: "'kind"
    and total perfection extraTitle :: "'kind \<Rightarrow> bool"
  assumes "total obedience"
    "\<forall> k. total k \<longrightarrow> perfection k"
    "\<forall> k. perfection k \<longrightarrow> extraTitle k"
  shows "extraTitle obedience"
  using assms by auto

lemma additional_good_works_give_additional_kinds_of_crown_only_if_each_joy_receives_a_distinct_kind:
  fixes extra known :: "'kind"
    and title :: "'kind \<Rightarrow> nat"
  assumes "extra \<noteq> known"
    "\<forall> x y. title x = title y \<longrightarrow> x = y"
  shows "title extra \<noteq> title known"
  using assms by auto

lemma equally_spreading_the_faith_by_writing_and_speaking_does_not_by_itself_fix_the_number_of_titles:
  fixes writing speaking :: "'kind"
    and medium title :: "'kind \<Rightarrow> nat"
  assumes "medium writing \<noteq> medium speaking"
    "\<forall> x y. title x = title y \<longrightarrow> medium x = medium y"
  shows "title writing \<noteq> title speaking"
  using assms(1) assms(2)[rule_format, where x=writing and y=speaking] by blast

datatype crown96 = Virginity96 | Martyrdom96 | Teaching96
datatype account96 = Conflict96 | Faculty96 | Imitation96
datatype feature96 = Flesh96 | World96 | Tempter96 | Desire96 | Courage96 | Reason96 | Purity96 | Endurance96 | Disclosure96
fun feature_of_crown96 :: "account96 \<Rightarrow> crown96 \<Rightarrow> feature96" where
 "feature_of_crown96 Conflict96 Virginity96 = Flesh96"
| "feature_of_crown96 Conflict96 Martyrdom96 = World96"
| "feature_of_crown96 Conflict96 Teaching96 = Tempter96"
| "feature_of_crown96 Faculty96 Virginity96 = Desire96"
| "feature_of_crown96 Faculty96 Martyrdom96 = Courage96"
| "feature_of_crown96 Faculty96 Teaching96 = Reason96"
| "feature_of_crown96 Imitation96 Virginity96 = Purity96"
| "feature_of_crown96 Imitation96 Martyrdom96 = Endurance96"
| "feature_of_crown96 Imitation96 Teaching96 = Disclosure96"

lemma each_reported_classification_separates_the_same_three_crowns_by_its_own_distinctions:
  shows "\<forall>a. inj (feature_of_crown96 a)"
  proof (intro allI injI)
    fix a x y
    assume eq: "feature_of_crown96 a x = feature_of_crown96 a y"
    show "x = y" using eq by (cases a; cases x; cases y; simp)
  qed

lemma the_earlier_account_of_spiritual_alms_supports_the_classification_of_teaching_as_mercy:
  fixes food instruction hunger ignorance :: "'kind"
    and need :: "'kind \<Rightarrow> 'kind"
    and mercy :: "'kind \<Rightarrow> bool"
  assumes "need food = hunger"
    "need instruction = ignorance"
    "hunger \<noteq> ignorance"
    "mercy instruction"
  shows "mercy instruction \<and> food \<noteq> instruction"
  using teaching_can_be_a_spiritual_work_of_mercy_distinct_from_food_by_the_need_it_relieves[where need=need and food=food and instruction=instruction and hunger=hunger and ignorance=ignorance and mercy=mercy, OF assms] .

lemma a_judicial_reward_for_poverty_does_not_add_a_new_crown_to_the_threefold_classification:
  fixes recipient :: "'person"
    and poor judges technical :: "'person \<Rightarrow> bool"
  assumes "poor recipient \<and> judges recipient"
    "\<forall> p. poor p \<longrightarrow> \<not> technical p"
  shows "(\<exists> p. poor p \<and> judges p) \<and> \<not> technical recipient"
  using job_supplies_a_textual_assignment_of_judgment_to_the_poor_without_individually_naming_its_recipients[where recipient=recipient and poor=poor and receivesJudgment=judges, OF assms(1)] assms by blast

lemma the_joint_reply_to_obedience_and_other_works_applies_the_same_broad_and_narrow_distinction:
  fixes obedience other :: "'kind"
    and broad privileged :: "'kind \<Rightarrow> bool"
  assumes "broad obedience \<and> broad other"
    "\<not> privileged obedience \<and> \<not> privileged other"
  shows "(broad obedience \<and> \<not> privileged obedience) \<and> (broad other \<and> \<not> privileged other)"
  using assms by auto

lemma including_sacred_writing_as_teaching_preserves_the_teachers_title_without_adding_a_fourth_kind:
  fixes writing teaching :: "'kind"
    and kindOf :: "'kind \<Rightarrow> nat"
    and titleFor :: "nat \<Rightarrow> nat"
  assumes "kindOf writing = kindOf teaching"
  shows "titleFor (kindOf writing) = titleFor (kindOf teaching)"
  using assms by auto

end
