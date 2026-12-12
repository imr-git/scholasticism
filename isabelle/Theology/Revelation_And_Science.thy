theory Revelation_And_Science
  imports Sacred_Doctrine
begin

lemma the_limit_on_unaided_inquiry_leaves_room_for_received_faith:
  fixes above :: "'c \<Rightarrow> bool"
  assumes "above c" "\<And>x. above x \<Longrightarrow> \<not> seek_unaided x" "disclosed c" "\<And>x. disclosed x \<Longrightarrow> receive x"
  shows "\<not> seek_unaided c \<and> receive c" using assms by blast

lemma agreement_about_the_earth_leaves_two_kinds_of_demonstration:
  assumes "proves astronomy earth_round" "proves physics earth_round" "middle astronomy = mathematical"
    "middle physics = physical" "mathematical \<noteq> physical"
  shows "(\<exists>c. proves astronomy c \<and> proves physics c) \<and> astronomy \<noteq> physics" using assms by metis

lemma inspired_scripture_witnesses_useful_instruction_beyond_philosophy:
  assumes "inspired scripture" "\<And>x. inspired x \<Longrightarrow> useful x" "\<And>x. inspired x \<Longrightarrow> \<not> natural x"
  shows "\<exists>x. useful x \<and> \<not> natural x" using assms by blast

lemma natural_demonstrability_can_leave_a_learner_in_need_of_revelation:
  assumes "demonstrable p" "adequate r p" "\<And>x c. adequate x c \<Longrightarrow> natural x c \<or> revealed x c" "\<not> natural r p"
  shows "demonstrable p \<and> revealed r p \<and> \<not> (\<forall>x. natural x p)" using assms by blast

lemma a_received_principle_need_not_be_self_evident_to_the_student:
  assumes used: "principle p" and lacking: "\<not> evident p" and gift: "\<And>x. principle x \<Longrightarrow> revealed x"
    and source: "\<And>x. revealed x \<Longrightarrow> known_above x"
    and criterion: "(\<forall>x. principle x \<longrightarrow> known_above x) \<Longrightarrow> science"
  shows "science \<and> known_above p \<and> \<not> (\<forall>x. principle x \<longrightarrow> evident x)"
proof -
  have science by (rule science_from_received_principles[where principle=principle and revealed=revealed and known_above=known_above])
    (use gift source criterion in auto)
  with used lacking gift source show ?thesis by blast
qed

lemma using_particular_histories_need_not_make_them_principal:
  assumes "teaches exemplar" "authenticates witness" "\<And>x. teaches x \<or> authenticates x \<Longrightarrow> included x" "\<not> principal_topic exemplar"
  shows "included exemplar \<and> included witness \<and> \<not> (\<forall>x. included x \<longrightarrow> principal_topic x)" using assms by blast

lemma the_office_of_nurturing_faith_identifies_the_science:
  assumes "\<exists>d. science d \<and> sustains_faith d" "\<And>d. sustains_faith d \<Longrightarrow> d = doctrine"
  shows "science doctrine" using assms by blast

lemma ordered_reference_joins_creator_and_creature_under_one_formal_aspect:
  assumes first: "studied god" and relative: "toward creature god" and reference: "\<And>t. toward t god \<Longrightarrow> studied t"
    and beyond: "\<not> same_genus creature god" and scope: "\<And>t. studied t \<Longrightarrow> revealable t"
    and formal: "\<And>t. revealable t \<Longrightarrow> aspect t = light"
  shows "aspect creature = aspect god \<and> \<not> same_genus creature god"
proof -
  have unity: "aspect creature = aspect god"
    by (rule unity_by_formal_object[where revealable=revealable and divine_light=light and studied=studied]) (use scope formal first relative reference in auto)
  with first relative reference beyond show ?thesis by blast
qed

lemma a_common_power_can_extend_to_distinct_sensible_objects:
  assumes "visible colour" "audible sound" "\<not> visible sound" "\<And>t. visible t \<or> audible t \<Longrightarrow> sensible t"
  shows "sensible colour \<and> sensible sound \<and> colour \<noteq> sound" using assms by blast

lemma the_singular_science_named_in_wisdom_has_one_referent:
  assumes "named doctrine" "\<And>a b. named a \<Longrightarrow> named b \<Longrightarrow> a = b"
  shows "\<forall>d. named d = (d = doctrine)" using assms by blast

lemma directions_for_action_can_belong_to_a_primarily_contemplative_science:
  assumes "studied god" "\<not> producible god" "studied deed" "producible deed" "ordered_to deed god"
  shows "(\<exists>t. studied t \<and> producible t \<and> ordered_to t god) \<and> \<not> (\<forall>t. studied t \<longrightarrow> producible t)"
  using assms by blast

lemma greater_certainty_in_itself_can_be_less_evident_to_us:
  "\<exists>(intrinsic :: bool \<Rightarrow> nat) (evident :: bool \<Rightarrow> nat). intrinsic False < intrinsic True \<and> evident True < evident False"
  by (rule exI[of _ "\<lambda>b. if b then 1 else 0"], rule exI[of _ "\<lambda>b. if b then 0 else 1"]) simp

lemma using_an_illustration_does_not_transfer_the_source_of_principles:
  assumes "warrant example_item = philosophy" "illustrates example_item"
    "\<And>p. principle p \<Longrightarrow> warrant p = divine" "divine \<noteq> philosophy"
  shows "(\<exists>p. warrant p = philosophy \<and> illustrates p) \<and> \<not> (\<exists>p. principle p \<and> warrant p = philosophy)"
  using assms by metis
lemma a_science_ordered_to_anothers_end_takes_a_subordinate_role:
  assumes "serves (end_of auxiliary) (end_of doctrine)"
    "\<And>a b. serves (end_of a) (end_of b) \<Longrightarrow> governs b a" "\<And>a b. governs a b \<Longrightarrow> \<not> governs b a"
  shows "governs doctrine auxiliary \<and> \<not> governs auxiliary doctrine" using assms by blast

end
