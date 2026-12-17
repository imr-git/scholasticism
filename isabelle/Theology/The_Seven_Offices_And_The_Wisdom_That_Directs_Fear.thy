theory The_Seven_Offices_And_The_Wisdom_That_Directs_Fear
  imports Moral_Gifts
begin

lemma each_of_isaiahs_seven_received_names_has_one_office_in_this_division:
  fixes g :: gift_kind
  shows "\<exists>assignedOffice. gift_for assignedOffice = g \<and> (\<forall>p. gift_for p = g \<longrightarrow> p = assignedOffice)"
proof -
  have covered: "\<exists>assignedOffice. gift_for assignedOffice = g"
    by (cases g; metis gift_for.simps)
  obtain assignedOffice where h: "gift_for assignedOffice = g" using covered by blast
  have unique: "\<And>p. gift_for p = g \<Longrightarrow> p = assignedOffice" using h seven_gifts_have_distinct_offices by metis
  then show ?thesis using h by blast
qed

lemma a_principal_artificers_skill_does_not_require_the_same_art_in_the_instrument:
  fixes makes used skilled :: "'a \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "makes maker work \<and> skilled maker work" "used tool work \<and> \<not> skilled tool work"
  shows "(\<exists>a. makes a work \<and> skilled a work) \<and> \<not> (\<forall>a. used a work \<longrightarrow> skilled a work)"
  using assms by blast

lemma two_motives_for_refusing_a_disordered_pleasure_can_govern_the_same_outward_deed:
  fixes eligible :: "'d \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "eligible refusal reason" "eligible refusal reverence" "reason \<noteq> reverence"
  shows "(eligible refusal reason \<and> eligible refusal reverence) \<and> \<not> (\<forall>d x y. eligible d x \<longrightarrow> eligible d y \<longrightarrow> x = y)"
  using assms by blast

lemma reverence_for_a_common_father_extends_piety_to_all_who_stand_under_him:
  fixes belongs serves :: "'p \<Rightarrow> bool"
  assumes "\<And>p. belongs p" "\<And>p. belongs p \<Longrightarrow> serves p"
  shows "\<forall>p. serves p" using assms by blast

lemma the_union_presupposed_by_divine_motion_has_an_asymmetric_role:
  fixes follows united faith hope charity :: "'p \<Rightarrow> bool"
  assumes "\<And>p. follows p \<Longrightarrow> united p" "\<And>p. united p \<Longrightarrow> faith p \<and> hope p \<and> charity p"
  shows "(\<forall>p. follows p \<longrightarrow> faith p \<and> hope p \<and> charity p) \<and> (\<forall>p. \<not> united p \<longrightarrow> \<not> follows p)"
  using assms by blast

lemma evil_receded_from_for_gods_sake_does_not_make_god_the_evil_feared:
  fixes bad respected shunned :: "'assignedOffice \<Rightarrow> bool"
  assumes "\<not> bad god" "respected god" "bad evil \<and> shunned evil" "\<And>assignedOffice. shunned assignedOffice \<Longrightarrow> bad assignedOffice"
  shows "(respected god \<and> \<not> shunned god) \<and> evil \<noteq> god"
  using assms by blast

lemma one_wisdom_can_direct_both_intellectual_understanding_and_affective_fear:
  fixes directs :: "gift_kind \<Rightarrow> gift_kind \<Rightarrow> bool"
  assumes "directs WisdomGift UnderstandingGift" "directs WisdomGift FearGift"
  shows "(directs WisdomGift UnderstandingGift \<and> directs WisdomGift FearGift) \<and> \<not> (\<forall>a b c. directs a b \<longrightarrow> directs a c \<longrightarrow> b = c)"
  using assms by auto

lemma one_specified_office_does_not_restrict_understanding_to_a_single_domain:
  shows "\<exists>applies :: gift_kind \<Rightarrow> bool \<Rightarrow> bool.
    applies UnderstandingGift True \<and> applies UnderstandingGift False \<and>
    (\<forall>assignedOffice. gift_for assignedOffice = UnderstandingGift \<longrightarrow> assignedOffice = SpeculativeApprehension)"
proof -
  have unique: "\<And>assignedOffice. gift_for assignedOffice = UnderstandingGift \<Longrightarrow> assignedOffice = SpeculativeApprehension"
    using seven_gifts_have_distinct_offices[where y=SpeculativeApprehension] by simp
  show ?thesis using unique by (intro exI[where x="\<lambda>g _. g = UnderstandingGift"], simp)
qed

end
