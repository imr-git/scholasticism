theory The_Virtues_That_Lend_One_Another_Their_Names
  imports Moral_Cardinal_Virtues
begin

lemma the_three_general_conditions_follow_in_one_bearer_from_three_aspects_of_moral_virtue:
  fixes habit virtue moral firm right measured :: "'h \<Rightarrow> bool"
  assumes character: "habit v \<and> virtue v \<and> moral v" and stability: "\<forall>h. habit h \<longrightarrow> firm h" and order: "\<forall>h. virtue h \<longrightarrow> right h"
    and participation: "\<forall>h. moral h \<longrightarrow> measured h"
  shows "(firm v \<and> right v \<and> measured v) \<and> (\<exists>h. firm h \<and> right h \<and> measured h)" using assms by blast

lemma essential_discernment_and_participated_order_remain_different_under_the_general_reading:
  fixes discerns receives :: "'h \<Rightarrow> bool"
  assumes judges: "discerns prudence" and appliedOrder: "receives appetite" and separate: "\<not> discerns appetite"
  shows "prudence \<noteq> appetite \<and> receives appetite \<and> \<not> (\<forall>h. receives h \<longrightarrow> discerns h)" using assms by blast

lemma common_firmness_in_two_special_virtues_leaves_open_whether_their_matter_is_pleasure_or_danger:
  fixes firm :: "'h \<Rightarrow> bool" and matter :: "'h \<Rightarrow> 'o"
  assumes first: "firm courage" and second: "firm temperance" and objects: "matter courage \<noteq> matter temperance"
  shows "(firm courage \<and> firm temperance \<and> courage \<noteq> temperance) \<and> \<not> (\<forall>x y. firm x \<longrightarrow> firm y \<longrightarrow> matter x = matter y)"
proof -
  have pair: "firm courage \<and> firm temperance \<and> courage \<noteq> temperance" by (rule special_matter_distinguishes_cardinal_habits[where firm=firm and matter=matter and courage=courage and temperance=temperance, OF first second objects])
  show ?thesis using pair objects by blast
qed

lemma restraint_and_steadfastness_can_each_prepare_the_other_without_identifying_their_primary_work:
  fixes betterAt :: "'h \<Rightarrow> 'a \<Rightarrow> bool" and trainedRestraint trainedFirmness :: "'h \<Rightarrow> bool"
  assumes first: "trainedRestraint p" and second: "trainedFirmness q" and restraintHelps: "\<forall>x. trainedRestraint x \<longrightarrow> betterAt x restrainDaring"
    and firmnessHelps: "\<forall>x. trainedFirmness x \<longrightarrow> betterAt x resistPleasure" and separate: "restrainDaring \<noteq> resistPleasure"
  shows "betterAt p restrainDaring \<and> betterAt q resistPleasure \<and> restrainDaring \<noteq> resistPleasure" using assms by blast

lemma common_conditions_of_a_virtuous_deed_can_be_appropriated_without_fixing_its_specific_habit:
  fixes knows chooses forEnd firm :: "'a \<Rightarrow> bool" and habit :: "'a \<Rightarrow> 'v"
  assumes first: "knows a \<and> chooses a \<and> forEnd a \<and> firm a" and second: "knows b \<and> chooses b \<and> forEnd b \<and> firm b"
    and different: "habit a \<noteq> habit b"
  shows "(\<exists>x. knows x \<and> chooses x \<and> forEnd x \<and> firm x) \<and>
    \<not> (\<forall>x y. (knows x \<and> chooses x \<and> forEnd x \<and> firm x) \<longrightarrow> (knows y \<and> chooses y \<and> forEnd y \<and> firm y) \<longrightarrow> habit x = habit y)" using assms by blast

end
