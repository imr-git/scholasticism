theory Sight_Memory_And_The_Crown_Promised_To_Many
  imports Presence_And_Rectitude
begin

lemma seeing_each_side_in_succession_does_not_give_one_view_of_both:
  fixes early late :: "'t" and face rear :: "'s" and sees remembers :: "'t \<Rightarrow> 's \<Rightarrow> bool"
  assumes "sees early face" "sees late rear" "remembers late face" "\<And>t. sees t face \<Longrightarrow> \<not> sees t rear"
  shows "early \<noteq> late \<and> (\<exists>t. sees t face) \<and> (\<exists>t. sees t rear) \<and>
    (remembers late face \<and> sees late rear) \<and> \<not> (\<exists>t. sees t face \<and> sees t rear)"
  using assms by metis

lemma the_promise_to_all_who_love_the_appearing_excludes_an_exclusive_spiritual_prize:
  fixes paul other :: "'p" and lovesAppearing reserved :: "'p \<Rightarrow> bool"
  assumes "paul \<noteq> other" "reserved paul" "lovesAppearing other" "\<And>p. lovesAppearing p \<Longrightarrow> reserved p"
  shows "reserved paul \<and> reserved other \<and> \<not> (\<forall>x y. reserved x \<longrightarrow> reserved y \<longrightarrow> x = y)"
  using assms by blast

lemma knowing_some_truths_leaves_open_the_mode_in_which_goodness_is_known:
  fixes person :: "'p" and goodness :: "'o" and report vision :: "'m"
    and knows :: "'p \<Rightarrow> 'o \<Rightarrow> 'm \<Rightarrow> bool" and pure :: "'p \<Rightarrow> bool"
  assumes "knows person goodness report" "\<not> pure person" "\<And>p. knows p goodness vision \<Longrightarrow> pure p"
  shows "report \<noteq> vision \<and> \<not> knows person goodness vision \<and>
    \<not> (\<forall>p thing m. knows p thing m \<longrightarrow> pure p)"
  using assms by metis

end
