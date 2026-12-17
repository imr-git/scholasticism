theory The_Fruit_Of_A_Field_And_The_Taste_Of_Medicine
  imports Moral_Fruits
begin

lemma a_fruit_can_have_a_further_fruit_in_a_chain_that_ends:
  shows "\<exists> bears :: nat \<Rightarrow> nat \<Rightarrow> bool. bears 0 1 \<and> bears 1 2 \<and>
    (\<not> (\<exists> y. bears 2 y)) \<and> \<not> (\<forall> x y. bears x y \<longrightarrow> (\<exists> z. bears y z))"
  by (rule exI[where x="\<lambda>x y. (x = 0 \<and> y = 1) \<or> (x = 1 \<and> y = 2)"], auto)

lemma a_sweet_remedy_can_please_by_its_taste_while_both_remedies_are_taken_for_health:
  shows "\<exists> (ends :: nat \<Rightarrow> bool) (tastes :: nat \<Rightarrow> bool) (taken :: nat \<Rightarrow> bool). ends 0 \<and> taken 1 \<and> taken 2 \<and>
    tastes 1 \<and> \<not> tastes 2 \<and> \<not> ends 1 \<and> \<not> (\<forall> x. tastes x \<longrightarrow> ends x)"
  by (rule exI[where x="\<lambda>x. x = 0"], rule exI[where x="\<lambda>x. x = 1"],
      rule exI[where x="\<lambda>x. x = 1 \<or> x = 2"], auto)

lemma owning_the_field_and_the_tree_does_not_make_either_the_harvest:
  fixes owns final pleasant :: "'a \<Rightarrow> bool" and field tree crop :: 'a
  assumes "owns field \<and> owns tree \<and> owns crop" "\<not> final field \<and> \<not> final tree \<and> final crop" "pleasant crop"
  shows "(\<exists> x. owns x \<and> final x \<and> pleasant x) \<and>
    (owns field \<and> \<not> (final field \<and> pleasant field)) \<and> (owns tree \<and> \<not> (final tree \<and> pleasant tree))"
  using assms by blast

lemma judging_the_tree_from_its_fruit_requires_a_sign_that_discriminates:
  fixes goodTree :: "'t \<Rightarrow> bool" and goodFruit :: "'f \<Rightarrow> bool" and bears :: "'t \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "bears tree sample \<and> goodFruit sample" "\<forall> t f. \<not> goodTree t \<longrightarrow> bears t f \<longrightarrow> \<not> goodFruit f"
  shows "goodTree tree" using assms by blast

lemma the_same_operation_can_complete_the_agents_work_and_be_ordered_to_eternal_life:
  fixes fromPerson fromSpirit fitting joy secondAct fruit ultimate :: "'a \<Rightarrow> bool"
  assumes source: "fromPerson a \<and> fromSpirit a" and act: "fitting a \<and> secondAct a"
    and delight: "\<forall> x. fitting x \<longrightarrow> joy x" and naming: "\<forall> x. fromSpirit x \<longrightarrow> secondAct x \<longrightarrow> joy x \<longrightarrow> fruit x"
    and further: "\<not> ultimate a"
  shows "fromPerson a \<and> fruit a \<and> \<not> (\<forall> x. fruit x \<longrightarrow> ultimate x)"
  proof -
    have "fruit a" using a_spiritual_fruit_is_an_operation_of_its_principle[where
      producedBySpirit=fromSpirit and fitting=fitting and delightful=joy and finalAct=secondAct and fruit=fruit and a=a]
      source act delight naming by blast
    then show ?thesis using source further by blast
  qed

lemma a_name_shared_by_a_habit_and_its_act_does_not_identify_their_bearers:
  fixes named :: "'n \<Rightarrow> 'a \<Rightarrow> bool" and act habit :: "'a \<Rightarrow> bool"
  assumes "named faith believing \<and> named faith disposition" "act believing" "habit disposition"
    "\<forall> x. act x \<longrightarrow> \<not> habit x"
  shows "believing \<noteq> disposition \<and> \<not> (\<forall> x. named faith x \<longrightarrow> habit x) \<and> \<not> (\<forall> x. named faith x \<longrightarrow> act x)"
  using assms by blast

lemma loving_god_and_neighbor_can_preserve_different_grounds_of_love:
  fixes lovesFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "lovesFor god god \<and> lovesFor self god \<and> lovesFor neighbor god"
    "neighbor \<noteq> god" "\<forall> x y. lovesFor x y \<longrightarrow> y = god"
  shows "(\<exists> e. lovesFor god e \<and> lovesFor neighbor e) \<and> lovesFor self god \<and> \<not> lovesFor neighbor neighbor"
  using assms by blast

end
