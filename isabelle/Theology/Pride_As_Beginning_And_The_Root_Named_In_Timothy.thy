theory Pride_As_Beginning_And_The_Root_Named_In_Timothy
  imports The_Beginning_Of_Pride_And_The_Beginning_Of_Sin Motives_And_The_Three_Orders_Of_Human_Action
begin

lemma reversing_the_order_of_pride_and_sin_changes_the_premise_available_from_sirach:
  fixes pride fault :: "'a"
  assumes apart: "pride \<noteq> fault"
  shows "\<exists> begins :: 'a \<Rightarrow> 'a \<Rightarrow> bool.
    begins fault pride \<and> \<not> begins pride fault \<and> \<not> (\<forall> x y. begins x y \<longrightarrow> begins y x)"
  using the_direction_from_pride_to_fault_in_aquinass_latin_does_not_follow_from_naming_sin_as_prides_beginning_in_the_greek_clause[OF apart] by blast

lemma a_common_beginning_does_not_specify_the_kind_of_fault_chosen:
  fixes byBeginning byRoot :: "'a \<Rightarrow> 'c" and kind :: "'a \<Rightarrow> 'k"
  assumes latin: "\<forall> a. byBeginning a = pride" and apostolic: "\<forall> a. byRoot a = cupidity" and diff: "kind x \<noteq> kind y"
  shows "\<not> (\<forall> a b. byBeginning a = byBeginning b \<longrightarrow> kind a = kind b) \<and>
    \<not> (\<forall> a b. byRoot a = byRoot b \<longrightarrow> kind a = kind b)"
  using a_common_root_of_distinct_faults_refutes_classification_by_that_root_alone[OF latin diff]
    a_common_root_of_distinct_faults_refutes_classification_by_that_root_alone[OF apostolic diff] by blast

lemma loving_money_can_be_a_species_of_desire_without_every_desire_being_love_of_money:
  fixes wants :: "'a \<Rightarrow> bool"
  assumes "praise \<noteq> wealth" "wants wealth \<and> wants praise"
  shows "(\<exists> x. wants x \<and> x = wealth) \<and> (\<exists> x. wants x \<and> x \<noteq> wealth) \<and> \<not> (\<forall> x. wants x \<longrightarrow> x = wealth)"
  using assms by blast

end
