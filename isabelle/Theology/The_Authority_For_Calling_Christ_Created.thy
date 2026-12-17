theory The_Authority_For_Calling_Christ_Created
  imports Concrete_Predication
begin

lemma a_preachers_understood_qualification_can_be_true_while_a_second_reading_is_false:
  fixes created possible intended :: "'r \<Rightarrow> bool"
  assumes "created human" "\<not> created divine" "possible divine" "intended human"
    "\<forall>r. intended r \<longrightarrow> r = human"
  shows "(\<exists>r. intended r \<and> created r) \<and> (\<forall>r. intended r \<longrightarrow> created r) \<and>
    \<not> (\<forall>r. possible r \<longrightarrow> created r)"
proof -
  have readings: "created human \<and> \<not> (\<forall>r. possible r \<longrightarrow> created r)"
    by (rule qualification_removes_a_false_reading[where available=possible and true_of=created and human=human and personal=divine, OF assms(3,1,2)])
  from readings assms(4,5) show ?thesis by blast
qed

lemma a_single_person_can_bear_created_and_creator_through_distinct_natures:
  fixes created creator :: "'n \<Rightarrow> bool" and groundMade groundMaker :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "groundMade son human" "groundMaker son divine" "\<And>n. created n \<Longrightarrow> n = human"
    "\<And>n. creator n \<Longrightarrow> n = divine" "divine \<noteq> human"
  shows "((\<exists>n. groundMade son n) \<and> \<not> created divine) \<and> ((\<exists>n. groundMaker son n) \<and> \<not> creator human)"
proof (intro conjI[where P="(\<exists>n. groundMade son n) \<and> \<not> created divine"])
  show "(\<exists>n. groundMade son n) \<and> \<not> created divine"
    by (rule an_exclusive_property_does_not_pass_between_abstract_natures[where grounded=groundMade and in_nature=created and son=son and human=human and divine=divine, OF assms(1,3,5)])
  have apart: "human \<noteq> divine" using assms(5) by blast
  show "(\<exists>n. groundMaker son n) \<and> \<not> creator human"
    by (rule an_exclusive_property_does_not_pass_between_abstract_natures[where grounded=groundMaker and in_nature=creator and son=son and human=divine and divine=human, OF assms(2,4) apart])
qed

lemma the_word_through_whom_creatures_are_made_cannot_undergo_his_own_making:
  fixes creature includesCreatedElement composite :: "'b \<Rightarrow> bool" and makes :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "\<forall>x. creature x \<longrightarrow> makes word x" "\<forall>x. \<not> makes x x"
    "\<forall>x. includesCreatedElement x \<longrightarrow> composite x" "\<not> composite word"
  shows "\<not> creature word \<and> \<not> includesCreatedElement word"
  using assms by blast

lemma the_priority_of_soul_does_not_give_creation_the_same_scope_as_birth:
  fixes bodyRank soulRank :: nat
  assumes "bodyRank < soulRank"
  shows "\<exists>(live :: bool \<Rightarrow> bool) born created.
    bodyRank < soulRank \<and> (\<exists>r. born r) \<and> (\<forall>r. born r \<longrightarrow> r = True) \<and>
    created True \<and> \<not> (\<forall>r. live r \<longrightarrow> created r)"
  by (rule exI[where x="\<lambda>r. True"], rule exI[where x="\<lambda>r. r = True"],
      rule exI[where x="\<lambda>r. r = True"], auto simp add: assms)

end
