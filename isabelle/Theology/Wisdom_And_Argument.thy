theory Wisdom_And_Argument
  imports Sacred_Doctrine
begin

lemma divine_instruction_can_underlie_a_wisdom_that_orders_human_knowledge:
  assumes "orders divine doctrine" "\<And>d. orders d doctrine \<Longrightarrow> d = divine"
    "\<not> human divine" "\<And>d. human d \<Longrightarrow> orders doctrine d"
  shows "orders divine doctrine \<and> (\<forall>d. human d \<longrightarrow> orders doctrine d) \<and> \<not> (\<exists>d. human d \<and> orders d doctrine)"
  using assms by blast

lemma judging_a_conflict_does_not_require_demonstrating_another_sciences_principles:
  assumes "revealed p" "\<And>c. revealed c \<Longrightarrow> true_of c" "conflict p q"
    "\<And>a b. conflict a b \<Longrightarrow> true_of a \<Longrightarrow> \<not> true_of b" "\<exists>c. true_of c \<and> \<not> proved_here c"
  shows "\<not> true_of q \<and> \<not> (\<forall>c. true_of c \<longrightarrow> proved_here c)" using assms by blast

lemma a_reasoned_judgment_does_not_entail_possession_of_the_virtue:
  "\<exists>(understands :: bool \<Rightarrow> bool) (inclined :: bool \<Rightarrow> bool) (judges :: bool \<Rightarrow> bool).
    (\<forall>p. understands p \<or> inclined p \<longrightarrow> judges p) \<and> understands False \<and> \<not> inclined False \<and>
    inclined True \<and> judges False \<and> judges True"
  by (rule exI[of _ Not], rule exI[of _ id], rule exI[of _ "\<lambda>_. True"]) simp

lemma an_effect_can_supply_a_demonstrative_middle_without_an_essential_definition:
  assumes "produces cause effect" "\<And>c. produces c effect \<Longrightarrow> has_power c" "\<not> defined cause"
  shows "has_power cause \<and> \<not> defined cause" using assms by blast

lemma reference_to_god_can_include_a_creature_without_making_it_a_part:
  assumes "related creature god" "\<And>t. related t god \<Longrightarrow> enters t god" "\<not> part_of creature god"
  shows "enters creature god \<and> \<not> (\<forall>t. enters t god \<longrightarrow> part_of t god)" using assms by blast

lemma the_subject_of_the_articles_identifies_the_subject_of_the_science:
  assumes "articles_subject = god" "science_subject = articles_subject" shows "science_subject = god" using assms by simp

lemma argument_from_an_article_need_not_demonstrate_the_article:
  "\<exists>(article :: bool) (conclusion :: bool) (premise :: bool \<Rightarrow> bool)
    (derived :: bool \<Rightarrow> bool) (follows :: bool \<Rightarrow> bool \<Rightarrow> bool).
    premise article \<and> follows article conclusion \<and> derived conclusion \<and> \<not> derived article"
  by (rule exI[of _ False], rule exI[of _ True], rule exI[of _ Not], rule exI[of _ id],
      rule exI[of _ "\<lambda>a b. \<not> a \<and> b"]) simp

lemma a_conceded_resurrection_article_can_support_a_further_conclusion:
  assumes faith: "\<And>p. article p \<Longrightarrow> true_of p" and sound: "\<And>p. demonstrated p \<Longrightarrow> true_of p"
    and incompatible: "\<And>p. true_of p \<Longrightarrow> \<not> true_of (contrary p)"
    and infer: "\<And>p q. accepted p \<Longrightarrow> follows p q \<Longrightarrow> accepted q"
    and given: "article christ" and conceded: "accepted christ" and paul: "follows christ general"
  shows "accepted general \<and> \<not> demonstrated (contrary christ)"
proof -
  have "(\<forall>p q. article p \<longrightarrow> accepted p \<longrightarrow> follows p q \<longrightarrow> accepted q) \<and>
     (\<forall>p. article p \<longrightarrow> \<not> demonstrated (contrary p))"
    by (rule argument_from_articles[where true_claim=true_of]) (use faith sound incompatible infer in auto)
  with given conceded paul show ?thesis by blast
qed

lemma withholding_all_articles_leaves_no_shared_article_as_starting_point:
  assumes "\<And>p. article p \<Longrightarrow> \<not> admits p" shows "\<not> (\<exists>p. article p \<and> admits p)" using assms by blast

datatype source_witness = Canonical | Doctor | Philosopher
fun proper_source :: "source_witness \<Rightarrow> bool" where
  "proper_source Philosopher = False" | "proper_source _ = True"
fun necessary_warrant :: "source_witness \<Rightarrow> bool" where
  "necessary_warrant Canonical = True" | "necessary_warrant _ = False"

lemma canonical_fathers_and_philosophers_have_distinct_evidential_roles:
  "(\<forall>w. necessary_warrant w \<longrightarrow> proper_source w) \<and>
    (proper_source Doctor \<and> \<not> necessary_warrant Doctor) \<and>
    (\<not> proper_source Philosopher \<and> \<not> necessary_warrant Philosopher) \<and> necessary_warrant Canonical"
proof -
  have "\<And>w. necessary_warrant w \<Longrightarrow> proper_source w" by (case_tac w) simp_all
  thus ?thesis by simp
qed

lemma correction_of_contradiction_has_a_place_in_the_teaching_office:
  assumes "holds_teaching bishop" "\<And>p. holds_teaching p \<Longrightarrow> exhorts p \<and> rebuts p"
    "\<And>p. rebuts p \<Longrightarrow> uses_argument p"
  shows "exhorts bishop \<and> uses_argument bishop" using assms by blast

lemma the_law_witnesses_wisdom_among_the_things_taught:
  assumes "called_wisdom law" "belongs law"
  shows "\<not> (\<forall>x. belongs x \<longrightarrow> \<not> called_wisdom x)" using assms by blast

lemma the_name_theology_points_to_its_subject_given_the_principal_topic:
  assumes "named god" "\<And>t. named t \<Longrightarrow> principal_topic t" "\<And>t. principal_topic t \<Longrightarrow> subject_topic t"
  shows "subject_topic god" using assms by blast

end
