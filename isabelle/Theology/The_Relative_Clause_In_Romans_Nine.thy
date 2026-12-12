theory The_Relative_Clause_In_Romans_Nine
  imports Concrete_Predication
begin

lemma the_relative_clause_in_romans_supplies_the_subject_of_the_divine_predicate:
  fixes ofIsraelAccordingToFlesh human godOverAll divine :: "'p \<Rightarrow> bool"
  assumes "ofIsraelAccordingToFlesh christ" "godOverAll referent" "referent = christ"
    "\<And>p. ofIsraelAccordingToFlesh p \<Longrightarrow> human p" "\<And>p. godOverAll p \<Longrightarrow> divine p"
  shows "human christ \<and> divine christ \<and> (\<exists>p. human p \<and> godOverAll p)"
  using assms by blast

lemma two_independent_clauses_do_not_by_themselves_supply_one_common_subject:
  "\<exists>human divine :: bool \<Rightarrow> bool. (\<exists>x. human x) \<and> (\<exists>y. divine y) \<and> \<not> (\<exists>x. human x \<and> divine x)"
  using a_relation_between_bearers_does_not_give_coreference by blast

lemma imposing_the_divine_title_on_wood_and_predicating_it_of_the_incarnate_subject_have_distinct_grounds:
  fixes named naturallyDivine human :: "'p \<Rightarrow> bool"
  assumes "named wood" "\<not> naturallyDivine wood" "naturallyDivine word" "human word"
    "\<And>p. naturallyDivine p \<Longrightarrow> named p"
  shows "(named wood \<and> named word \<and> wood \<noteq> word) \<and> (human word \<and> naturallyDivine word) \<and>
    \<not> (\<forall>p. named p \<longrightarrow> naturallyDivine p)"
  using assms by blast

lemma holding_the_personal_supposition_fixed_blocks_the_inference_to_the_father:
  fixes human divine :: "'p \<Rightarrow> bool"
  assumes same: "word = man" and inc: "human word" and deity: "divine word"
    and sharedName: "divine father" and diff: "father \<noteq> word"
  shows "(human man \<and> divine man \<and> divine father) \<and> \<not> (\<forall>p q. divine p \<longrightarrow> divine q \<longrightarrow> p = q) \<and> man \<noteq> father"
proof -
  have subject: "human man \<and> divine man \<and> man \<noteq> father"
    by (rule converting_the_predication_preserves_its_subject[where word=word and man=man and human=human
      and divine=divine and father=father, OF same inc deity diff])
  from subject sharedName show ?thesis by blast
qed

lemma the_beginning_of_humanity_leaves_the_subject_of_the_divine_name_eternal:
  fixes human existsAt divine :: "bool \<Rightarrow> bool"
  assumes eternal: "\<And>t. existsAt t" and deity: "\<And>t. divine t" and prior: "\<not> human False" and now: "human True"
  shows "begins_between human \<and> \<not> begins_between existsAt \<and> \<not> begins_between divine \<and> (human True \<and> divine True)"
proof -
  have subject: "begins_between human \<and> \<not> begins_between existsAt"
    by (rule becoming_human_presupposes_no_beginning_of_the_subject[OF eternal prior now])
  from subject deity now show ?thesis by (simp add: begins_between_def)
qed

end
