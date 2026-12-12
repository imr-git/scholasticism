theory Lying_And_Signification
  imports Truth_And_Manifestation
begin

record intentional_assertion =
  actual_fact :: bool
  speaker_belief :: bool
  asserted_content :: bool

definition materially_false :: "intentional_assertion \<Rightarrow> bool" where
  "materially_false a = (asserted_content a \<noteq> actual_fact a)"

definition formally_false :: "intentional_assertion \<Rightarrow> bool" where
  "formally_false a = (asserted_content a \<noteq> speaker_belief a)"
lemma material_and_formal_falsehood_can_each_occur_without_the_other:
  "(\<exists>a. materially_false a \<and> \<not> formally_false a) \<and> (\<exists>b. formally_false b \<and> \<not> materially_false b)"
proof
  show "\<exists>a. materially_false a \<and> \<not> formally_false a"
    by (intro exI[where x="\<lparr>actual_fact = False, speaker_belief = True, asserted_content = True\<rparr>"])
       (simp add: materially_false_def formally_false_def)
  show "\<exists>b. formally_false b \<and> \<not> materially_false b"
    by (intro exI[where x="\<lparr>actual_fact = True, speaker_belief = False, asserted_content = True\<rparr>"])
       (simp add: materially_false_def formally_false_def)
qed

lemma two_lies_can_share_a_formal_defect_and_differ_in_their_intended_end:
  fixes endOf :: "'a \<Rightarrow> 'e"
    and formallyDeceptive :: "'a \<Rightarrow> bool"
    and helpful harmful :: "'a"
  assumes "formallyDeceptive helpful \<and> formallyDeceptive harmful"
    "endOf helpful \<noteq> endOf harmful"
  shows "\<exists> a c. formallyDeceptive a \<and> formallyDeceptive c \<and> endOf a \<noteq> endOf c"
  using assms by blast

lemma a_good_purpose_cannot_supply_a_missing_due_object:
  fixes lies hasDueSignification goodAct :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. lies a \<longrightarrow> \<not> hasDueSignification a"
    "\<forall> a. goodAct a \<longrightarrow> hasDueSignification a"
  shows "\<forall> a. lies a \<longrightarrow> \<not> goodAct a"
  using assms by blast

lemma a_lie_can_be_grave_through_its_intended_harm:
  fixes aimsAtGraveHarm opposesCharity gravelyWrong :: "'a \<Rightarrow> bool"
    and lie :: "'a"
  assumes "aimsAtGraveHarm lie"
    "\<forall> a. aimsAtGraveHarm a \<longrightarrow> opposesCharity a"
    "\<forall> a. opposesCharity a \<longrightarrow> gravelyWrong a"
  shows "gravelyWrong lie"
  using assms by blast

end
