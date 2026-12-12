theory Celsus_On_The_Worse_Part
  imports Moral_Sorrow_Value Aquinas_FaultPenaltyAndTheGoodThatEachOpposes
begin

lemma either_error_of_appraisal_or_a_further_loss_of_good_prevents_sorrow_from_being_worst:
  fixes realHarm apparent lacksJudgment lacksRefusal alienated :: "'t \<Rightarrow> bool" and worse :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes division: "realHarm state \<or> apparent state"
    and trueCase: "\<And>t. realHarm t \<Longrightarrow> \<exists>u. (lacksJudgment u \<or> lacksRefusal u) \<and> worse u t"
    and mistakenCase: "\<And>t. apparent t \<Longrightarrow> \<exists>u. alienated u \<and> worse u t"
  shows "(\<exists>u. (lacksJudgment u \<or> lacksRefusal u \<or> alienated u) \<and> worse u state) \<and> \<not> (\<forall>u. \<not> worse u state)"
proof -
  have r: "\<forall>t. realHarm t \<longrightarrow> (\<exists>u. worse u t)" using trueCase by blast
  have a: "\<forall>t. apparent t \<longrightarrow> (\<exists>u. worse u t)" using mistakenCase by blast
  from sorrow_is_not_the_worst_evil[where worse=worse, OF division r a] trueCase mistakenCase division show ?thesis by blast
qed

lemma a_fault_avoided_even_at_the_cost_of_pain_supplies_a_worse_alternative:
  fixes accepted :: "'t \<Rightarrow> 't \<Rightarrow> bool" and gravity :: "'t \<Rightarrow> nat"
  assumes cost: "accepted pain fault" and priority: "\<forall>a b. accepted a b \<longrightarrow> gravity a < gravity b"
  shows "gravity pain < gravity fault \<and> \<not> (\<forall>t. gravity t \<le> gravity pain)"
  using a_penalty_chosen_as_a_lesser_loss_to_avert_fault_places_the_avoided_fault_higher_in_the_comparison[where fault=fault and penalty=pain and acceptedToAvert=accepted and gravity=gravity, OF cost priority] by (metis not_less)

datatype moral_state = Fruition | Grief | Fault

lemma a_highest_fruition_and_its_contrary_need_not_be_opposite_extremes_of_one_ranking:
  "\<exists>(value :: moral_state \<Rightarrow> nat) delight sorrow fault (opposes :: moral_state \<Rightarrow> moral_state \<Rightarrow> bool).
    (\<forall>t. value t \<le> value delight) \<and> opposes delight sorrow \<and> value fault < value sorrow"
  apply (rule exI[of _ "\<lambda>s. case s of Fruition \<Rightarrow> 2 | Grief \<Rightarrow> 1 | Fault \<Rightarrow> 0"])
  apply (rule exI[of _ Fruition], rule exI[of _ Grief], rule exI[of _ Fault])
  apply (rule exI[of _ "\<lambda>a b. a = Fruition \<and> b = Grief"])
  by (auto split: moral_state.split)

lemma a_will_opposed_to_an_actual_evil_can_preserve_a_good_in_its_very_dissent:
  fixes opposesEvil grieves ordered fulfilled :: "'t \<Rightarrow> bool"
  assumes "opposesEvil sufferer" "grieves sufferer" "\<And>t. opposesEvil t \<Longrightarrow> ordered t"
    "\<And>t. grieves t \<Longrightarrow> \<not> fulfilled t"
  shows "(ordered sufferer \<and> \<not> fulfilled sufferer) \<and> \<not> (\<forall>t. \<not> fulfilled t \<longrightarrow> \<not> ordered t)"
  using assms by blast

lemma the_worst_injury_of_the_lesser_part_does_not_have_to_be_the_persons_worst_injury:
  "(\<exists>bodily intellectual :: bool \<Rightarrow> nat. (\<forall>x. bodily x \<le> bodily True) \<and> (\<forall>x. intellectual x \<le> intellectual True) \<and> bodily True < intellectual True) \<and>
   (\<exists>bodily intellectual :: bool \<Rightarrow> nat. (\<forall>x. bodily x \<le> bodily True) \<and> (\<forall>x. intellectual x \<le> intellectual True) \<and> intellectual True < bodily True)"
proof
  show "\<exists>bodily intellectual :: bool \<Rightarrow> nat. (\<forall>x. bodily x \<le> bodily True) \<and> (\<forall>x. intellectual x \<le> intellectual True) \<and> bodily True < intellectual True"
    by (rule exI[of _ "\<lambda>b. if b then 1 else 0"], rule exI[of _ "\<lambda>b. if b then 2 else 0"], auto)
  show "\<exists>bodily intellectual :: bool \<Rightarrow> nat. (\<forall>x. bodily x \<le> bodily True) \<and> (\<forall>x. intellectual x \<le> intellectual True) \<and> intellectual True < bodily True"
    by (rule exI[of _ "\<lambda>b. if b then 2 else 0"], rule exI[of _ "\<lambda>b. if b then 1 else 0"], auto)
qed

end
