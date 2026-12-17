theory The_Truth_Of_Judgment_And_The_Two_Offices_Of_Prudence
  imports Moral_Virtue_Mean Prudence_In_Action
begin

lemma a_false_speculative_judgment_is_either_a_false_affirmation_or_a_false_negation:
  fixes actualState verdict :: bool
  shows "verdict \<noteq> actualState \<longleftrightarrow> (verdict = True \<and> actualState = False) \<or> (verdict = False \<and> actualState = True)"
  by (cases actualState; cases verdict; simp)

lemma an_object_that_measures_a_judgment_can_end_the_proposed_regress_of_virtues:
  fixes measures :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and virtue :: "'a \<Rightarrow> bool"
  assumes object: "measures thing verdict" and external: "\<not> virtue thing"
    and immediate: "\<forall>x. measures x verdict \<longrightarrow> x = thing"
  shows "(\<exists>x. measures x verdict) \<and> \<not> (\<exists>v. virtue v \<and> measures v verdict)"
proof -
  have stops: "\<not> (\<exists>v. virtue v \<and> measures v verdict)"
  proof
    assume start: "\<exists>v. virtue v \<and> measures v verdict"
    then obtain v where kind: "virtue v" and standard: "measures v verdict" by blast
    have "v=thing" by (rule immediate[rule_format, OF standard])
    with kind external show False by simp
  qed
  have has: "\<exists>x. measures x verdict" by (rule exI[of _ thing], rule object)
  from has stops show ?thesis by (rule conjI)
qed

lemma practical_judgment_can_measure_appetite_while_it_is_itself_measured_by_the_thing:
  fixes object verdict appetite mistaken followsMistake :: "'d"
  assumes truth: "verdict = object" and right: "appetite = verdict"
    and error: "mistaken \<noteq> object" and follows: "followsMistake = mistaken"
  shows "appetite = object \<and> followsMistake \<noteq> object \<and> \<not> (\<forall>j a. a=j \<longrightarrow> a=object)"
proof -
  have fits: "appetite=object" by (rule the_same_rule_measures_reason_and_appetite_differently[OF truth right])
  have counter: "\<not> (\<forall>j a. a=j \<longrightarrow> a=object)"
  proof
    assume every: "\<forall>j a. a=j \<longrightarrow> a=object"
    have "mistaken=object" using every[rule_format, of mistaken mistaken] by simp
    with error show False by contradiction
  qed
  from fits follows error counter show ?thesis by simp
qed

lemma art_is_a_counterinstance_to_a_universal_denial_of_a_mean_in_intellectual_virtue:
  fixes intellectual hasMean :: "'h \<Rightarrow> bool"
  assumes "intellectual art" "hasMean art"
  shows "(\<exists>h. intellectual h \<and> hasMean h) \<and> \<not> (\<forall>h. intellectual h \<longrightarrow> \<not> hasMean h)"
  using assms by blast

lemma jointly_understood_contraries_do_not_make_opposed_judgments_jointly_true:
  fixes grasped :: "'c \<Rightarrow> bool" and actualState :: bool
  assumes "grasped positive \<and> grasped contrary"
  shows "(grasped positive \<and> grasped contrary) \<and> \<not> (True=actualState \<and> False=actualState) \<and> (True=actualState \<or> False=actualState)"
  using assms by (cases actualState; simp)

lemma correctly_judging_what_serves_a_corrupt_end_does_not_supply_agreement_with_right_desire:
  fixes suited judgedSuited prudent :: "'a \<Rightarrow> 'g \<Rightarrow> bool" and goodEnd :: "'g \<Rightarrow> bool"
  assumes accurate: "judgedSuited act goal \<longleftrightarrow> suited act goal" and fits: "suited act goal"
    and wrong: "\<not> goodEnd goal" and aim: "\<forall>a g. prudent a g \<longrightarrow> goodEnd g"
  shows "(judgedSuited act goal \<and> suited act goal) \<and> \<not> prudent act goal \<and>
    \<not> (\<forall>a g. judgedSuited a g \<longrightarrow> suited a g \<longrightarrow> prudent a g)"
proof -
  have test: "suited act goal \<and> \<not> prudent act goal"
    by (rule skill_in_choosing_means_to_a_bad_end_is_not_complete_prudence[where suitedTo=suited and goodEnd=goodEnd and trulyPrudentAt=prudent and means=act and endInView=goal, OF fits wrong aim])
  from test accurate show ?thesis by blast
qed

end
