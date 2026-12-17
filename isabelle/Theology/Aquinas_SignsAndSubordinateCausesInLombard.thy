theory Aquinas_SignsAndSubordinateCausesInLombard
  imports Aquinas_HeavenlyGoodsMercyAndTheComparisonOfPersons
begin

lemma an_eclipse_can_have_two_distinct_true_causes_without_giving_the_divine_will_a_prior_cause:
  fixes will proximate conjecture eclipse :: "'kind"
    and causes prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. \<not> prior x will"
    "\<forall> x y. causes x y \<longrightarrow> prior x y"
    "causes will eclipse"
    "causes proximate eclipse"
    "\<not> causes conjecture eclipse"
    "proximate \<noteq> will"
  shows "(\<exists> x y. x \<noteq> y \<and> causes x eclipse \<and> causes y eclipse) \<and> \<not> (\<forall> x. causes x eclipse \<longrightarrow> x = will \<or> causes x will)"
  using a_true_proximate_cause_of_an_event_does_not_exclude_its_higher_cause_while_a_false_conjecture_explains_neither[where will=will and proximate=proximate and conjecture=conjecture and eclipse=eclipse and causes=causes and prior=prior, OF assms] by blast

lemma multiple_signs_can_truthfully_bear_the_name_of_one_will_without_identifying_any_sign_with_that_will:
  fixes precept counsel will :: "'kind"
    and eternal calledWill :: "'kind \<Rightarrow> bool"
    and signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "signifies precept will"
    "signifies counsel will"
    "\<not> eternal precept"
    "\<not> eternal counsel"
    "eternal will"
    "precept \<noteq> counsel"
    "\<forall> x. signifies x will \<longrightarrow> calledWill x"
  shows "(calledWill precept \<and> calledWill counsel \<and> precept \<noteq> will \<and> counsel \<noteq> will) \<and> (\<exists> x y. x \<noteq> y \<and> signifies x will \<and> signifies y will)"
  using two_distinct_temporal_signs_can_bear_the_plural_name_of_wills_while_both_signify_one_good_pleasure[where precept=precept and counsel=counsel and will=will and eternal=eternal and signifies=signifies, OF assms(1-6)] assms(1,2,7) by blast

end
