theory Clemency_And_Meekness
  imports Incontinence_And_Deliberation
begin

lemma meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes:
  fixes proximateObject :: "'v \<Rightarrow> 'o"
    and contributesTo :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and meekness clemency :: "'v"
    and outcome :: "'e"
  assumes "proximateObject meekness \<noteq> proximateObject clemency"
    "contributesTo meekness outcome \<and> contributesTo clemency outcome"
  shows "\<exists> e. contributesTo meekness e \<and> contributesTo clemency e \<and> meekness \<noteq> clemency"
  using assms by metis

lemma diminution_is_virtuous_when_it_tracks_right_reason:
  fixes fitsReason rightlyModerates commendable :: "'a \<Rightarrow> bool"
    and mitigation :: "'a"
  assumes "fitsReason mitigation"
    "\<forall> a. fitsReason a \<longrightarrow> rightlyModerates a"
    "\<forall> a. rightlyModerates a \<longrightarrow> commendable a"
  shows "commendable mitigation"
  using assms by blast

lemma virtues_concerning_penalty_and_anger_can_share_temperances_mode:
  fixes moderatesImpetus alliedToTemperance :: "'v \<Rightarrow> bool"
    and clemency meekness :: "'v"
  assumes "moderatesImpetus clemency"
    "moderatesImpetus meekness"
    "\<forall> v. moderatesImpetus v \<longrightarrow> alliedToTemperance v"
  shows "alliedToTemperance clemency \<and> alliedToTemperance meekness"
  using assms by blast

lemma removing_an_obstacle_to_good_does_not_make_a_virtue_supreme_simply:
  fixes avertsHarm directlyUnitesToHighestGood highestSimply :: "'v \<Rightarrow> bool"
    and clemency :: "'v"
  assumes "avertsHarm clemency"
    "\<not> directlyUnitesToHighestGood clemency"
    "\<forall> v. highestSimply v \<longrightarrow> directlyUnitesToHighestGood v"
  shows "\<exists> v. avertsHarm v \<and> \<not> highestSimply v"
  using assms by blast

end
