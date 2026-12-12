theory Pride_And_Its_Causality
  imports Humility_And_Aspiration
begin

lemma aspiration_above_ones_due_measure_conflicts_with_right_reason:
  fixes exceedsDueExcellence proportionate rightReason :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "exceedsDueExcellence desire"
    "\<forall> a. exceedsDueExcellence a \<longrightarrow> \<not> proportionate a"
    "\<forall> a. rightReason a \<longrightarrow> proportionate a"
  shows "\<not> rightReason desire"
  using assms by blast

lemma possible_pride_in_every_kind_does_not_make_every_instance_proud:
  "\<exists>prideIn :: bool \<Rightarrow> bool \<Rightarrow> bool.
    (\<forall>k. \<exists>occasion. prideIn k occasion) \<and> \<not> (\<forall>k occasion. prideIn k occasion)"
  by (intro exI[where x="\<lambda>(k :: bool) (occasion :: bool). occasion"]) auto

lemma an_intellectual_desire_of_excellence_can_share_the_arduous_object:
  fixes desiresDifficultExcellence broadIrascible bodilyPassion :: "'a \<Rightarrow> bool"
    and aspiration :: "'a"
  assumes "desiresDifficultExcellence aspiration"
    "\<forall> a. desiresDifficultExcellence a \<longrightarrow> broadIrascible a"
    "\<not> bodilyPassion aspiration"
  shows "\<exists> a. broadIrascible a \<and> \<not> bodilyPassion a"
  using assms by blast

lemma a_real_gift_can_be_misjudged_as_to_its_source:
  fixes possessed received claimsSelfOrigin :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "possessed gift"
    "received gift"
    "claimsSelfOrigin gift"
  shows "\<exists> g. possessed g \<and> received g \<and> claimsSelfOrigin g"
  using assms by blast

lemma an_unconsented_proud_movement_lacks_a_condition_of_deliberate_contempt:
  fixes proudMovement rationalConsent deliberateContempt :: "'a \<Rightarrow> bool"
    and impulse :: "'a"
  assumes "proudMovement impulse"
    "\<not> rationalConsent impulse"
    "\<forall> a. deliberateContempt a \<longrightarrow> rationalConsent a"
  shows "\<exists> a. proudMovement a \<and> \<not> deliberateContempt a"
  using assms by blast

lemma the_rank_assigned_to_pride_depends_on_aversion_as_a_formal_principle:
  fixes directAversion formallyGrave :: "'a \<Rightarrow> bool"
    and pride :: "'a"
  assumes "directAversion pride"
    "\<forall> a. directAversion a \<longrightarrow> formallyGrave a"
  shows "\<exists> a. directAversion a \<and> formallyGrave a"
  using assms by blast

lemma priority_in_the_order_of_aversion_is_distinct_from_priority_in_time:
  fixes firstByForm firstInTime :: "'a \<Rightarrow> bool"
    and cause :: "'a"
  assumes "firstByForm cause"
    "\<not> firstInTime cause"
  shows "\<not> (\<forall> a. firstByForm a \<longrightarrow> firstInTime a)"
  using assms by blast

lemma a_common_influence_can_be_classified_outside_the_list_of_particular_capital_vices:
  fixes generallyInfluential listedAsSubordinateCapital :: "'v \<Rightarrow> bool"
    and pride :: "'v"
  assumes "generallyInfluential pride"
    "\<not> listedAsSubordinateCapital pride"
  shows "\<exists> v. generallyInfluential v \<and> \<not> listedAsSubordinateCapital v"
  using assms by blast

end
