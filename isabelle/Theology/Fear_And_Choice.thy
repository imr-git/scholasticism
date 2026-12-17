theory Fear_And_Choice
  imports Martyrdom_And_Witness
begin

lemma fear_fitting_a_reasoned_order_of_avoidance_need_not_be_disordered:
  fixes fittingFear feared disordered :: "'a \<Rightarrow> bool"
    and prudentialCaution :: "'a"
  assumes "feared prudentialCaution"
    "fittingFear prudentialCaution"
    "\<forall> a. fittingFear a \<longrightarrow> \<not> disordered a"
  shows "\<exists> a. feared a \<and> \<not> disordered a"
  using assms by blast

lemma fear_has_a_broader_extension_than_cowardice_properly_opposed_to_fortitude:
  fixes fear concernsMortalDanger cowardiceProper :: "'a \<Rightarrow> bool"
    and otherFear :: "'a"
  assumes "fear otherFear"
    "\<not> concernsMortalDanger otherFear"
    "\<forall> a. cowardiceProper a \<longrightarrow> concernsMortalDanger a"
  shows "\<exists> a. fear a \<and> \<not> cowardiceProper a"
  using assms by blast

lemma unconsented_fear_is_distinguished_from_a_grave_deliberate_choice:
  fixes sensoryFear deliberateConsent graveThroughConsent :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "sensoryFear movement"
    "\<not> deliberateConsent movement"
    "\<forall> a. graveThroughConsent a \<longrightarrow> deliberateConsent a"
  shows "\<exists> a. sensoryFear a \<and> \<not> graveThroughConsent a"
  using assms by blast

lemma accepting_a_lesser_loss_to_avoid_a_graver_evil_can_be_rational:
  fixes worseThan :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and reasonableToPreferLossOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and death propertyLoss :: "'e"
  assumes "worseThan death propertyLoss"
    "\<forall> a c. worseThan a c \<longrightarrow> reasonableToPreferLossOf c a"
  shows "reasonableToPreferLossOf propertyLoss death"
  using assms by blast

end
