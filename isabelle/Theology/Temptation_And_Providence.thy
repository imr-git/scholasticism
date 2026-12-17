theory Temptation_And_Providence
  imports Loss_Of_Original_Integrity
begin

lemma permission_to_be_tried_is_compatible_with_the_ability_to_resist:
  fixes exposedToTemptation canResist necessitatedToConsent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "exposedToTemptation person"
    "canResist person"
    "\<forall> p. canResist p \<longrightarrow> \<not> necessitatedToConsent p"
  shows "\<exists> p. exposedToTemptation p \<and> \<not> necessitatedToConsent p"
  using assms by blast

lemma one_trial_can_address_intellect_and_sense_through_different_objects:
  fixes addressesIntellect addressesSense :: "'s \<Rightarrow> bool"
    and promise fruit :: "'s"
  assumes "addressesIntellect promise"
    "addressesSense fruit"
    "promise \<noteq> fruit"
  shows "\<exists> s t. addressesIntellect s \<and> addressesSense t \<and> s \<noteq> t"
  using assms by blast

end
