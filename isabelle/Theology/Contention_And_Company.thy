theory Contention_And_Company
  imports Flattery_And_Pleasure
begin

lemma contradicting_to_distress_the_speaker_defeats_affable_conversation:
  fixes aimsToDistress needlessGrief affable :: "'a \<Rightarrow> bool"
    and contradiction :: "'a"
  assumes "aimsToDistress contradiction"
    "\<forall> a. aimsToDistress a \<longrightarrow> needlessGrief a"
    "\<forall> a. affable a \<longrightarrow> \<not> needlessGrief a"
  shows "\<not> affable contradiction"
  using assms by blast

lemma the_species_and_the_added_motive_can_give_different_rankings_of_social_faults:
  fixes graverByKind graverInCase :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and contention flattery :: "'a"
  assumes "graverByKind contention flattery"
    "graverInCase flattery contention"
    "\<forall> a c. graverInCase a c \<longrightarrow> \<not> graverInCase c a"
  shows "\<not> (\<forall> a c. graverByKind a c \<longrightarrow> graverInCase a c)"
  using assms by blast

end
