theory Observance_And_Office
  imports Piety_And_Relations
begin

lemma particular_responsibility_can_ground_observance_beyond_parenthood:
  fixes directsParticularGood hasOffice owedObservance :: "'p \<Rightarrow> bool"
    and teacher :: "'p"
  assumes "directsParticularGood teacher"
    "\<forall> p. directsParticularGood p \<longrightarrow> hasOffice p"
    "\<forall> p. hasOffice p \<longrightarrow> owedObservance p"
  shows "owedObservance teacher"
  using assms by blast

lemma excellence_of_station_and_work_of_governance_ground_different_debts:
  fixes distinguishedStation governs owedHonor owedService :: "'p \<Rightarrow> bool"
    and holder :: "'p"
  assumes "distinguishedStation holder"
    "governs holder"
    "\<forall> p. distinguishedStation p \<longrightarrow> owedHonor p"
    "\<forall> p. governs p \<longrightarrow> owedService p"
  shows "owedHonor holder \<and> owedService holder"
  using assms by blast

lemma serving_an_official_for_the_country_can_belong_to_piety:
  fixes servesOfficial :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and promotesCommonGood belongsToCivicPiety :: "'a \<Rightarrow> bool"
    and work :: "'a"
    and officer :: "'p"
  assumes "servesOfficial work officer"
    "promotesCommonGood work"
    "\<forall> a. promotesCommonGood a \<longrightarrow> belongsToCivicPiety a"
  shows "\<exists> a. servesOfficial a officer \<and> belongsToCivicPiety a"
  using assms by blast

end
