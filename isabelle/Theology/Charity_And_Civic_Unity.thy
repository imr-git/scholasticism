theory Charity_And_Civic_Unity
  imports Charity_And_Strife
begin

lemma civil_peace_is_a_distinct_good_whose_rupture_has_a_distinct_object:
  fixes opposedGood :: "'f \<Rightarrow> 'g"
    and privateQuarrel civilRupture :: "'f"
    and privateAccord civicUnity :: "'g"
  assumes "opposedGood privateQuarrel = privateAccord"
    "opposedGood civilRupture = civicUnity"
    "privateAccord \<noteq> civicUnity"
  shows "privateQuarrel \<noteq> civilRupture"
  using assms by metis

lemma disagreement_alone_does_not_establish_opposition_to_the_common_good:
  fixes disputes intendsRupture seditious :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "disputes act"
    "\<not> intendsRupture act"
    "\<forall> a. seditious a \<longrightarrow> intendsRupture a"
  shows "disputes act \<and> \<not> seditious act"
  using assms by blast

end
