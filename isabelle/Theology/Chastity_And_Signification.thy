theory Chastity_And_Signification
  imports Intoxication_And_Responsibility
begin

lemma chastity_is_classified_by_its_ordering_of_desire:
  fixes measuresDesire preservesReason goodAsVirtuous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "measuresDesire act"
    "\<forall> a. measuresDesire a \<longrightarrow> preservesReason a"
    "\<forall> a. preservesReason a \<longrightarrow> goodAsVirtuous a"
  shows "goodAsVirtuous act"
  using assms by blast

lemma the_spiritual_use_of_chastity_extends_beyond_its_proper_bodily_matter:
  fixes faithfulAttachment spiritualChastity bodilyMatter :: "'a \<Rightarrow> bool"
    and faith :: "'a"
  assumes "faithfulAttachment faith"
    "\<forall> a. faithfulAttachment a \<longrightarrow> spiritualChastity a"
    "\<not> bodilyMatter faith"
  shows "\<exists> a. spiritualChastity a \<and> \<not> bodilyMatter a"
  using assms by blast

lemma different_operations_and_ends_differentiate_chastity_from_abstinence:
  fixes properEnd :: "'v \<Rightarrow> 'e"
    and abstinence chastity :: "'v"
    and sustenance generation :: "'e"
  assumes "properEnd abstinence = sustenance"
    "properEnd chastity = generation"
    "sustenance \<noteq> generation"
  shows "abstinence \<noteq> chastity"
  using assms by metis

lemma reserve_about_outward_signs_can_express_a_circumstance_of_chastity:
  fixes outwardSign governedByReserve orderedToChastity :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "outwardSign gesture"
    "governedByReserve gesture"
    "\<forall> a. outwardSign a \<longrightarrow> governedByReserve a \<longrightarrow> orderedToChastity a"
  shows "orderedToChastity gesture"
  using assms by blast

end
