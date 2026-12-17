theory Honor_And_Service
  imports Observance_And_Office
begin

lemma honor_intended_as_human_testimony_needs_an_outward_sign:
  fixes publicHonor mustBeManifested requiresOutwardSign :: "'a \<Rightarrow> bool"
    and honor :: "'a"
  assumes "publicHonor honor"
    "\<forall> a. publicHonor a \<longrightarrow> mustBeManifested a"
    "\<forall> a. mustBeManifested a \<longrightarrow> requiresOutwardSign a"
  shows "requiresOutwardSign honor"
  using assms by blast

lemma honor_for_a_particular_excellence_need_not_imply_superiority_in_every_respect:
  fixes excelsInOneRespect meritsHonor superiorOverall :: "'p \<Rightarrow> bool"
    and neighbor :: "'p"
  assumes "excelsInOneRespect neighbor"
    "\<forall> p. excelsInOneRespect p \<longrightarrow> meritsHonor p"
    "\<not> superiorOverall neighbor"
  shows "\<not> (\<forall> p. meritsHonor p \<longrightarrow> superiorOverall p)"
  using assms by blast

lemma full_and_participated_dominion_assign_distinct_kinds_of_service:
  fixes groundOfService :: "'a \<Rightarrow> 'r"
    and latria dulia :: "'a"
    and full participated :: "'r"
  assumes "groundOfService latria = full"
    "groundOfService dulia = participated"
    "full \<noteq> participated"
  shows "latria \<noteq> dulia"
  using assms by metis

lemma broad_human_reverence_extends_beyond_the_strict_use_of_dulia:
  fixes broadDulia strictDulia honorsTeacher :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "honorsTeacher act"
    "\<forall> a. honorsTeacher a \<longrightarrow> broadDulia a"
    "\<not> strictDulia act"
  shows "\<not> (\<forall> a. broadDulia a \<longrightarrow> strictDulia a)"
  using assms by blast

end
