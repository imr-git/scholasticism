theory Prudence_Integral_Parts
  imports Prudence_And_Its_Parts
begin

lemma experience_of_contingent_cases_requires_remembered_particulars:
  fixes experienced wellJudges :: "'p \<Rightarrow> bool"
    and remembers :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and person :: "'p"
  assumes "wellJudges person"
    "\<forall> p. wellJudges p \<longrightarrow> experienced p"
    "\<forall> p. experienced p \<longrightarrow> (\<exists> e f. remembers p e \<and> remembers p f \<and> e \<noteq> f)"
  shows "\<exists> e f. remembers person e \<and> remembers person f \<and> e \<noteq> f"
  using assms by blast

lemma practical_reasoning_depends_on_a_grasped_starting_point:
  fixes validPractical :: "'r \<Rightarrow> bool"
    and startsFrom :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
    and grasped :: "'p \<Rightarrow> bool"
    and inference :: "'r"
  assumes "validPractical inference"
    "\<forall> r. validPractical r \<longrightarrow> (\<exists> p. startsFrom r p \<and> grasped p)"
  shows "\<exists> p. grasped p"
  using assms by blast

lemma learning_from_an_experienced_person_extends_ones_access_to_cases:
  fixes encountered teaches learned :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and elder pupil :: "'p"
    and caseInPoint :: "'c"
  assumes "\<not> encountered pupil caseInPoint"
    "encountered elder caseInPoint"
    "teaches elder caseInPoint"
    "\<forall> c. encountered elder c \<longrightarrow> teaches elder c \<longrightarrow> learned pupil c"
  shows "learned pupil caseInPoint \<and> \<not> encountered pupil caseInPoint"
  using assms by blast

lemma a_sudden_case_can_admit_discovery_without_time_to_consult:
  fixes canConsult discoversFitting :: "'c \<Rightarrow> bool"
    and suddenCase :: "'c"
  assumes "\<not> canConsult suddenCase"
    "discoversFitting suddenCase"
  shows "\<not> (\<forall> c. discoversFitting c \<longrightarrow> canConsult c)"
  using assms by blast

lemma discursive_inquiry_contributes_to_sound_counsel:
  fixes counselsWell inquiresWell reasonsWell :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "counselsWell person"
    "\<forall> p. counselsWell p \<longrightarrow> inquiresWell p"
    "\<forall> p. inquiresWell p \<longrightarrow> reasonsWell p"
  shows "reasonsWell person"
  using assms by blast

lemma foresight_relates_a_present_option_to_a_distant_end:
  fixes nowAvailable :: "'a \<Rightarrow> bool"
    and tendsTo :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and expected :: "'e \<Rightarrow> bool"
    and means :: "'a"
    and endInView :: "'e"
  assumes "nowAvailable means"
    "expected endInView"
    "tendsTo means endInView"
  shows "\<exists> a e. nowAvailable a \<and> expected e \<and> tendsTo a e"
  using assms by blast

lemma praise_can_fail_its_purpose_in_a_particular_circumstance:
  fixes usuallyApt :: "'a \<Rightarrow> bool"
    and aptHere :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and praise :: "'a"
    and circumstance :: "'c"
  assumes "usuallyApt praise"
    "\<not> aptHere praise circumstance"
  shows "\<not> (\<forall> a. usuallyApt a \<longrightarrow> (\<forall> c. aptHere a c))"
  using assms by blast

lemma an_apparent_good_can_carry_a_defeating_evil:
  fixes appearsGood hiddenEvil safeMeans :: "'a \<Rightarrow> bool"
    and proposal :: "'a"
  assumes "appearsGood proposal"
    "hiddenEvil proposal"
    "\<forall> x. safeMeans x \<longrightarrow> \<not> hiddenEvil x"
  shows "appearsGood proposal \<and> \<not> safeMeans proposal"
  using assms by blast

end
