theory Aquinas_AppendixPurificationMeasure
  imports Aquinas_AppendixPurificationGrounds
begin

lemma bodily_passibility_would_imply_greater_pain_if_passibility_alone_ordered_suffering:
  fixes bodyPassibility soulPassibility bodyPain soulPain :: "nat"
  assumes "soulPassibility < bodyPassibility"
      "soulPassibility < bodyPassibility \<longrightarrow> soulPain < bodyPain"
  shows "\<not> bodyPain \<le> soulPain"
  using assms by auto

lemma a_measure_tied_only_to_the_fault_would_make_the_lowest_fault_receive_the_lowest_pain:
  fixes venial :: "'e"
    and gravity duePain :: "'e \<Rightarrow> nat"
  assumes "(\<forall> f. gravity venial \<le> gravity f)"
      "(\<forall> f g. gravity f \<le> gravity g \<longrightarrow> duePain f \<le> duePain g)"
  shows "(\<forall> f. duePain venial \<le> duePain f)"
  using assms by blast

lemma unchanged_guilt_would_bound_later_pain_if_the_same_debt_fixed_its_experienced_severity:
  fixes formerDebt laterDebt formerPain laterPain :: "nat"
  assumes "laterDebt \<le> formerDebt"
      "laterDebt \<le> formerDebt \<longrightarrow> laterPain \<le> formerPain"
  shows "\<not> formerPain < laterPain"
  using assms by auto

lemma the_comparison_attributed_to_augustine_includes_each_suffering_earthly_witnesses_can_conceive:
  fixes purgatorialPain ordinaryPain :: "'e"
    and severity :: "'e \<Rightarrow> nat"
    and conceivableInLife :: "'e \<Rightarrow> bool"
  assumes "conceivableInLife ordinaryPain"
      "(\<forall> x. conceivableInLife x \<longrightarrow> severity x < severity purgatorialPain)"
  shows "severity ordinaryPain \<noteq> severity purgatorialPain"
  using assms by (metis less_irrefl)

lemma the_argument_from_the_whole_soul_needs_a_rule_relating_extent_to_intensity:
  fixes soulPain bodilyPain :: "'e"
    and extent severity :: "'e \<Rightarrow> nat"
  assumes "extent bodilyPain < extent soulPain"
      "(\<forall> x y. extent x < extent y \<longrightarrow> severity x < severity y)"
  shows "severity bodilyPain < severity soulPain"
  using assms by blast

lemma increased_perception_can_reverse_the_ranking_based_on_passibility:
  fixes separated embodied :: "'e"
    and passibility perception pain :: "'e \<Rightarrow> nat"
  assumes "passibility separated < passibility embodied"
      "perception embodied < perception separated"
      "(\<forall> x y. perception x < perception y \<longrightarrow> pain x < pain y)"
  shows "passibility separated < passibility embodied \<and> pain embodied < pain separated"
  using assms by blast

lemma equal_blows_can_yield_unequal_suffering_in_subjects_differently_disposed:
  fixes first second :: "'e"
    and blows pain susceptibility :: "'e \<Rightarrow> nat"
  assumes "blows first = blows second"
      "susceptibility first < susceptibility second"
      "(\<forall> x y. blows x = blows y \<longrightarrow> susceptibility x < susceptibility y \<longrightarrow> pain x < pain y)"
  shows "blows first = blows second \<and> pain first < pain second"
  using assms by blast

lemma the_objector_infers_acceptance_from_conformity_to_the_divine_will:
  fixes soul :: "'e"
    and punishment :: "'f"
    and wills :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and divinelyWilled :: "'f \<Rightarrow> bool"
    and rightHeart :: "'e \<Rightarrow> bool"
  assumes "rightHeart soul"
      "divinelyWilled punishment"
      "(\<forall> x y. rightHeart x \<longrightarrow> divinelyWilled y \<longrightarrow> wills x y)"
  shows "wills soul punishment"
  using assms by blast

lemma choice_of_an_end_can_extend_to_a_known_indispensable_means:
  fixes soul :: "'e"
    and glory purification :: "'f"
    and willsAccepts :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and knowsIndispensable :: "'e \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "willsAccepts soul glory"
      "knowsIndispensable soul purification glory"
      "(\<forall> x y z. willsAccepts x z \<longrightarrow> knowsIndispensable x y z \<longrightarrow> willsAccepts x y)"
  shows "willsAccepts soul purification"
  using assms by blast

lemma a_petition_for_release_counts_against_desiring_the_penalty_for_its_own_sake:
  fixes petitioner :: "'e"
    and asksRelease welcomesPainForItself :: "'e \<Rightarrow> bool"
  assumes "asksRelease petitioner"
      "(\<forall> x. welcomesPainForItself x \<longrightarrow> \<not> asksRelease x)"
  shows "\<not> welcomesPainForItself petitioner"
  using assms by blast

lemma the_objection_makes_an_instigator_the_later_executor_of_penalty:
  fixes demon :: "'e"
    and venialFault :: "'f"
    and instigates laterTormentsFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "instigates demon venialFault"
      "(\<forall> x y. instigates x y \<longrightarrow> laterTormentsFor x y)"
  shows "(\<exists> x. laterTormentsFor x venialFault)"
  using assms by blast

lemma the_argument_from_job_requires_the_same_causes_before_and_after_death:
  fixes adversary :: "'e"
    and trial :: "'f"
    and causesInLife causesAfterDeath :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "causesInLife adversary trial"
      "(\<forall> x y. causesInLife x y \<longrightarrow> causesAfterDeath x y)"
  shows "(\<exists> x. causesAfterDeath x trial)"
  using assms by blast

lemma victory_is_incompatible_with_later_subjection_to_the_defeated_enemy_under_the_justice_premise:
  fixes elect demon :: "'e"
    and defeated subjectToForPunishment :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "defeated elect demon"
      "(\<forall> x y. defeated x y \<longrightarrow> \<not> subjectToForPunishment x y)"
  shows "\<not> subjectToForPunishment elect demon"
  using assms by blast

end
