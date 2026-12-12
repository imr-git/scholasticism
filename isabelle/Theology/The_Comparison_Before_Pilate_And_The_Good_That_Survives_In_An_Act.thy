theory The_Comparison_Before_Pilate_And_The_Good_That_Survives_In_An_Act
  imports Common_Liability_And_Unequal_Disorders The_Distinct_Agents_And_Epistemic_Conditions_In_The_Accounts Aquinas_OppositionPrivationAndTheLimitsOfAFirstEvil
begin

lemma a_strict_comparison_allows_a_zero_lower_term_until_pilates_own_liability_is_supplied:
  shows "(\<exists> lesser greater :: nat. lesser < greater \<and> lesser = 0) \<and>
    (\<exists> lesser greater :: nat. lesser < greater \<and> 0 < lesser)"
  proof
    show "\<exists> lesser greater :: nat. lesser < greater \<and> lesser = 0"
      by (rule exI[where x=0], rule exI[where x=1], simp)
    show "\<exists> lesser greater :: nat. lesser < greater \<and> 0 < lesser"
      by (rule exI[where x=1], rule exI[where x=2], simp)
  qed

lemma unequal_faults_in_john_do_not_depend_on_identifying_every_handing_over_with_one_act:
  fixes recipient :: "'a \<Rightarrow> 'p" and atFault :: "'p \<Rightarrow> bool" and gravity :: "'p \<Rightarrow> nat"
  assumes "recipient first = chief" "recipient second = pilate" "chief \<noteq> pilate"
    "atFault pilate \<and> atFault deliverer" "gravity pilate < gravity deliverer"
  shows "first \<noteq> second \<and> (atFault pilate \<and> atFault deliverer) \<and>
    \<not> (\<forall> x y. atFault x \<longrightarrow> atFault y \<longrightarrow> gravity x = gravity y)"
  proof -
    have acts: "first \<noteq> second" using the_person_who_hands_someone_to_an_intermediary_need_not_be_the_direct_donor_to_the_final_recipient[where recipient=recipient and first=first and followingAct=second and leaders=chief and pilate=pilate] assms(1-3) by blast
    have compared: "(atFault pilate \<and> atFault deliverer) \<and> \<not> (\<forall> x y. atFault x \<longrightarrow> atFault y \<longrightarrow> gravity x = gravity y)"
      using christs_comparison_before_pilate_yields_two_wrongdoing_agents_whose_faults_are_unequal[where pilate=pilate and deliverer=deliverer and atFault=atFault and gravity=gravity] assms(4,5) by blast
    from acts compared show ?thesis by blast
  qed

lemma a_surviving_disordered_choice_requires_some_good_in_its_subject:
  fixes existsAt disordered retains :: "'a \<Rightarrow> 't \<Rightarrow> bool"
  assumes good: "\<forall> a t. existsAt a t \<longrightarrow> retains a t" and subject: "\<forall> a t. disordered a t \<longrightarrow> existsAt a t"
  shows "(\<not> retains act time \<longrightarrow> \<not> existsAt act time \<and> \<not> disordered act time) \<and>
    (disordered act time \<longrightarrow> existsAt act time \<and> retains act time)"
  proof
    show "\<not> retains act time \<longrightarrow> \<not> existsAt act time \<and> \<not> disordered act time"
      using complete_destruction_of_the_subject_would_remove_the_privative_evil_along_with_every_remaining_good[where bearer=act and finalStage=time and existsAt=existsAt and corruptAt=disordered and goodAt=retains] good subject by blast
    show "disordered act time \<longrightarrow> existsAt act time \<and> retains act time" using good subject by blast
  qed

lemma equal_weight_per_breach_is_compatible_with_unequal_aggregates_in_ciceros_example:
  fixes weight additional :: nat
  assumes "0 < weight" "0 < additional"
  shows "weight < weight + additional * weight \<and> (\<exists> each :: bool \<Rightarrow> nat. each True = each False \<and> each False = weight)"
  proof
    show "weight < weight + additional * weight" using assms by simp
    show "\<exists> each :: bool \<Rightarrow> nat. each True = each False \<and> each False = weight" by (rule exI[where x="\<lambda>_. weight"], simp)
  qed

end
