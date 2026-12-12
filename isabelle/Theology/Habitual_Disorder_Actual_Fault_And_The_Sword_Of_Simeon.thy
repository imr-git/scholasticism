theory Habitual_Disorder_Actual_Fault_And_The_Sword_Of_Simeon
  imports Lombard_Sanctification_And_Divine_Agency_Arguments Sin_Disordered_Appetite_And_Privative_Ignorance The_Time_And_Subject_Of_The_Virgins_Sanctification
begin

lemma the_persistence_of_bodily_penalties_implies_persistence_of_the_fomes_if_all_penalties_of_the_fall_remain_together:
  fixes death fomes :: "'d"
    and mary :: "'p"
    and penalty :: "'d \<Rightarrow> bool"
    and bears :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "penalty death \<and> penalty fomes"
    "bears mary death"
    "\<forall> p a b. penalty a \<longrightarrow> penalty b \<longrightarrow> bears p a \<longrightarrow> bears p b"
  shows "bears mary fomes"
  using assms by blast

lemma the_passible_body_of_the_son_provides_a_comparison_for_mortality_without_an_unruly_appetite:
  fixes appetite body :: "'m"
    and underReason obeys passible rebellious :: "'m \<Rightarrow> bool"
  assumes "underReason appetite"
    "\<forall> m. underReason m \<longrightarrow> obeys m"
    "passible body \<and> \<not> underReason body"
    "\<forall> m. obeys m \<longrightarrow> \<not> rebellious m"
  shows "(passible body \<and> \<not> rebellious appetite) \<and> appetite \<noteq> body"
proof -
  note contrast = natural_obedience_of_sensitive_appetite_to_reason_differs_from_the_bodys_exposure_to_suffering[where appetite=appetite and bodilyProcess=body and subjectToReason=underReason and obeys=obeys and passible=passible, OF assms(1,2,3)]
  from contrast assms(4) show ?thesis by blast
qed

lemma pauls_strength_perfected_in_weakness_supports_the_retention_of_weakness_if_its_opportunity_is_always_required_for_perfection:
  fixes paul mary :: "'p"
    and occasion perfected :: "'p \<Rightarrow> bool"
  assumes "occasion paul \<and> perfected paul"
    "perfected mary"
    "\<forall> p q. occasion p \<longrightarrow> perfected p \<longrightarrow> perfected q \<longrightarrow> occasion q"
  shows "occasion mary"
  using assms by blast

lemma an_occasion_of_virtue_in_paul_need_not_be_a_necessary_cause_of_virtue_in_mary:
  fixes paul mary :: "'p"
    and weak abundant perfect :: "'p \<Rightarrow> bool"
  assumes "weak paul \<and> perfect paul"
    "abundant mary"
    "\<forall> p. abundant p \<longrightarrow> perfect p"
    "\<not> weak mary"
  shows "(weak paul \<and> perfect paul) \<and> (perfect mary \<and> \<not> weak mary) \<and> \<not> (\<forall> p. perfect p \<longrightarrow> weak p)"
  using assms by blast

lemma the_inference_from_damascenes_later_purgation_depends_on_exhausting_its_objects_by_fault_and_the_fomes:
  fixes mary :: "'p"
    and purified actualFault hasFomes :: "'p \<Rightarrow> bool"
  assumes "purified mary"
    "\<not> actualFault mary"
    "\<forall> p. purified p \<longrightarrow> actualFault p \<or> hasFomes p"
  shows "hasFomes mary"
  using assms by blast

lemma an_angel_purified_without_moral_impurity_distinguishes_a_preparation_of_the_mind_from_removal_of_the_fomes:
  fixes angelic preparation conception :: "'e"
    and purifies gathersMind removesFault removesFomes :: "'e \<Rightarrow> bool"
  assumes "purifies angelic \<and> \<not> removesFault angelic"
    "gathersMind preparation"
    "\<forall> e. gathersMind e \<longrightarrow> purifies e"
    "removesFomes conception"
  shows "(purifies preparation \<and> removesFomes conception) \<and> \<not> (\<forall> e. purifies e \<longrightarrow> removesFault e)"
  using assms by blast

lemma the_song_of_songs_excludes_a_fomes_counted_as_a_stain_under_its_marian_application:
  fixes mary :: "'p"
    and spotlessBeloved stained hasFomes :: "'p \<Rightarrow> bool"
  assumes "spotlessBeloved mary"
    "\<forall> p. spotlessBeloved p \<longrightarrow> \<not> stained p"
    "\<forall> p. hasFomes p \<longrightarrow> stained p"
  shows "\<not> hasFomes mary"
  using assms by blast

lemma the_retained_fomes_implies_a_venial_fault_only_if_it_issues_in_a_motion_anticipating_reason:
  fixes mary :: "'p"
    and habit motion venial :: "'p \<Rightarrow> bool"
  assumes "habit mary"
    "\<forall> p. habit p \<longrightarrow> motion p"
    "\<forall> p. motion p \<longrightarrow> venial p"
  shows "venial mary"
  using assms by blast

lemma providential_prevention_of_every_unruly_motion_can_leave_the_disposition_present_in_the_earlier_stage:
  fixes early later :: "'s"
    and present motion removed prevented :: "'s \<Rightarrow> bool"
  assumes "present early"
    "prevented early"
    "\<forall> s. prevented s \<longrightarrow> \<not> motion s"
    "removed later"
    "\<forall> s. removed s \<longrightarrow> \<not> present s"
  shows "(present early \<and> \<not> motion early) \<and> \<not> present later \<and> \<not> (\<forall> s. present s \<longrightarrow> motion s)"
proof -
  note stages = restraint_of_a_disposition_and_its_removal_are_distinct[where early=early and later=later and dispositionPresent=present and issuesInFault=motion and removed=removed, OF assms(1) _ assms(4,5)]
  from stages assms(2,3) show ?thesis by blast
qed

lemma simeons_sword_implies_fault_if_marys_perplexity_at_the_passion_is_read_as_doubt_of_faith:
  fixes mary :: "'p"
    and perplexed doubtsFaith sins :: "'p \<Rightarrow> bool"
  assumes "perplexed mary"
    "\<forall> p. perplexed p \<longrightarrow> doubtsFaith p"
    "\<forall> p. doubtsFaith p \<longrightarrow> sins p"
  shows "sins mary"
  using assms by blast

lemma the_sword_as_grief_or_wonder_is_compatible_with_faith_under_aquinass_restriction_of_the_doubt_reading:
  fixes mary :: "'p"
    and grieves considers signsUnderstand faith unbelief :: "'p \<Rightarrow> bool"
  assumes "grieves mary \<and> considers mary"
    "\<forall> p. considers p \<longrightarrow> signsUnderstand p"
    "faith mary"
    "\<forall> p. faith p \<longrightarrow> \<not> unbelief p"
  shows "(grieves mary \<and> signsUnderstand mary \<and> \<not> unbelief mary) \<and> \<not> (\<forall> p. considers p \<longrightarrow> unbelief p)"
  using assms by blast

lemma chrysostoms_attribution_of_vainglory_yields_actual_fault_when_read_as_a_judgment_of_marys_intention:
  fixes mary :: "'p"
    and act :: "'e"
    and attributed trulyVain :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and faults :: "'p \<Rightarrow> bool"
  assumes "attributed mary act"
    "\<forall> p e. attributed p e \<longrightarrow> trulyVain p e"
    "\<forall> p e. trulyVain p e \<longrightarrow> faults p"
  shows "faults mary"
  using assms by blast

lemma checking_a_public_appearance_of_vainglory_can_leave_the_mothers_own_motive_innocent:
  fixes request :: "'e"
    and maySeemVain checked actuallyVain :: "'e \<Rightarrow> bool"
  assumes "maySeemVain request"
    "\<forall> e. maySeemVain e \<longrightarrow> checked e"
    "\<not> actuallyVain request"
  shows "(checked request \<and> \<not> actuallyVain request) \<and> \<not> (\<forall> e. checked e \<longrightarrow> actuallyVain e)"
  using assms by blast

lemma augustines_exception_in_the_question_of_sins_uses_the_sinlessness_of_the_one_whom_mary_bore:
  fixes mary child :: "'p"
    and bears :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and sinless abundantGrace exemptFromQuestion :: "'p \<Rightarrow> bool"
  assumes "bears mary child"
    "sinless child"
    "\<forall> p q. bears p q \<longrightarrow> sinless q \<longrightarrow> abundantGrace p"
    "\<forall> p. abundantGrace p \<longrightarrow> exemptFromQuestion p"
  shows "abundantGrace mary \<and> exemptFromQuestion mary"
  using assms by blast
lemma the_affirmative_text_of_the_counterauthority_supplies_a_marian_inference_that_the_interrogative_text_leaves_open:
  fixes mary child :: "'p" and printed scholastic :: "'r"
    and bears :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and sinless abundant exempt :: "'p \<Rightarrow> bool"
    and reserves asks affirms :: "'r \<Rightarrow> bool"
  assumes birth: "bears mary child" and sinlessChild: "sinless child"
    and wording: "\<forall>r. affirms r \<longrightarrow> (\<forall>p q. bears p q \<longrightarrow> sinless q \<longrightarrow> abundant p)"
    and honor: "\<forall>p. abundant p \<longrightarrow> exempt p"
    and common: "reserves printed \<and> reserves scholastic" and question: "asks printed"
    and scope: "\<forall>r. asks r \<longrightarrow> \<not> affirms r" and positive: "affirms scholastic"
  shows "(abundant mary \<and> exempt mary) \<and>
    (reserves printed \<and> \<not> affirms printed \<and> printed \<noteq> scholastic) \<and>
    \<not> (\<forall>r. reserves r \<longrightarrow> affirms r)"
proof -
  note witnesses = the_question_about_the_measure_of_grace_and_the_affirmative_marian_reading_share_the_exception_but_differ_about_the_inference[where openQuestion=printed and affirmative=scholastic and reserves=reserves and raisesQuestion=asks and infersAdditionalGift=affirms, OF common question scope positive]
  have premise: "\<forall>p q. bears p q \<longrightarrow> sinless q \<longrightarrow> abundant p" using wording positive by blast
  note result = augustines_exception_in_the_question_of_sins_uses_the_sinlessness_of_the_one_whom_mary_bore[where mary=mary and child=child and bears=bears and sinless=sinless and abundantGrace=abundant and exemptFromQuestion=exempt, OF birth sinlessChild premise honor]
  show ?thesis using witnesses result scope question by blast
qed


end
