theory Bodily_Vision_Inquiry_And_Assent_At_The_Annunciation
  imports Degrees_Of_Prophecy Predestination_Assent_And_The_Angelic_Messenger
begin

lemma ranking_intellectual_above_bodily_vision_in_isolation_would_settle_the_case_only_if_the_message_used_one_mode_alone:
  fixes best selected :: "'m \<Rightarrow> bool"
    and bodily :: "'m"
  assumes "\<not> best bodily"
    "\<forall> m. selected m \<longrightarrow> best m"
  shows "\<not> selected bodily"
  using assms by blast

lemma combining_an_outward_appearance_with_inward_illumination_blocks_the_exclusive_choice_between_them:
  fixes outward inward seesEssence :: "'e \<Rightarrow> bool"
    and encounter :: "'e"
  assumes "outward encounter \<and> inward encounter"
    "\<not> seesEssence encounter"
  shows "(outward encounter \<and> inward encounter \<and> \<not> seesEssence encounter) \<and> \<not> (\<forall> e. outward e \<longrightarrow> \<not> inward e)"
  using assms by blast

lemma josephs_dream_would_set_a_higher_standard_for_mary_only_if_ranks_of_faculties_fixed_ranks_of_appearances:
  fixes higherFaculty betterEncounter :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and dream sight :: "'m"
  assumes "higherFaculty dream sight"
    "\<forall> a b. higherFaculty a b \<longrightarrow> betterEncounter a b"
  shows "betterEncounter dream sight"
  using assms by blast

lemma greater_sensory_certainty_can_favor_a_visible_appearance_even_when_imagination_is_called_the_higher_faculty:
  fixes manifests :: "'m \<Rightarrow> 'p \<Rightarrow> bool"
    and clearer better higherFaculty :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and seen dream :: "'m"
    and content :: "'p"
  assumes "manifests seen content"
    "manifests dream content"
    "clearer seen dream"
    "\<forall> a b p. manifests a p \<longrightarrow> manifests b p \<longrightarrow> clearer a b \<longrightarrow> better a b"
    "higherFaculty dream seen"
  shows "higherFaculty dream seen \<and> better seen dream"
proof -
  have comparison: "better seen dream" by (rule when_the_truth_is_the_same_a_clearer_manifestation_better_attains_the_end[where manifests=manifests and clearer=clearer and betterForEnd=better and direct=seen and figurative=dream and truth=content, OF assms(1-4)])
  from comparison assms(5) show ?thesis by blast
qed

lemma an_argument_from_initial_disturbance_excludes_an_appearance_only_if_every_such_disturbance_is_decisive_harm:
  fixes startles unfitting :: "'e \<Rightarrow> bool"
    and scene :: "'e"
  assumes "startles scene"
    "\<forall> e. startles e \<longrightarrow> unfitting e"
  shows "unfitting scene"
  using assms by blast

lemma abrahams_fear_in_sleep_is_a_counterexample_to_locating_all_such_disturbance_in_bodily_appearances:
  fixes startled bodily reassured :: "'e \<Rightarrow> bool"
    and abraham mary :: "'e"
  assumes "startled abraham \<and> \<not> bodily abraham"
    "startled mary \<and> reassured mary"
  shows "(startled mary \<and> reassured mary) \<and> \<not> (\<forall> e. startled e \<longrightarrow> bodily e)"
  using assms by blast

lemma the_sermons_description_of_a_face_and_garment_supplies_evidence_for_a_visible_appearance:
  fixes radiantFace visibleGarment outward :: "'e \<Rightarrow> bool"
    and vision :: "'e"
  assumes "radiantFace vision \<and> visibleGarment vision"
    "\<forall> e. radiantFace e \<longrightarrow> visibleGarment e \<longrightarrow> outward e"
  shows "outward vision"
  using assms by blast

lemma the_order_of_dependence_and_the_order_of_teaching_coincide_only_under_a_further_rule:
  fixes causeOf taughtBefore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and child dignity :: "'p"
  assumes "causeOf child dignity"
    "\<forall> a b. causeOf a b \<longrightarrow> taughtBefore a b"
  shows "taughtBefore child dignity"
  using assms by blast

lemma attention_aroused_by_the_greeting_can_precede_the_assurance_even_though_the_dignity_praised_depends_on_the_child:
  fixes greeting instruction assurance :: "'e"
    and before :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and arousesWonder :: "'e \<Rightarrow> bool"
  assumes "arousesWonder greeting"
    "before greeting instruction"
    "before instruction assurance"
    "\<forall> a b c. before a b \<longrightarrow> before b c \<longrightarrow> before a c"
  shows "arousesWonder greeting \<and> before greeting assurance"
proof -
  have prior: "before greeting assurance" by (rule the_order_of_the_announcement_prepares_the_final_assent[where greeting=greeting and instruction=instruction and assurance=assurance and precedes=before, OF assms(2-4)])
  from assms(1) prior show ?thesis by blast
qed

lemma the_demand_to_give_proof_before_the_message_turns_on_treating_marys_question_as_disbelief:
  fixes asksHow disbelieves needsProofFirst :: "'q \<Rightarrow> bool"
    and question :: "'q"
  assumes "asksHow question"
    "\<forall> q. asksHow q \<longrightarrow> disbelieves q"
    "\<forall> q. disbelieves q \<longrightarrow> needsProofFirst q"
  shows "needsProofFirst question"
  using assms by blast

lemma inquiry_into_the_manner_of_a_promised_event_can_coexist_with_assent_to_its_occurrence:
  fixes asksHow accepts disbelieves :: "'q \<Rightarrow> bool"
    and mary :: "'q"
  assumes "asksHow mary"
    "accepts mary"
    "\<forall> q. accepts q \<longrightarrow> \<not> disbelieves q"
  shows "(asksHow mary \<and> accepts mary) \<and> \<not> (\<forall> q. asksHow q \<longrightarrow> disbelieves q)"
  using assms by blast

lemma an_example_of_a_lesser_extraordinary_birth_does_not_deductively_establish_every_greater_case:
  fixes smaller greater :: "'e \<Rightarrow> bool"
    and alternative :: "'e"
  assumes "smaller alternative \<and> \<not> greater alternative"
  shows "\<not> (\<forall> e. smaller e \<longrightarrow> greater e)"
  using assms by blast

lemma elizabeths_conception_can_serve_as_a_figure_while_the_argument_for_possibility_uses_divine_power:
  fixes occurred servesAsFigure withinPower possible :: "'e \<Rightarrow> bool"
    and elizabeth mary :: "'e"
  assumes "occurred elizabeth"
    "\<forall> e. occurred e \<longrightarrow> servesAsFigure e"
    "withinPower mary"
    "\<forall> e. withinPower e \<longrightarrow> possible e"
  shows "servesAsFigure elizabeth \<and> possible mary"
  using assms by blast

lemma the_authority_from_romans_applies_to_the_annunciation_through_lukes_report_of_divine_sending:
  fixes divineMission ordered :: "'e \<Rightarrow> bool"
    and embassy :: "'e"
  assumes "divineMission embassy"
    "\<forall> e. divineMission e \<longrightarrow> ordered e"
  shows "ordered embassy"
  using assms by blast

end
