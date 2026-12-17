theory Enduring_Purpose_And_The_Distribution_Of_Duties_Disputed
  imports One_Sense_Different_Ends_And_The_Moral_Interpretation_Of_An_Outward_Sign_Disputed
begin

lemma an_intention_that_belongs_to_the_mind_can_have_a_bodily_action_as_its_object:
  fixes bearer objectOf :: "'i \<Rightarrow> 'x"
    and dedication :: "'i"
    and soul body :: "'x"
  assumes "bearer dedication = soul"
    "objectOf dedication = body"
    "soul \<noteq> body"
  shows "\<not> (\<forall> i. bearer i = objectOf i)"
  using assms by metis

lemma augustines_location_of_a_virtue_in_the_soul_does_not_displace_its_bodily_matter:
  fixes subject matter :: "'v \<Rightarrow> 'x"
    and virtue :: "'v"
    and soul body :: "'x"
  assumes "subject virtue = soul"
    "matter virtue = body"
    "soul \<noteq> body"
  shows "subject virtue \<noteq> matter virtue"
  by (rule a_disposition_can_have_the_soul_as_subject_and_bodily_conduct_as_its_matter[where chastity=virtue and subject=subject and matter=matter, OF assms])

lemma augustines_accidental_injury_case_rules_out_a_bodily_mark_as_a_necessary_condition_of_dedication:
  fixes bodilyMark dedicated :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "dedicated person"
    "\<not> bodilyMark person"
  shows "\<not> (\<forall> p. dedicated p \<longrightarrow> bodilyMark p)"
  using assms by blast

lemma an_involuntary_bodily_response_outside_intercourse_disproves_the_proposed_equivalence_of_events:
  fixes bodilyResponse intercourse :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "bodilyResponse episode"
    "\<not> intercourse episode"
  shows "\<not> (\<forall> a. bodilyResponse a \<longleftrightarrow> intercourse a)"
  using assms by blast

lemma augustines_language_of_consecration_includes_both_an_object_committed_and_the_one_to_whom_it_is_committed:
  fixes objectOf recipient :: "'a \<Rightarrow> 'x"
    and dedication :: "'a"
    and createdGood creator :: "'x"
  assumes "objectOf dedication = createdGood"
    "recipient dedication = creator"
    "createdGood \<noteq> creator"
  shows "objectOf dedication \<noteq> recipient dedication"
  using assms by metis

lemma a_purpose_to_persevere_at_every_future_time_does_not_require_conscious_attention_at_every_time:
  fixes perseveranceIntended consciouslyThinking :: "'t \<Rightarrow> bool"
    and sleeping :: "'t"
  assumes "\<forall> t. perseveranceIntended t"
    "\<not> consciouslyThinking sleeping"
  shows "perseveranceIntended sleeping \<and> \<not> (\<forall> t. consciouslyThinking t)"
  using assms by blast

lemma a_dedication_spiritual_in_its_form_can_be_kept_in_bodily_conduct:
  fixes chosenForGod embodied expressesPiety :: "'a \<Rightarrow> bool"
    and dedication :: "'a"
  assumes "chosenForGod dedication"
    "embodied dedication"
    "\<forall> a. chosenForGod a \<longrightarrow> expressesPiety a"
  shows "expressesPiety dedication \<and> embodied dedication"
  using assms by blast

lemma an_accidental_bodily_change_need_not_alter_a_purpose_that_remains_in_the_will:
  fixes sign purpose :: "'t \<Rightarrow> bool"
    and before after :: "'t"
  assumes "sign before \<and> purpose before"
    "\<not> sign after \<and> purpose after"
  shows "(sign before \<and> \<not> sign after) \<and> (purpose before \<and> purpose after)"
  using assms by blast

lemma an_involuntary_bodily_response_during_an_assault_cannot_supply_the_victims_consent:
  fixes inflictedOn response consent losesDedicationBy :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and assault :: "'a"
    and person :: "'p"
  assumes "inflictedOn assault person"
    "response assault person"
    "\<not> consent assault person"
    "\<forall> a p. losesDedicationBy a p \<longrightarrow> consent a p"
  shows "response assault person \<and> \<not> losesDedicationBy assault person"
proof
  show "response assault person" using assms(2) .
  have "inflictedOn assault person \<and> \<not> losesDedicationBy assault person"
    by (rule an_assault_without_the_persons_consent_cannot_make_the_person_morally_responsible_for_the_assailants_act[where inflictedOn=inflictedOn, OF assms(1,3,4)])
  then show "\<not> losesDedicationBy assault person" by blast
qed

lemma the_analogy_between_eating_and_generation_needs_the_same_bearer_of_both_obligations:
  fixes member reproduces :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "member first \<and> member second"
    "reproduces first"
    "\<not> reproduces second"
  shows "(\<exists> p. member p \<and> reproduces p) \<and> \<not> (\<forall> p. member p \<longrightarrow> reproduces p)"
  using assms by blast

lemma refraining_from_one_kind_of_pleasure_is_not_the_universal_avoidance_criticized_in_the_ethics:
  fixes refrainsFrom :: "'g \<Rightarrow> bool"
    and first other :: "'g"
  assumes "refrainsFrom first"
    "\<not> refrainsFrom other"
  shows "refrainsFrom first \<and> \<not> (\<forall> g. refrainsFrom g)"
  using assms by blast

lemma the_inference_from_a_civic_penalty_to_moral_guilt_assumes_the_infallibility_of_the_penal_practice:
  fixes penalized morallyWrong :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "penalized conduct"
    "\<not> morallyWrong conduct"
  shows "\<not> (\<forall> a. penalized a \<longrightarrow> morallyWrong a)"
  using assms by blast

lemma pauls_explicit_counsel_in_first_corinthians_excludes_intrinsic_wrongdoing_if_right_counsel_cannot_recommend_sin:
  fixes rightlyCounseled wrong :: "'a \<Rightarrow> bool"
    and dedication :: "'a"
  assumes "rightlyCounseled dedication"
    "\<forall> a. wrong a \<longrightarrow> \<not> rightlyCounseled a"
  shows "\<not> wrong dedication"
  using assms by blast

lemma a_community_can_cover_each_of_two_duties_even_when_no_individual_performs_both: "(\<forall>duty :: bool. \<exists>person :: bool. person = duty) \<and>
    (\<forall>person :: bool. \<not> (\<forall>duty :: bool. person = duty))"
  by auto

lemma an_extreme_description_by_quantity_can_be_consonant_with_the_rational_mean_in_the_circumstances:
  fixes maximumInQuantity fitsReason virtuousMean :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "maximumInQuantity act"
    "fitsReason act"
    "\<forall> a. fitsReason a \<longrightarrow> virtuousMean a"
  shows "maximumInQuantity act \<and> virtuousMean act"
  using assms by blast

lemma platos_reported_compliance_with_a_custom_does_not_establish_his_private_moral_judgment:
  fixes conformedToCustom assentedToMoralVerdict :: "'a \<Rightarrow> bool"
    and reportedAct :: "'a"
  assumes "conformedToCustom reportedAct"
    "\<not> assentedToMoralVerdict reportedAct"
  shows "\<not> (\<forall> a. conformedToCustom a \<longrightarrow> assentedToMoralVerdict a)"
  using assms by blast

end
