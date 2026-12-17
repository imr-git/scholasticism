theory Aquinas_ChoiceBeforeAdhesionAndThePermanenceOfTheAngelicEnd
  imports Aquinas_NaturalKnowledgeRevealedSignsAndKnowledgeThroughLove
begin

lemma retained_intellectual_nature_entails_a_remaining_ability_to_turn_to_good_only_if_the_original_openness_is_retained_at_every_stage:
  fixes fallen :: "'person"
    and intellectual free canReturn fixed :: "'person \<Rightarrow> bool"
  assumes "intellectual fallen"
    "\<forall> p. intellectual p \<longrightarrow> free p"
    "\<forall> p. free p \<longrightarrow> canReturn p"
    "\<forall> p. fixed p \<longrightarrow> \<not> canReturn p"
  shows "free fallen \<and> \<not> fixed fallen"
  using assms by blast

lemma the_necessity_of_mercy_for_recovery_does_not_make_its_surpassing_power_sufficient_for_the_recovery_of_every_subject:
  fixes penitent hardened :: "'person"
    and withinPower returns :: "'person \<Rightarrow> bool"
  assumes "withinPower penitent \<and> withinPower hardened"
    "returns penitent"
    "\<forall> p. returns p \<longrightarrow> withinPower p"
    "\<not> returns hardened"
  shows "(\<exists> p. returns p \<and> withinPower p) \<and> \<not> (\<forall> p. withinPower p \<longrightarrow> returns p)"
  using assms by blast

lemma the_loss_of_expected_excellence_excludes_obstinacy_only_if_one_cannot_still_will_what_one_no_longer_believes_attainable:
  fixes fixed stillProud expects :: "bool"
  assumes "fixed \<longrightarrow> stillProud"
    "stillProud \<longrightarrow> expects"
    "\<not> expects"
  shows "\<not> stillProud \<and> \<not> fixed"
  using assms by blast

lemma the_repair_of_a_tempted_human_extends_to_a_tempted_angel_only_with_a_general_rule_for_external_suggestion:
  fixes human follower chief :: "'person"
    and urgedBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and repairable :: "'person \<Rightarrow> bool"
  assumes "urgedBy human chief \<and> repairable human"
    "urgedBy follower chief"
    "\<forall> x y. urgedBy x y \<longrightarrow> repairable x"
  shows "(repairable human \<and> repairable follower) \<and> (\<exists> p. urgedBy p chief \<and> repairable p)"
  using assms by blast

lemma substituting_superior_angels_in_the_premise_about_a_subordinate_followers_fall_requires_a_new_witness_to_suggestion:
  fixes leader follower :: "'person"
    and rank :: "'person \<Rightarrow> nat"
    and persuaded :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "persuaded leader follower"
    "rank follower < rank leader"
  shows "(\<exists> p. persuaded leader p \<and> rank p < rank leader) \<and> \<not> (persuaded leader follower \<and> rank leader < rank follower)"
  using assms less_asym by blast

lemma a_true_confession_or_a_natural_good_excludes_an_obstinate_will_only_if_its_object_makes_the_deliberate_act_morally_good:
  fixes confession :: "'kind"
    and goodObject performed doesWell :: "'kind \<Rightarrow> bool"
    and fixed :: "bool"
  assumes "performed confession \<and> goodObject confession"
    "\<forall> a. performed a \<longrightarrow> goodObject a \<longrightarrow> doesWell a"
    "fixed \<longrightarrow> (\<forall> a. \<not> doesWell a)"
  shows "(\<exists> a. doesWell a) \<and> \<not> fixed"
  using assms by blast

lemma unceasing_pride_throughout_the_relevant_future_excludes_a_later_conversion_on_the_demonic_reading_of_the_psalm:
  fixes timeNow :: "'kind"
    and after :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and pride clamor converted :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. after timeNow t \<longrightarrow> pride t"
    "\<forall> t. converted t \<longrightarrow> \<not> pride t"
    "clamor timeNow"
  shows "clamor timeNow \<and> \<not> (\<exists> t. after timeNow t \<and> converted t)"
  using assms by blast

lemma stability_belonging_to_beatitude_excludes_the_unrestricted_possibility_of_a_later_fall_for_every_created_will:
  fixes saint christ :: "'person"
    and blessed created canFall :: "'person \<Rightarrow> bool"
  assumes "blessed saint \<and> created saint"
    "saint \<noteq> christ"
    "\<forall> p. blessed p \<longrightarrow> \<not> canFall p"
  shows "\<not> canFall saint \<and> \<not> (\<forall> p. created p \<longrightarrow> p \<noteq> christ \<longrightarrow> canFall p)"
  using assms by blast

lemma an_open_alternative_about_the_subordinate_powers_future_does_not_itself_assert_their_restoration_or_its_impossibility:
  fixes recovery hardening :: "'kind"
    and returns questionAdmits :: "'kind \<Rightarrow> bool"
  assumes "questionAdmits recovery \<and> questionAdmits hardening"
    "returns recovery \<and> \<not> returns hardening"
  shows "(\<exists> x. questionAdmits x \<and> returns x) \<and> (\<exists> x. questionAdmits x \<and> \<not> returns x) \<and> \<not> (\<forall> x. questionAdmits x \<longrightarrow> returns x)"
  using assms by blast

lemma a_change_in_the_possibility_of_remission_at_death_cannot_be_explained_by_the_gravity_of_the_same_fault_alone:
  fixes before after :: "'kind"
    and gravity :: "'kind \<Rightarrow> nat"
    and remissible :: "'kind \<Rightarrow> bool"
  assumes "gravity before = gravity after"
    "remissible before"
    "\<not> remissible after"
  shows "before \<noteq> after \<and> \<not> (\<forall> x y. gravity x = gravity y \<longrightarrow> (remissible x \<longleftrightarrow> remissible y))"
  using assms by blast

lemma fixity_of_the_chosen_end_follows_from_the_content_held_in_apprehension_and_the_proportion_of_appetite_to_it:
  fixes angel :: "'person"
    and first later :: "'kind"
    and holds judges :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and subsequent :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "holds angel first"
    "subsequent first later"
    "\<forall> p t. holds p t \<longrightarrow> judges p t"
    "\<forall> p t v. judges p t \<longrightarrow> subsequent t v \<longrightarrow> judges p v"
    "\<forall> p t v. holds p t \<longrightarrow> judges p v \<longrightarrow> subsequent t v \<longrightarrow> holds p v"
  shows "(holds angel first \<and> holds angel later) \<and> judges angel later"
  proof -
  have fixed: "\<forall>p t v. holds p t \<longrightarrow> subsequent t v \<longrightarrow> holds p v" using assms(3,4,5) by blast
  note h = a_fixed_angelic_choice_and_later_obstinacy[where a=angel and first=first and later=later and holdsBadEnd=holds and subsequent=subsequent, OF assms(1,2) fixed]
  have laterJudgment: "judges angel later" using assms(1,2,3,4) by blast
  show ?thesis using h laterJudgment by blast
qed

lemma two_available_initial_choices_can_have_incompatible_fixed_continuations_without_presupposing_a_single_necessary_initial_outcome:
  fixes good bad :: "'kind"
    and endAt :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "endAt good 0 \<and> \<not> endAt bad 0"
    "\<forall> h n. endAt h n \<longleftrightarrow> endAt h 0"
  shows "(\<forall> n. endAt good n \<and> \<not> endAt bad n) \<and> good \<noteq> bad"
  using assms by blast

lemma the_two_settled_angelic_wills_refute_both_uniform_tests_that_equate_freedom_with_a_present_ability_to_choose_either_moral_direction:
  fixes good fallen :: "'person"
    and free turnsGood turnsEvil :: "'person \<Rightarrow> bool"
  assumes "free good \<and> free fallen"
    "\<not> turnsEvil good"
    "\<not> turnsGood fallen"
  shows "(free good \<and> free fallen) \<and> \<not> (\<forall> p. free p \<longrightarrow> turnsEvil p) \<and> \<not> (\<forall> p. free p \<longrightarrow> turnsGood p)"
  using the_opposed_angelic_cases_refute_a_uniform_two_way_test_for_free_choice[where confirmed=good and hardened=fallen and free=free and mayTurnGood=turnsGood and mayTurnEvil=turnsEvil] assms by blast

lemma a_liberation_granted_to_penitents_preserves_its_scope_when_an_immovably_attached_will_cannot_repent:
  fixes penitent fallen :: "'person"
    and repents capable freed :: "'person \<Rightarrow> bool"
  assumes "repents penitent"
    "\<forall> p. repents p \<longrightarrow> freed p"
    "\<forall> p. freed p \<longrightarrow> repents p"
    "\<forall> p. repents p \<longrightarrow> capable p"
    "\<not> capable fallen"
  shows "(freed penitent \<and> \<not> freed fallen) \<and> penitent \<noteq> fallen"
  using assms by blast

lemma the_loss_of_power_to_carry_out_a_fault_can_leave_a_counterfactual_desire_for_it_and_a_wish_to_have_done_it:
  fixes before now :: "'kind"
    and expects wishesPast wouldIfAble desires :: "'kind \<Rightarrow> bool"
  assumes "expects before"
    "\<not> expects now"
    "wishesPast now \<or> wouldIfAble now"
    "\<forall> t. wishesPast t \<longrightarrow> desires t"
    "\<forall> t. wouldIfAble t \<longrightarrow> desires t"
  shows "(desires now \<and> \<not> expects now) \<and> before \<noteq> now \<and> \<not> (\<forall> t. desires t \<longrightarrow> expects t)"
  using assms by blast

lemma gregorys_two_considerations_allow_suggestion_to_be_shared_by_the_human_and_the_follower_without_becoming_a_sufficient_condition_for_repair:
  fixes human follower :: "'person"
    and tempted canChange repairable :: "'person \<Rightarrow> bool"
  assumes "tempted human \<and> tempted follower"
    "canChange human \<and> \<not> canChange follower"
    "repairable human"
    "\<forall> p. repairable p \<longrightarrow> canChange p"
  shows "(repairable human \<and> \<not> repairable follower) \<and> \<not> (\<forall> p. tempted p \<longrightarrow> repairable p)"
  using assms by blast

lemma speaking_a_true_sentence_to_deceive_or_under_compulsion_of_evidence_does_not_make_the_confession_an_act_of_good_will:
  fixes deception admission :: "'kind"
    and trueSpeech deceives compelled wellIntended :: "'kind \<Rightarrow> bool"
  assumes "trueSpeech deception \<and> trueSpeech admission"
    "deceives deception \<and> compelled admission"
    "\<forall> a. deceives a \<longrightarrow> \<not> wellIntended a"
    "\<forall> a. compelled a \<longrightarrow> \<not> wellIntended a"
  shows "(\<not> wellIntended deception \<and> \<not> wellIntended admission) \<and> \<not> (\<forall> a. trueSpeech a \<longrightarrow> wellIntended a)"
  using assms by blast

lemma a_natural_act_can_be_good_in_its_constitution_while_its_employment_fails_the_standard_for_a_good_use:
  fixes act use :: "'kind"
    and natural goodInKind usesWithWrongEnd goodUse :: "'kind \<Rightarrow> bool"
  assumes "natural act"
    "\<forall> a. natural a \<longrightarrow> goodInKind a"
    "usesWithWrongEnd use"
    "\<forall> a. usesWithWrongEnd a \<longrightarrow> \<not> goodUse a"
  shows "goodInKind act \<and> \<not> goodUse use"
  using assms by blast

end
