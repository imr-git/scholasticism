theory Aquinas_SupplementManifestAndEssentialVision
  imports Aquinas_SupplementHumanityOfTheJudge
begin

lemma identity_of_the_crucified_flesh_would_preserve_infirmity_only_if_identity_fixed_all_its_conditions:
  fixes cross tribunalStage :: "'kind"
    and body condition :: "'kind \<Rightarrow> nat"
  assumes "body cross = body tribunalStage"
    "\<forall> s t. body s = body t \<longrightarrow> condition s = condition t"
  shows "condition cross = condition tribunalStage"
  using assms(1) assms(2)[rule_format, where s=cross and t=tribunalStage] by blast

lemma the_sign_of_the_cross_excludes_glory_only_if_a_mark_of_past_injury_requires_a_current_injury:
  fixes body :: "'kind"
    and marks currentlyWounded glorious :: "'kind \<Rightarrow> bool"
  assumes "marks body"
    "\<forall> x. marks x \<longrightarrow> currentlyWounded x"
    "\<forall> x. currentlyWounded x \<longrightarrow> \<not> glorious x"
  shows "\<not> glorious body"
  using assms by auto

lemma one_observer_unable_to_see_glorious_humanity_would_exclude_it_as_a_form_visible_to_everyone:
  fixes observer :: "'person"
    and canSee :: "'person \<Rightarrow> bool"
  assumes "\<not> canSee observer"
  shows "\<not> (\<forall> p. canSee p)"
  using assms by auto

lemma a_promise_to_the_just_excludes_a_common_sight_only_if_the_entire_reward_consists_in_the_bare_sight:
  fixes enemy :: "'person"
    and sees reward :: "'person \<Rightarrow> bool"
  assumes "\<not> reward enemy"
    "\<forall> p. sees p \<longrightarrow> reward p"
  shows "\<not> sees enemy"
  using assms by auto

lemma a_gloss_promising_the_same_form_requires_a_reading_of_form_as_condition_to_establish_continued_weakness:
  fixes sameForm sameQuality weakAtTrial weakAtJudgment :: "bool"
  assumes "sameForm"
    "sameForm \<longrightarrow> sameQuality"
    "weakAtTrial"
    "sameQuality \<longrightarrow> weakAtTrial \<longrightarrow> weakAtJudgment"
  shows "weakAtJudgment"
  using assms by auto

lemma lukes_power_and_majesty_support_the_reading_of_glorious_manifestation:
  fixes advent :: "'kind"
    and powerful majestic manifestsGlory :: "'kind \<Rightarrow> bool"
  assumes "powerful advent \<and> majestic advent"
    "\<forall> a. powerful a \<longrightarrow> majestic a \<longrightarrow> manifestsGlory a"
  shows "manifestsGlory advent"
  using assms by auto

lemma a_judge_outstanding_above_already_glorious_subjects_must_exceed_the_minimum_assigned_to_glory_under_the_proposed_order:
  fixes threshold subject judge :: "nat"
  assumes "threshold \<le> subject"
    "subject < judge"
  shows "threshold < judge"
  using assms by arith

lemma the_reversal_from_undergoing_trial_to_exercising_judgment_changes_the_fitting_public_manifestation:
  fixes first second :: "'kind"
    and undergoes judges weak glorious :: "'kind \<Rightarrow> bool"
  assumes "undergoes first \<and> judges second"
    "(\<forall> a. undergoes a \<longrightarrow> weak a) \<and> (\<forall> a. judges a \<longrightarrow> glorious a)"
  shows "weak first \<and> glorious second"
  using assms by auto

lemma the_two_directions_of_mediation_explain_why_the_two_advents_manifest_different_conditions:
  fixes first last :: "'kind"
    and representsHuman communicatesJustice manifestsWeakness manifestsGlory :: "'kind \<Rightarrow> bool"
  assumes "representsHuman first \<and> communicatesJustice last"
    "\<forall> e. representsHuman e \<longrightarrow> manifestsWeakness e"
    "\<forall> e. communicatesJustice e \<longrightarrow> manifestsGlory e"
  shows "manifestsWeakness first \<and> manifestsGlory last"
  using assms by auto

lemma numerical_identity_of_flesh_is_consistent_with_a_changed_condition:
  fixes body :: "'kind"
    and first last :: "nat"
  assumes "first \<noteq> last"
  shows "(body,first) \<noteq> (body,last)"
  using assms by simp

lemma the_earlier_proof_on_healed_scars_supports_memorial_testimony_without_a_present_passivity:
  fixes body :: "'kind"
    and scars recallsPassion currentlyWounded :: "'kind \<Rightarrow> bool"
  assumes "scars body"
    "\<forall> x. scars x \<longrightarrow> recallsPassion x"
    "\<not> currentlyWounded body"
  shows "recallsPassion body \<and> \<not> (\<forall> x. recallsPassion x \<longrightarrow> currentlyWounded x)"
  using the_presence_of_scars_can_ground_testimony_without_present_injury[where body=body and retainsScars=scars and bearsWitness=recallsPassion and currentlyWounded=currentlyWounded] assms by blast

lemma the_formal_object_argument_for_ordinary_eyes_applies_to_each_witness_when_the_visible_glory_is_manifested:
  fixes ordinary glorious :: "'kind"
    and quality :: "'kind \<Rightarrow> nat"
    and capacity sees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "quality glorious = quality ordinary"
    "\<forall> p. capacity p ordinary"
    "\<forall> p a b. quality a = quality b \<longrightarrow> capacity p a \<longrightarrow> capacity p b"
    "\<forall> p. capacity p glorious \<longrightarrow> sees p glorious"
  shows "\<forall> p. sees p glorious"
  proof
  fix p
  have cap: "capacity p glorious" using the_same_visible_quality_can_be_the_object_of_ordinary_sight_despite_its_extraordinary_source[where natural=ordinary and glorious=glorious and visibleQuality=quality and canBeSeen="capacity p"] assms(1) assms(2)[rule_format, where p=p] assms(3)[rule_format, where p=p] by blast
  show "sees p glorious" using cap assms(4) by blast
qed

lemma the_same_visible_splendor_can_be_an_object_of_joy_to_a_friend_and_of_grief_to_an_enemy:
  fixes friend enemy :: "'person"
    and sees loves resents rejoices grieves :: "'person \<Rightarrow> bool"
  assumes "sees friend \<and> sees enemy"
    "loves friend \<and> resents enemy"
    "\<forall> p. sees p \<longrightarrow> loves p \<longrightarrow> rejoices p"
    "\<forall> p. sees p \<longrightarrow> resents p \<longrightarrow> grieves p"
  shows "rejoices friend \<and> grieves enemy"
  using assms by auto

lemma the_same_human_nature_can_be_present_in_trial_and_judgment_while_the_quality_of_weakness_is_absent_at_the_later_act:
  fixes trial tribunalStage :: "'kind"
    and nature :: "'kind \<Rightarrow> nat"
    and weak :: "'kind \<Rightarrow> bool"
  assumes "nature trial = nature tribunalStage"
    "weak trial \<and> \<not> weak tribunalStage"
  shows "\<not> (\<forall> a b. nature a = nature b \<longrightarrow> (weak a \<longleftrightarrow> weak b))"
  using assms by blast

lemma knowledge_that_christ_is_god_would_give_joyless_essential_vision_only_if_propositional_knowledge_entailed_that_vision:
  fixes witness :: "'person"
    and knowsThat seesEssence rejoices :: "'person \<Rightarrow> bool"
  assumes "knowsThat witness \<and> \<not> rejoices witness"
    "\<forall> p. knowsThat p \<longrightarrow> seesEssence p"
  shows "\<exists> p. seesEssence p \<and> \<not> rejoices p"
  using assms by auto

lemma grief_at_the_mediators_visible_glory_predicts_grief_at_the_essence_only_if_the_two_encounters_share_one_affective_rule:
  fixes humanity divinity :: "nat"
    and grief :: "nat \<Rightarrow> nat"
  assumes "humanity < divinity"
    "\<forall> a b. a < b \<longrightarrow> grief a < grief b"
  shows "grief humanity < grief divinity"
  using assms(1) assms(2)[rule_format, where a=humanity and b=divinity] by blast

lemma an_example_of_understanding_without_joy_disproves_a_universal_rule_but_needs_a_further_premise_to_apply_to_essential_vision:
  fixes ordinary :: "'kind"
    and understands rejoices :: "'kind \<Rightarrow> bool"
  assumes "understands ordinary \<and> \<not> rejoices ordinary"
  shows "\<not> (\<forall> e. understands e \<longrightarrow> rejoices e)"
  using assms by auto

lemma reception_in_a_sorrowful_subject_predicts_continued_sorrow_only_if_the_present_affection_cannot_be_displaced:
  fixes priorSorrow laterSorrow joy :: "bool"
  assumes "priorSorrow"
    "priorSorrow \<longrightarrow> laterSorrow"
    "laterSorrow \<longrightarrow> \<not> joy"
  shows "\<not> joy"
  using assms by auto

lemma the_analogy_of_a_diseased_palate_requires_an_intellectual_defect_removing_the_same_kind_of_proportion:
  fixes disordered proportion joy :: "bool"
  assumes "disordered"
    "disordered \<longrightarrow> \<not> proportion"
    "joy \<longrightarrow> proportion"
  shows "\<not> joy"
  using assms by auto

lemma the_beautifying_knowledge_named_in_john_entails_joy_under_the_account_of_beatitude:
  fixes essentialVision blessed rejoices :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. essentialVision p \<longrightarrow> blessed p"
    "\<forall> p. blessed p \<longrightarrow> rejoices p"
  shows "\<not> (\<exists> p. essentialVision p \<and> \<not> rejoices p)"
  using assms by auto

lemma knowing_truth_itself_gives_the_pleasure_of_truth_under_the_principle_invoked_from_the_metaphysics:
  fixes god truthItself :: "'kind"
    and delights :: "'kind \<Rightarrow> bool"
  assumes "god = truthItself"
    "delights truthItself"
  shows "delights god"
  using assms by auto

lemma the_exclusion_of_intellectual_sorrow_forces_delight_only_under_the_contrarys_dichotomy:
  fixes alwaysDelights canGrieve :: "bool"
  assumes "\<not> alwaysDelights \<longrightarrow> canGrieve"
    "\<not> canGrieve"
  shows "alwaysDelights"
  using assms by auto

lemma joyless_direct_vision_would_require_an_admixture_excluded_by_the_texts_account_of_essential_goodness:
  fixes god :: "'kind"
    and essential admixture :: "'kind \<Rightarrow> bool"
    and sees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and rejoices :: "'person \<Rightarrow> bool"
  assumes "essential god"
    "\<forall> x. essential x \<longrightarrow> \<not> admixture x"
    "\<forall> p x. sees p x \<longrightarrow> \<not> rejoices p \<longrightarrow> admixture x"
  shows "\<forall> p. sees p god \<longrightarrow> rejoices p"
  using assms by blast

lemma the_divine_subject_is_selected_by_the_three_marks_of_essential_goodness_in_the_earlier_metaphysical_account:
  fixes god object :: "'kind"
    and subsistent powers ownEnd :: "'kind \<Rightarrow> bool"
  assumes "subsistent god"
    "powers god"
    "ownEnd god"
    "\<forall> x. x \<noteq> god \<longrightarrow> \<not> subsistent x"
    "subsistent object \<and> powers object \<and> ownEnd object"
  shows "object = god"
  using essential_goodness_is_unique[where god=god and subsistentBeing=subsistent and essentialPowers=powers and ownEnd=ownEnd] assms by blast

lemma manifest_indications_can_give_knowledge_of_divinity_without_giving_an_unrepentant_observer_essential_vision:
  fixes witness :: "'person"
    and humanity essence joy sign knows :: "'person \<Rightarrow> bool"
  assumes "humanity witness"
    "\<not> joy witness"
    "\<forall> p. essence p \<longrightarrow> joy p"
    "sign witness"
    "\<forall> p. sign p \<longrightarrow> knows p"
  shows "knows witness \<and> (\<exists> p. humanity p \<and> \<not> essence p)"
  using the_judges_visible_humanity_need_not_confer_beatific_sight[where wicked=witness and seesHumanity=humanity and seesDivinity=essence and rejoices=joy] assms by blast

lemma opposition_to_a_divine_command_is_not_identical_with_opposition_to_goodness_as_such:
  fixes command goodness :: "'kind"
    and hated :: "'kind \<Rightarrow> bool"
  assumes "hated command \<and> \<not> hated goodness"
  shows "command \<noteq> goodness \<and> \<not> (\<forall> k. hated k)"
  using assms by auto

lemma the_ordinary_gap_between_knowing_and_delighting_cannot_refute_delight_in_a_direct_vision_of_essential_goodness:
  fixes p :: "'person"
    and god :: "'kind"
    and byEffects rejoices :: "'person \<Rightarrow> bool"
    and essential admixture :: "'kind \<Rightarrow> bool"
    and sees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "byEffects p \<and> \<not> rejoices p"
    "essential god"
    "\<forall> k. essential k \<longrightarrow> \<not> admixture k"
    "\<forall> q k. sees q k \<longrightarrow> \<not> rejoices q \<longrightarrow> admixture k"
  shows "byEffects p \<and> \<not> sees p god"
  using joyless_direct_vision_would_require_an_admixture_excluded_by_the_texts_account_of_essential_goodness[where god=god and essential=essential and admixture=admixture and sees=sees and rejoices=rejoices] assms by blast

lemma a_stronger_contrary_affection_can_displace_present_sorrow_instead_of_leaving_it_as_the_fixed_mode_of_reception:
  fixes sorrow strengthOfVision :: "nat"
    and sorrowPersists :: "bool"
  assumes "sorrow < strengthOfVision"
    "sorrowPersists \<longrightarrow> strengthOfVision \<le> sorrow"
  shows "\<not> sorrowPersists"
  using assms by arith

lemma a_remaining_natural_orientation_prevents_the_diseased_organ_analogy_from_covering_divine_goodness:
  fixes palate intellect :: "'kind"
    and disordered proportion remainsImage :: "'kind \<Rightarrow> bool"
  assumes "disordered palate \<and> \<not> proportion palate"
    "disordered intellect \<and> remainsImage intellect"
    "\<forall> f. remainsImage f \<longrightarrow> proportion f"
  shows "(\<exists> f. disordered f \<and> \<not> proportion f) \<and> (\<exists> f. disordered f \<and> proportion f)"
  using assms by auto

end
