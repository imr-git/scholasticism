theory Aquinas_AdamsOrdinaryApprehensionTheMirrorAndTheTwoSensesOfObscurity
  imports Aquinas_LikenessBeforeTheImageAndLikenessAsItsPerfection Lombard_Institution_And_Prefiguration_Arguments
begin

lemma freedom_from_fear_and_sorrow_in_paradise_cannot_by_itself_establish_the_unlosable_happiness_of_final_vision:
  fixes innocence :: "'state"
    and fears grieves rejoices canLose finalVision :: "'state \<Rightarrow> bool"
  assumes "\<not> fears innocence \<and> \<not> grieves innocence \<and> rejoices innocence"
    "canLose innocence"
    "\<forall> s. finalVision s \<longrightarrow> \<not> canLose s"
  shows "(\<not> fears innocence \<and> \<not> grieves innocence \<and> rejoices innocence) \<and> \<not> finalVision innocence \<and> \<not> (\<forall> s. \<not> fears s \<longrightarrow> \<not> grieves s \<longrightarrow> finalVision s)"
  using assms by blast

lemma the_general_promise_for_a_good_will_yields_the_vision_now_only_if_that_vision_is_a_fitting_object_of_the_will_now:
  fixes vision :: "'good"
    and fittingNow hasNow promised :: "'good \<Rightarrow> bool"
  assumes "\<forall> x. fittingNow x \<longrightarrow> hasNow x"
    "promised vision"
    "\<not> hasNow vision"
  shows "(promised vision \<and> \<not> fittingNow vision) \<and> \<not> (\<forall> x. promised x \<longrightarrow> hasNow x)"
  using assms by blast

lemma lombards_contrast_with_instruction_through_a_visible_sign_does_not_make_adams_inward_apprehension_the_final_mode_of_vision:
  fixes present innocence finalState :: "'state"
    and inward finalExcellence bySign prompted :: "'state \<Rightarrow> bool"
  assumes "\<not> inward present"
    "inward innocence"
    "\<not> finalExcellence innocence"
    "finalExcellence finalState"
    "bySign present"
    "\<forall> s. bySign s \<longrightarrow> prompted s"
  shows "(bySign present \<and> prompted present) \<and> (inward innocence \<and> innocence \<noteq> finalState) \<and> \<not> (\<forall> s. inward s \<longrightarrow> finalExcellence s)"
  using sacramental_teaching_by_visible_things_presupposes_a_change_in_human_apprehension_without_equating_adams_sight_with_final_vision[where present=present and innocence=innocence and finalState=finalState and inwardPresent=inward and finalExcellence=finalExcellence and apprehendsBySign=bySign and outwardlyPrompted=prompted, OF assms] assms(2) by blast

lemma the_priority_of_animal_life_in_paul_excludes_the_later_spiritual_mode_from_the_first_stage_under_the_stated_order:
  fixes first later :: "'stage"
    and finalSpiritual essentialVision :: "'stage \<Rightarrow> bool"
  assumes "\<not> finalSpiritual first \<and> finalSpiritual later"
    "\<forall> s. essentialVision s \<longrightarrow> finalSpiritual s"
  shows "(first \<noteq> later \<and> \<not> essentialVision first) \<and> \<not> (\<forall> s. finalSpiritual later \<longrightarrow> essentialVision s)"
  using assms by blast

lemma adams_actual_fall_excludes_a_standing_state_of_essential_vision_while_leaving_a_proposed_rapture_separate:
  fixes adam :: "'person"
    and ordinary fixed falls :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. ordinary x \<longrightarrow> fixed x"
    "\<forall> x. fixed x \<longrightarrow> \<not> falls x"
    "falls adam"
  shows "\<not> ordinary adam \<and> (\<exists> exceptional::bool. exceptional = True \<and> \<not> ordinary adam) \<and> (\<exists> exceptional::bool. exceptional = False \<and> \<not> ordinary adam)"
  using the_original_possibility_of_falling_excludes_ordinary_beatific_vision[where adam=adam and seesEssence=ordinary and cannotTurn=fixed and falls=falls, OF assms] by auto

lemma the_rank_of_adams_apprehension_can_exceed_our_ordinary_inference_through_sensible_effects_and_fall_short_of_final_vision:
  fixes present innocence endState :: "'stage"
    and inward finalMode :: "'stage \<Rightarrow> bool"
    and clarity :: "'stage \<Rightarrow> nat"
  assumes "\<not> inward present"
    "inward innocence"
    "\<not> finalMode innocence"
    "finalMode endState"
    "clarity present < clarity innocence \<and> clarity innocence < clarity endState"
  shows "(innocence \<noteq> present \<and> innocence \<noteq> endState) \<and> (clarity present < clarity endState) \<and> \<not> (\<forall> s. inward s \<longrightarrow> finalMode s)"
  using adams_inward_apprehension_of_the_creator_has_a_mode_distinct_from_hearing_alone_and_from_the_saints_final_vision[where present=present and innocence=innocence and finalState=endState and inwardPresent=inward and finalExcellence=finalMode, OF assms(1,2,3,4)] assms(5) by (meson less_trans conjunct1 conjunct2)

lemma a_possible_illumination_before_the_fall_and_a_sign_after_it_do_not_settle_the_mode_of_every_earlier_divine_address:
  fixes inwardCase signCase evening :: "'occasion"
    and admissibleEarlier inward bySign later :: "'occasion \<Rightarrow> bool"
  assumes "(admissibleEarlier inwardCase \<and> inward inwardCase) \<and> (admissibleEarlier signCase \<and> bySign signCase \<and> \<not> inward signCase)"
    "later evening \<and> bySign evening"
  shows "(\<exists> e. admissibleEarlier e \<and> inward e) \<and> (\<exists> e. admissibleEarlier e \<and> bySign e) \<and> \<not> (\<forall> e. admissibleEarlier e \<longrightarrow> inward e) \<and> (later evening \<and> bySign evening)"
  using assms by blast

lemma original_rectitude_supports_a_qualified_happy_life_without_the_vision_that_would_complete_it:
  fixes innocence :: "'state"
    and integrity happyNow sees goal :: "'state \<Rightarrow> bool"
  assumes "integrity innocence"
    "\<forall> s. integrity s \<longrightarrow> happyNow s"
    "\<not> sees innocence"
    "\<forall> s. goal s \<longrightarrow> sees s"
  shows "(happyNow innocence \<and> \<not> goal innocence) \<and> \<not> (\<forall> s. happyNow s \<longrightarrow> goal s)"
  using assms by blast

lemma to_will_a_reward_in_its_due_order_is_different_from_demanding_its_immediate_possession_while_still_meriting_it:
  fixes merit reward :: "'stage"
    and prizeDue wantsInOrder :: "'stage \<Rightarrow> bool"
  assumes "\<not> prizeDue merit \<and> prizeDue reward"
    "\<forall> s. wantsInOrder s \<longrightarrow> prizeDue s"
    "wantsInOrder reward"
  shows "(\<not> wantsInOrder merit \<and> wantsInOrder reward) \<and> merit \<noteq> reward"
  using assms by blast

lemma the_absence_of_a_demonstrative_middle_does_not_eliminate_the_mirror_in_which_one_sees_or_the_finitude_of_the_effect:
  fixes innocence :: "'state"
    and knowsInEffect needsDemonstration finiteLight distracted :: "'state \<Rightarrow> bool"
  assumes "knowsInEffect innocence \<and> \<not> needsDemonstration innocence"
    "finiteLight innocence \<and> \<not> distracted innocence"
  shows "(knowsInEffect innocence \<and> finiteLight innocence) \<and> \<not> (\<forall> s. knowsInEffect s \<longrightarrow> needsDemonstration s) \<and> \<not> (\<forall> s. finiteLight s \<longrightarrow> distracted s)"
  using assms by blast

end
