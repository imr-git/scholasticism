theory Attention_Appearance_And_The_Practical_Rule_Under_Passion
  imports Moral_Weakness Ignorance_Mercy_And_The_Scope_Of_The_Roman_Gloss
begin

lemma a_passion_that_is_not_the_wills_proper_object_cannot_move_it_in_the_same_manner_as_that_object:
  fixes passion :: "'p"
    and proper moves :: "'p \<Rightarrow> bool"
  assumes "\<not> proper passion"
    "\<forall> p. moves p \<longrightarrow> proper p"
  shows "\<not> moves passion"
  using assms by blast

lemma altering_the_judgment_by_which_a_good_is_presented_can_move_will_without_making_passion_the_object_of_will:
  fixes passion :: "'p"
    and changesJudgment properObject indirect :: "'p \<Rightarrow> bool"
  assumes "changesJudgment passion"
    "\<not> properObject passion"
    "\<forall> p. changesJudgment p \<longrightarrow> indirect p"
  shows "(indirect passion \<and> \<not> properObject passion) \<and> \<not> (\<forall> p. indirect p \<longrightarrow> properObject p)"
  using assms by blast

lemma the_superior_movers_rule_blocks_the_inverse_relation_only_in_the_kind_of_motion_to_which_the_rule_applies:
  fixes will appetite :: "'p"
    and superior moves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "superior will appetite"
    "\<forall> x y. superior x y \<longrightarrow> \<not> moves y x"
  shows "\<not> moves appetite will"
  using assms by blast

lemma the_higher_appetite_can_direct_sense_while_a_sensory_state_indirectly_changes_the_higher_appetites_operation:
  fixes will sense :: "'p"
    and governs directs affectsAttention influences :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "governs will sense \<and> \<not> directs sense will"
    "affectsAttention sense will"
    "\<forall> x y. affectsAttention x y \<longrightarrow> influences x y"
  shows "(governs will sense \<and> influences sense will) \<and> \<not> (\<forall> x y. influences x y \<longrightarrow> directs x y)"
  using assms by blast

lemma the_material_organ_argument_excludes_direct_motion_of_an_immaterial_power_under_its_stated_causal_restriction:
  fixes sense will :: "'p"
    and embodied immaterial :: "'p \<Rightarrow> bool"
    and moves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "embodied sense \<and> immaterial will"
    "\<forall> p q. embodied p \<longrightarrow> immaterial q \<longrightarrow> \<not> moves p q"
  shows "\<not> moves sense will"
  using assms by blast

lemma daniels_rebuke_to_the_second_elder_in_susannas_case_supplies_an_instance_of_desire_perverting_judgment:
  fixes elder :: "'p"
    and desire falseJudgment desireMisleads :: "'p \<Rightarrow> bool"
  assumes "desireMisleads elder"
    "\<forall> p. desireMisleads p \<longrightarrow> desire p \<and> falseJudgment p"
  shows "(\<exists> p. desire p \<and> falseJudgment p) \<and> \<not> (\<forall> p. desireMisleads p \<longrightarrow> \<not> falseJudgment p)"
  using assms by blast

lemma absorbed_attention_and_an_altered_estimate_provide_two_indirect_routes_from_sensible_passion_to_willing:
  fixes distracted misled :: "'a"
    and attentionTaken freeForReason fixed estimate willInfluenced :: "'a \<Rightarrow> bool"
  assumes "attentionTaken distracted"
    "\<forall> a. attentionTaken a \<longrightarrow> \<not> freeForReason a"
    "fixed misled"
    "\<forall> a. fixed a \<longrightarrow> estimate a"
    "\<forall> a. estimate a \<longrightarrow> willInfluenced a"
  shows "(attentionTaken distracted \<and> \<not> freeForReason distracted) \<and> (estimate misled \<and> willInfluenced misled)"
proof -
 note w = passion_can_move_the_will_through_judgment[where imaginationFixed=fixed and alteredJudgment=estimate and willMoved=willInfluenced and a=misled, OF assms(3-5)]
 from w assms(1-4) show ?thesis by blast
qed

lemma a_rank_order_of_certainty_would_protect_knowledge_from_passion_only_if_certainty_guaranteed_command_over_action:
  fixes knowledge passion :: "'p"
    and stronger prevails :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "stronger knowledge passion"
    "\<forall> x y. stronger x y \<longrightarrow> \<not> prevails y x"
  shows "\<not> prevails passion knowledge"
  using assms by blast

lemma the_certainty_of_a_universal_rule_does_not_remove_the_need_for_a_singular_judgment_before_it_guides_this_act:
  fixes person :: "'a"
    and certain applies guides :: "'a \<Rightarrow> bool"
  assumes "certain person"
    "\<not> applies person"
    "\<forall> a. guides a \<longrightarrow> applies a"
  shows "(certain person \<and> \<not> guides person) \<and> \<not> (\<forall> a. certain a \<longrightarrow> guides a)"
  using assms by blast

lemma apparent_goodness_excludes_a_choice_against_knowledge_only_if_every_particular_appearance_agrees_with_the_universal_judgment:
  fixes chosen apparent agrees :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. chosen x \<longrightarrow> apparent x"
    "\<forall> x. apparent x \<longrightarrow> agrees x"
  shows "\<forall> x. chosen x \<longrightarrow> agrees x"
  using assms by blast

lemma an_object_that_seems_good_under_passion_can_still_fall_under_a_universal_rule_prohibiting_it:
  fixes deed :: "'o"
    and underPassion seemsGood forbidden :: "'o \<Rightarrow> bool"
  assumes "underPassion deed"
    "\<forall> x. underPassion x \<longrightarrow> seemsGood x"
    "forbidden deed"
  shows "(seemsGood deed \<and> forbidden deed) \<and> \<not> (\<forall> x. seemsGood x \<longrightarrow> \<not> forbidden x)"
  using assms by blast

lemma two_actual_judgments_cannot_jointly_affirm_a_universal_and_its_particular_contradictory:
  fixes witness :: "'o"
    and p :: "'o \<Rightarrow> bool"
  assumes "\<not> p witness"
  shows "\<not> (\<forall> x. p x)"
  using assms by blast

lemma retaining_the_universal_habit_and_currently_judging_a_particular_falsely_does_not_require_two_conflicting_actual_judgments:
  fixes agent :: "'a"
    and habitual activeUniversal contraryActual :: "'a \<Rightarrow> bool"
  assumes "habitual agent"
    "contraryActual agent"
    "\<forall> a. contraryActual a \<longrightarrow> \<not> activeUniversal a"
  shows "(habitual agent \<and> \<not> activeUniversal agent) \<and> \<not> (\<forall> a. habitual a \<longrightarrow> activeUniversal a)"
  using assms by blast

lemma the_mule_syllogism_yields_a_singular_conclusion_when_the_universal_rule_and_the_animals_membership_are_both_applied:
  fixes animal :: "'a"
    and mule sterile :: "'a \<Rightarrow> bool"
  assumes "\<forall> x. mule x \<longrightarrow> sterile x"
    "mule animal"
  shows "sterile animal"
  using assms by blast

lemma the_alternative_rule_of_pursuing_pleasure_can_supply_the_major_premise_actually_used_while_the_prohibitory_major_is_retained_but_not_applied:
  fixes act :: "'a"
    and forbidden pleasant pursued appliesProhibition :: "'a \<Rightarrow> bool"
  assumes "forbidden act \<and> pleasant act"
    "\<not> appliesProhibition act"
    "\<forall> a. pleasant a \<longrightarrow> pursued a"
  shows "(forbidden act \<and> pursued act \<and> \<not> appliesProhibition act) \<and> \<not> (\<forall> a. forbidden a \<longrightarrow> appliesProhibition a)"
  using assms by blast

lemma uttering_the_prohibition_would_prove_actual_assent_only_if_each_utterance_reliably_signified_a_present_judgment:
  fixes agent :: "'a"
    and utters judges :: "'a \<Rightarrow> bool"
  assumes "utters agent"
    "\<forall> a. utters a \<longrightarrow> judges a"
  shows "judges agent"
  using assms by blast

lemma reciting_a_sound_proposition_without_currently_judging_its_content_breaks_the_inference_from_utterance_to_practical_assent:
  fixes speaker :: "'a"
    and utters weighs endorses :: "'a \<Rightarrow> bool"
  assumes "utters speaker \<and> \<not> weighs speaker"
    "\<forall> a. endorses a \<longrightarrow> weighs a"
  shows "(utters speaker \<and> \<not> endorses speaker) \<and> \<not> (\<forall> a. utters a \<longrightarrow> endorses a)"
  using assms by blast

lemma pauls_law_in_the_members_provides_the_conflict_case_once_concupiscence_is_identified_as_a_passion:
  fixes movement :: "'p"
    and lawInMembers concupiscence passion opposesMind :: "'p \<Rightarrow> bool"
  assumes "lawInMembers movement \<and> opposesMind movement"
    "\<forall> p. lawInMembers p \<longrightarrow> concupiscence p"
    "\<forall> p. concupiscence p \<longrightarrow> passion p"
  shows "(passion movement \<and> opposesMind movement) \<and> \<not> (\<forall> p. passion p \<longrightarrow> \<not> opposesMind p)"
  using assms by blast

lemma habitual_knowledge_of_a_prohibition_can_survive_both_the_loss_of_its_particular_application_and_the_attraction_of_an_apparent_good:
  fixes agent :: "'a"
    and knows disturbed applies appearance choice :: "'a \<Rightarrow> bool"
  assumes "knows agent"
    "disturbed agent"
    "\<forall> a. disturbed a \<longrightarrow> \<not> applies a"
    "appearance agent"
    "\<forall> a. appearance a \<longrightarrow> disturbed a \<longrightarrow> choice a"
  shows "(knows agent \<and> choice agent \<and> \<not> applies agent) \<and> \<not> (\<forall> a. knows a \<longrightarrow> applies a)"
proof -
 note n = knowledge_in_habit_does_not_entail_particular_application[where knowsUniversal=knows and passionInterferes=disturbed and appliesHere=applies and a=agent, OF assms(1-3)]
 show ?thesis
 proof (rule conjI)
   show "knows agent \<and> choice agent \<and> \<not> applies agent" using assms by blast
   show "\<not> (\<forall> a. knows a \<longrightarrow> applies a)" by (rule n)
 qed
qed

end
