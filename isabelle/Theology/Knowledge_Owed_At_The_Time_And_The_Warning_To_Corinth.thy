theory Knowledge_Owed_At_The_Time_And_The_Warning_To_Corinth
  imports Charity_And_Correction The_Practical_Syllogism_And_The_Knowledge_That_Would_Restrain
begin

lemma excluding_all_omissions_from_word_deed_and_desire_would_exclude_ignorance_from_fault:
  fixes ignorance :: "'a"
    and positive sinful :: "'a \<Rightarrow> bool"
  assumes "\<not> positive ignorance"
    "\<forall> a. sinful a \<longrightarrow> positive a"
  shows "\<not> sinful ignorance"
  using assms by blast

lemma failing_to_seek_the_instruction_one_owes_can_fall_under_the_negative_counterpart_of_a_deed_required_by_the_divine_law:
  fixes inquiry :: "'a"
    and owed feasible undertaken negligent faulty :: "'a \<Rightarrow> bool"
  assumes "owed inquiry \<and> feasible inquiry"
    "\<not> undertaken inquiry"
    "\<forall> a. owed a \<longrightarrow> feasible a \<longrightarrow> \<not> undertaken a \<longrightarrow> negligent a"
    "\<forall> a. negligent a \<longrightarrow> faulty a"
  shows "(faulty inquiry \<and> \<not> undertaken inquiry) \<and> \<not> (\<forall> a. faulty a \<longrightarrow> undertaken a)"
  using assms by blast

lemma classifying_both_ignorance_and_loss_of_grace_as_pure_penalties_requires_the_transfer_of_a_claim_about_grace_to_every_such_privation:
  fixes graceLost knowledgeLost :: "'a"
    and penalty fault :: "'a \<Rightarrow> bool"
  assumes "penalty graceLost \<and> \<not> fault graceLost"
    "\<forall> a b. penalty a \<longrightarrow> \<not> fault a \<longrightarrow> penalty b \<longrightarrow> \<not> fault b"
    "penalty knowledgeLost"
  shows "\<not> fault knowledgeLost"
  using assms by blast

lemma the_knowledge_one_can_acquire_by_studying_and_the_grace_one_receives_as_a_gift_have_different_relations_to_ones_acts:
  fixes knowledge grace :: "'g"
    and attainableByStudy aGift neglectPossible :: "'g \<Rightarrow> bool"
  assumes "attainableByStudy knowledge"
    "aGift grace"
    "\<forall> g. aGift g \<longrightarrow> \<not> attainableByStudy g"
    "neglectPossible grace"
  shows "((attainableByStudy knowledge \<and> \<not> attainableByStudy grace) \<and> neglectPossible grace) \<and> knowledge \<noteq> grace"
  using assms by metis

lemma locating_voluntariness_in_the_antecedent_act_of_will_alone_would_exclude_the_ensuing_failure_to_learn:
  fixes choice omission :: "'a"
    and faulty :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. faulty a \<longrightarrow> a = choice"
    "omission \<noteq> choice"
  shows "\<not> faulty omission"
  using assms by blast

lemma the_will_that_commands_and_the_omission_voluntarily_left_to_follow_can_both_enter_the_description_of_fault:
  fixes choosing omission :: "'a"
    and commanded :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and voluntary breaksDuty faulty :: "'a \<Rightarrow> bool"
  assumes "voluntary choosing"
    "commanded choosing omission"
    "\<forall> a b. voluntary a \<longrightarrow> commanded a b \<longrightarrow> voluntary b"
    "\<forall> a. voluntary a \<longrightarrow> breaksDuty a \<longrightarrow> faulty a"
    "breaksDuty omission"
    "choosing \<noteq> omission"
  shows "(voluntary omission \<and> faulty omission) \<and> \<not> (\<forall> a. faulty a \<longrightarrow> a = choosing)"
  using assms by metis

lemma ignorance_remaining_after_repentance_would_exclude_its_earlier_culpability_if_every_persisting_state_preserved_its_former_guilt:
  fixes before after :: "'t"
    and ignorant guilty :: "'t \<Rightarrow> bool"
  assumes "ignorant before \<and> ignorant after"
    "\<not> guilty after"
    "\<forall> x y. ignorant x \<longrightarrow> ignorant y \<longrightarrow> guilty x \<longrightarrow> guilty y"
  shows "\<not> guilty before"
  using assms by blast

lemma knowledge_can_still_be_missing_after_repentance_has_removed_the_negligence_for_which_the_ignorance_was_imputed:
  fixes before after :: "'t"
    and ignorant negligent culpableIgnorance :: "'t \<Rightarrow> bool"
  assumes "ignorant before \<and> ignorant after"
    "negligent before \<and> \<not> negligent after"
    "\<forall> t. culpableIgnorance t \<longleftrightarrow> ignorant t \<and> negligent t"
  shows "(culpableIgnorance before \<and> \<not> culpableIgnorance after) \<and> \<not> (\<forall> t. ignorant t \<longrightarrow> culpableIgnorance t)"
  using assms by blast

lemma identifying_the_enduring_state_of_ignorance_with_continuous_actual_sin_yields_a_fault_at_every_instant:
  fixes lacksKnowledge sinful :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. lacksKnowledge t"
    "\<forall> t. lacksKnowledge t \<longrightarrow> sinful t"
  shows "\<forall> t. sinful t"
  using assms by blast

lemma the_positive_duty_to_acquire_knowledge_does_not_make_the_uninstructed_person_commit_an_actual_omission_at_every_instant:
  fixes rest instruction :: "'t"
    and appropriate obligation ignorant omission :: "'t \<Rightarrow> bool"
  assumes "\<not> appropriate rest"
    "\<forall> t. obligation t \<longrightarrow> appropriate t"
    "ignorant rest \<and> ignorant instruction"
    "obligation instruction"
    "\<forall> t. omission t \<longleftrightarrow> obligation t \<and> ignorant t"
  shows "(\<not> (\<forall> t. obligation t) \<and> (\<not> omission rest \<and> omission instruction)) \<and> \<not> (\<forall> t. ignorant t \<longrightarrow> omission t)"
proof -
 note lim = an_affirmative_precept_need_not_bind_at_every_instant[where appropriate=appropriate and presentlyObligatory=obligation and occasion=rest, OF assms(1,2)]
 show ?thesis
 proof (rule conjI)
   show "\<not> (\<forall> t. obligation t) \<and> (\<not> omission rest \<and> omission instruction)"
   proof (rule conjI)
     show "\<not> (\<forall> t. obligation t)" by (rule lim)
     show "\<not> omission rest \<and> omission instruction" using assms by blast
   qed
   show "\<not> (\<forall> t. ignorant t \<longrightarrow> omission t)" using assms by blast
 qed
qed

lemma the_warning_to_a_person_refusing_the_apostles_instruction_and_the_child_unable_to_grasp_a_subtlety_have_different_scopes:
  fixes disobedient little :: "'p"
    and disregards lacksSubtlety ignorant liable culpable :: "'p \<Rightarrow> bool"
  assumes "disregards disobedient \<and> lacksSubtlety little"
    "\<forall> p. disregards p \<longrightarrow> liable p"
    "\<forall> p. liable p \<longrightarrow> culpable p"
    "\<forall> p. lacksSubtlety p \<longrightarrow> ignorant p"
    "\<not> culpable little"
  shows "(liable disobedient \<and> culpable disobedient) \<and> (ignorant little \<and> \<not> culpable little) \<and> \<not> (\<forall> p. ignorant p \<longrightarrow> culpable p)"
  using assms by blast

lemma the_geometrical_theorem_the_officials_duty_and_the_impossible_inquiry_separate_capacity_obligation_and_culpable_neglect:
  fixes office geometry inaccessible :: "'c"
    and able knows owes invincible negligent :: "'c \<Rightarrow> bool"
  assumes "able office \<and> owes office \<and> \<not> knows office"
    "able geometry \<and> \<not> owes geometry"
    "invincible inaccessible"
    "\<forall> c. invincible c \<longrightarrow> \<not> able c"
    "\<forall> c. negligent c \<longrightarrow> owes c \<and> able c"
    "\<forall> c. able c \<longrightarrow> owes c \<longrightarrow> \<not> knows c \<longrightarrow> negligent c"
  shows "(negligent office \<and> \<not> negligent geometry \<and> \<not> negligent inaccessible) \<and> \<not> (\<forall> c. able c \<longrightarrow> negligent c)"
proof -
 note imm = invincible_ignorance_is_not_negligence[where invincible=invincible and canLearn=able and duty=owes and negligent=negligent and a=inaccessible, OF assms(3-5)]
 from imm assms(1,2,5,6) show ?thesis by blast
qed

end
