theory Loss_Of_Protection_And_The_Two_Times_Of_Restoration
  imports Measure_Form_And_Order_At_Four_Levels_Of_Good
begin

lemma unequal_bodily_effects_despite_an_equal_inherited_condition_refute_a_determination_by_that_condition_alone:
  fixes first second :: "'p"
    and inherited :: "'p \<Rightarrow> 'c"
    and condition :: "'p \<Rightarrow> 'e"
  assumes "inherited first = inherited second"
    "condition first \<noteq> condition second"
  shows "\<not> (\<forall> p q. inherited p = inherited q \<longrightarrow> condition p = condition q)"
  using assms by blast

lemma the_same_removal_can_leave_different_effects_when_what_was_previously_protected_has_different_properties:
  fixes first second :: "'p"
    and removal :: "'p \<Rightarrow> 'i"
    and constitution :: "'p \<Rightarrow> 'n"
    and resulting :: "'n \<Rightarrow> 'e"
    and effect :: "'p \<Rightarrow> 'e"
  assumes "removal first = removal second"
    "\<forall> p. effect p = resulting (constitution p)"
    "resulting (constitution first) \<noteq> resulting (constitution second)"
  shows "(removal first = removal second \<and> effect first \<noteq> effect second) \<and> \<not> (\<forall> p q. removal p = removal q \<longrightarrow> effect p = effect q)"
  using assms by metis

lemma the_persistence_of_mortality_after_remission_refutes_the_assumption_that_every_effect_must_cease_when_guilt_ceases:
  fixes baptized :: "'s"
    and guilty mortal :: "'s \<Rightarrow> bool"
  assumes "\<not> guilty baptized"
    "mortal baptized"
  shows "\<not> (\<forall> s. \<not> guilty s \<longrightarrow> \<not> mortal s)"
  using assms by blast

lemma the_same_divine_restorer_can_remit_present_guilt_and_later_give_life_to_the_body_without_requiring_simultaneous_recovery:
  fixes present future :: "'s"
    and spirit remitted passible quickened :: "'s \<Rightarrow> bool"
  assumes "spirit present \<and> remitted present"
    "passible present"
    "spirit present \<longrightarrow> quickened future"
    "\<forall> s. quickened s \<longrightarrow> \<not> passible s"
  shows "(remitted present \<and> passible present) \<and> (quickened future \<and> \<not> passible future) \<and> present \<noteq> future"
  using assms by blast

lemma lesser_personal_culpability_would_exclude_bodily_harm_only_if_that_harm_were_monotonic_in_the_gravity_of_personal_guilt:
  fixes actual inherited :: "'f"
    and stronger :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and causesBodily :: "'f \<Rightarrow> bool"
  assumes "stronger actual inherited"
    "\<not> causesBodily actual"
    "\<forall> x y. stronger x y \<longrightarrow> causesBodily y \<longrightarrow> causesBodily x"
  shows "\<not> causesBodily inherited"
  using assms by blast

lemma a_bodily_effect_of_an_immoderate_act_can_be_explained_through_its_material_action_without_making_ordinary_grace_a_guarantee_of_bodily_protection:
  fixes eating :: "'a"
    and excessive bodilyChange guilty losesGrace :: "'a \<Rightarrow> bool"
    and giftPreserves :: "bool"
  assumes "excessive eating"
    "\<forall> a. excessive a \<longrightarrow> bodilyChange a"
    "guilty eating"
    "\<forall> a. guilty a \<longrightarrow> losesGrace a"
    "\<not> giftPreserves"
  shows "(bodilyChange eating \<and> losesGrace eating) \<and> \<not> giftPreserves"
  using assms by blast

lemma the_two_links_in_pauls_romans_five_sentence_place_death_downstream_of_sin_without_making_it_the_sinners_intended_end:
  fixes first sin death :: "'e"
    and through remote :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "through first sin"
    "through sin death"
    "\<forall> x y z. through x y \<longrightarrow> through y z \<longrightarrow> remote x z"
  shows "remote first death \<and> (\<exists> intermediate. through first intermediate \<and> through intermediate death)"
  using assms by blast

lemma removing_original_justice_can_expose_the_body_to_its_own_corruptibility_without_the_agent_intending_death_as_an_end:
  fixes first :: "'p"
    and losesJustice losesProtection corruptible exposed intendsDeath :: "'p \<Rightarrow> bool"
  assumes "losesJustice first"
    "corruptible first"
    "\<forall> p. losesJustice p \<longrightarrow> losesProtection p"
    "\<forall> p. corruptible p \<longrightarrow> losesProtection p \<longrightarrow> exposed p"
    "\<not> intendsDeath first"
  shows "(exposed first \<and> \<not> intendsDeath first) \<and> \<not> (\<forall> p. exposed p \<longrightarrow> intendsDeath p)"
proof -
 note x = loss_of_a_preserving_gift_can_account_for_mortality[where losesJustice=losesJustice and losesProtection=losesProtection and corruptible=corruptible and exposed=exposed and a=first, OF assms(1-4)]
 from x assms(5) show ?thesis by blast
qed

end
