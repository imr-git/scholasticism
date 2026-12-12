theory The_Measure_Of_Satisfaction_And_The_Preservation_Of_Freedom
  imports Stages_And_Loss_Of_Charity_Disputed Remission_Contrition_And_The_Scope_Of_Daily_Fault
begin

lemma baptisms_complete_remission_would_extend_to_eucharistic_reception_if_the_common_passion_fixed_the_same_direct_end_for_both:
  fixes baptism meal :: "'r"
    and fromPassion remitsAll :: "'r \<Rightarrow> bool"
  assumes "fromPassion baptism \<and> fromPassion meal"
    "remitsAll baptism"
    "\<forall> x y. fromPassion x \<longrightarrow> fromPassion y \<longrightarrow> remitsAll x \<longrightarrow> remitsAll y"
  shows "remitsAll meal"
  using assms by blast

lemma dying_with_christ_and_being_nourished_in_christ_can_ground_different_direct_ends_for_two_rites_with_one_source:
  fixes baptism meal :: "'r"
    and source :: "'r \<Rightarrow> 's"
    and primaryEnd :: "'r \<Rightarrow> 'e"
  assumes "source baptism = source meal"
    "primaryEnd baptism \<noteq> primaryEnd meal"
  shows "\<not> (\<forall> x y. source x = source y \<longrightarrow> primaryEnd x = primaryEnd y)"
  using assms by blast

lemma the_preeminence_of_the_eucharistic_offering_entails_complete_remission_only_if_an_earlier_offering_already_establishes_the_requisite_bound:
  fixes earlier eucharist :: "'o"
    and atLeastAsGreat :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and fullySatisfies :: "'o \<Rightarrow> bool"
  assumes "atLeastAsGreat eucharist earlier"
    "fullySatisfies earlier"
    "\<forall> a b. atLeastAsGreat a b \<longrightarrow> fullySatisfies b \<longrightarrow> fullySatisfies a"
  shows "fullySatisfies eucharist"
  using assms by blast

lemma partial_satisfaction_in_the_older_offerings_does_not_establish_the_unqualified_premise_used_in_the_greater_offering_argument:
  fixes earlier :: "'o"
    and someRelief intrinsicTotal appliedTotal :: "'o \<Rightarrow> bool"
  assumes "someRelief earlier"
    "\<not> intrinsicTotal earlier \<and> \<not> appliedTotal earlier"
  shows "someRelief earlier \<and> \<not> (\<forall> caseOfOffering. someRelief caseOfOffering \<longrightarrow> intrinsicTotal caseOfOffering \<and> appliedTotal caseOfOffering)"
  using assms by blast

lemma passing_from_one_part_of_a_debt_to_every_part_needs_uniform_application_as_well_as_infinite_intrinsic_worth:
  fixes firstPart :: "'p"
    and canCover applied remitted :: "'p \<Rightarrow> bool"
  assumes "remitted firstPart"
    "\<forall> p. canCover p"
    "\<forall> p. remitted firstPart \<longrightarrow> applied p"
    "\<forall> p. canCover p \<longrightarrow> applied p \<longrightarrow> remitted p"
  shows "\<forall> p. remitted p"
  using assms by blast

lemma the_part_of_a_debt_actually_appropriated_can_fall_short_of_the_debt_despite_sufficient_intrinsic_worth:
  fixes worth debt applied :: "nat"
  assumes "debt \<le> worth"
    "applied < debt"
  shows "debt \<le> worth \<and> applied \<noteq> debt"
  by (rule an_offering_of_sufficient_worth_need_not_cancel_an_entire_debt_in_each_recipient[where intrinsicWorth=worth and debt=debt and appropriated=applied, OF assms(1-2)])

lemma an_authorized_further_satisfaction_would_be_superfluous_if_every_previous_reception_had_cleared_the_whole_debt:
  fixes person :: "'p"
    and receives furtherSatisfaction cleared :: "'p \<Rightarrow> bool"
  assumes "receives person"
    "furtherSatisfaction person"
    "\<forall> p. furtherSatisfaction p \<longrightarrow> \<not> cleared p"
  shows "\<not> (\<forall> p. receives p \<longrightarrow> cleared p)"
  using assms by blast

lemma the_widows_two_coins_show_that_a_lesser_visible_amount_need_not_mark_a_lesser_offering_in_the_comparison_that_christ_makes:
  fixes widow rich :: "'p"
    and lessMaterial countsForMore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "lessMaterial widow rich"
    "countsForMore widow rich"
  shows "\<not> (\<forall> x y. lessMaterial x y \<longrightarrow> \<not> countsForMore x y)"
  using assms by blast

lemma a_later_fall_refutes_a_preservative_meaning_only_if_preservation_guarantees_permanent_impeccability:
  fixes person :: "'p"
    and worthy laterFalls preventiveHelp :: "'p \<Rightarrow> bool"
  assumes "worthy person \<and> laterFalls person"
    "\<forall> p. preventiveHelp p \<longrightarrow> \<not> laterFalls p"
  shows "\<not> (\<forall> p. worthy p \<longrightarrow> preventiveHelp p)"
  using assms by blast

lemma receiving_a_real_defense_against_sin_and_retaining_the_wayfarers_ability_to_sin_can_coexist:
  fixes person :: "'p"
    and strengthened receivesAid canFall :: "'p \<Rightarrow> bool"
  assumes "strengthened person"
    "\<forall> p. strengthened p \<longrightarrow> receivesAid p"
    "canFall person"
  shows "receivesAid person \<and> canFall person"
  by (rule spiritual_strength_can_protect_against_future_sin_without_implying_impeccability[where person=person and fortified=strengthened and receivesPreventiveHelp=receivesAid and canStillFall=canFall, OF assms(1-3)])

lemma the_possibility_of_losing_charity_would_exclude_its_preservative_role_if_every_preservative_cause_were_irrevocable:
  fixes charity :: "'g"
    and canBeLost preservative :: "'g \<Rightarrow> bool"
  assumes "canBeLost charity"
    "\<forall> g. preservative g \<longrightarrow> \<not> canBeLost g"
  shows "\<not> preservative charity"
  using assms by blast

lemma a_later_loss_from_mutable_choice_does_not_retroactively_make_departure_the_aim_of_the_earlier_charity:
  fixes person :: "'p"
    and intendsGood laterDeparts intendsDeparture :: "'p \<Rightarrow> bool"
  assumes "intendsGood person"
    "\<forall> p. intendsGood p \<longrightarrow> \<not> intendsDeparture p"
    "laterDeparts person"
  shows "\<not> (\<forall> p. laterDeparts p \<longrightarrow> intendsDeparture p)"
  by (rule a_later_failure_can_contradict_an_original_intention_without_being_part_of_that_original_intention[where person=person and intendedToContinue=intendsGood and laterCeased=laterDeparts and intendedToCease=intendsDeparture, OF assms(1-3)])

lemma excluding_direct_reduction_of_the_inclination_to_sin_would_rule_out_protection_only_if_all_protection_required_that_direct_effect:
  fixes meal :: "'r"
    and directlyReduces protects :: "'r \<Rightarrow> bool"
  assumes "\<not> directlyReduces meal"
    "\<forall> r. protects r \<longrightarrow> directlyReduces r"
  shows "\<not> protects meal"
  using assms by blast

lemma growth_of_charity_can_indirectly_diminish_cupidity_even_when_the_direct_effect_is_strengthening_in_the_good:
  fixes meal :: "'r"
    and growsCharity strengthens lessensCupidity :: "'r \<Rightarrow> bool"
  assumes "growsCharity meal"
    "strengthens meal"
    "\<forall> r. growsCharity r \<longrightarrow> lessensCupidity r"
  shows "strengthens meal \<and> lessensCupidity meal"
  using assms by blast

lemma the_promise_of_not_dying_can_be_read_as_protection_from_spiritual_death_when_a_bodily_guarantee_is_excluded:
  fixes bodilyGuarantee spiritualPromise :: "bool"
  assumes "bodilyGuarantee \<or> spiritualPromise"
    "\<not> bodilyGuarantee"
  shows "spiritualPromise"
  using assms by blast

lemma inward_strength_and_an_outward_defense_are_two_ways_of_preserving_a_life_still_vulnerable_to_harm:
  fixes person :: "'p"
    and unitedToChrist markedByPassion inwardStrength externalDefense :: "'p \<Rightarrow> bool"
  assumes "unitedToChrist person"
    "markedByPassion person"
    "\<forall> p. unitedToChrist p \<longrightarrow> inwardStrength p"
    "\<forall> p. markedByPassion p \<longrightarrow> externalDefense p"
  shows "inwardStrength person \<and> externalDefense person"
  using assms by blast

end
