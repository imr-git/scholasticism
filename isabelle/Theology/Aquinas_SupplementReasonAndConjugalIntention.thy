theory Aquinas_SupplementReasonAndConjugalIntention
  imports Aquinas_SupplementMarriageAndCommonEnds
begin

lemma pauls_simile_requires_abstinence_on_the_assumption_that_the_comparison_preserves_the_particular_omission:
  fixes unmarried married :: "'e"
    and abstains :: "'e \<Rightarrow> bool"
    and resembles :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "abstains unmarried"
      "resembles married unmarried"
      "(\<forall> x y. resembles x y \<longrightarrow> abstains y \<longrightarrow> abstains x)"
  shows "abstains married"
  using assms by blast

lemma a_temporary_preclusion_of_revelation_proves_fault_only_if_every_such_preclusion_breaks_union_with_god_in_grace:
  fixes marriageAct :: "'e"
    and precludesPresentContemplation breaksUnionWithGod fault :: "'e \<Rightarrow> bool"
  assumes "precludesPresentContemplation marriageAct"
      "(\<forall> x. precludesPresentContemplation x \<longrightarrow> breaksUnionWithGod x)"
      "(\<forall> x. breaksUnionWithGod x \<longrightarrow> fault x)"
  shows "fault marriageAct"
  using assms by blast

lemma the_universal_fault_claim_requires_the_disorder_accompanying_an_act_to_constitute_an_intrinsic_fault_of_that_act:
  fixes marital hasConcupiscence intrinsicallyWrong fault :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. marital x \<longrightarrow> hasConcupiscence x)"
      "(\<forall> x. hasConcupiscence x \<longrightarrow> intrinsicallyWrong x)"
      "(\<forall> x. intrinsicallyWrong x \<longrightarrow> fault x)"
  shows "(\<forall> x. marital x \<longrightarrow> fault x)"
  using assms by blast

lemma the_need_for_an_excusing_good_would_prove_fault_if_every_excused_act_remained_faulty:
  fixes maritalAct :: "'e"
    and needsExcusingGood faulty :: "'e \<Rightarrow> bool"
  assumes "needsExcusingGood maritalAct"
      "(\<forall> x. needsExcusingGood x \<longrightarrow> faulty x)"
  shows "faulty maritalAct"
  using assms by blast

lemma a_shared_natural_end_transfers_the_judgment_of_adultery_only_if_natural_kind_determines_moral_kind:
  fixes adultery marriageAct :: "'e"
    and naturalKind :: "'e \<Rightarrow> 'f"
    and moralKind :: "'e \<Rightarrow> 'g"
    and wrongful :: "'g \<Rightarrow> bool"
  assumes "naturalKind adultery = naturalKind marriageAct"
      "(\<forall> x y. naturalKind x = naturalKind y \<longrightarrow> moralKind x = moralKind y)"
      "wrongful (moralKind adultery)"
  shows "wrongful (moralKind marriageAct)"
  using assms by metis

lemma absorption_of_present_attention_excludes_virtue_only_if_it_removes_rational_order:
  fixes act :: "'e"
    and absorbsAttention removesRationalOrder contraryToVirtue :: "'e \<Rightarrow> bool"
  assumes "absorbsAttention act"
      "(\<forall> x. absorbsAttention x \<longrightarrow> removesRationalOrder x)"
      "(\<forall> x. removesRationalOrder x \<longrightarrow> contraryToVirtue x)"
  shows "contraryToVirtue act"
  using assms by blast

lemma apostolic_approval_of_procreation_supplies_a_permitted_marital_act_when_the_approved_end_requires_it:
  fixes couple :: "'e"
    and approvedProcreation hasPermittedMaritalAct :: "'e \<Rightarrow> bool"
  assumes "approvedProcreation couple"
      "(\<forall> x. approvedProcreation x \<longrightarrow> hasPermittedMaritalAct x)"
  shows "(\<exists> x. hasPermittedMaritalAct x)"
  using assms by blast

lemma the_pauline_precept_gives_an_instance_in_which_a_conjugal_act_is_not_a_sin:
  fixes dueAct :: "'e"
    and marital commanded sinful :: "'e \<Rightarrow> bool"
  assumes "marital dueAct"
      "commanded dueAct"
      "(\<forall> x. commanded x \<longrightarrow> \<not> sinful x)"
  shows "(\<exists> x. marital x \<and> \<not> sinful x)"
  using assms by blast

lemma a_qualified_comparison_can_preserve_detachment_while_permitting_the_use_to_which_it_applies:
  fixes marriage worldlyGoods :: "'e"
    and usePermitted enjoymentAsFinalEndForbidden :: "'e \<Rightarrow> bool"
  assumes "usePermitted worldlyGoods"
      "enjoymentAsFinalEndForbidden worldlyGoods"
      "usePermitted worldlyGoods \<and> enjoymentAsFinalEndForbidden worldlyGoods \<longrightarrow> usePermitted marriage \<and> enjoymentAsFinalEndForbidden marriage"
  shows "usePermitted marriage \<and> enjoymentAsFinalEndForbidden marriage"
  using assms by blast

lemma a_lawful_occupation_may_interrupt_contemplation_without_breaking_the_habit_of_grace:
  fixes ordinaryOccupation maritalAct :: "'e"
    and lawful precludesContemplation destroysHabit :: "'e \<Rightarrow> bool"
  assumes "lawful ordinaryOccupation \<and> precludesContemplation ordinaryOccupation"
      "(\<forall> x. lawful x \<longrightarrow> \<not> destroysHabit x)"
      "precludesContemplation maritalAct"
  shows "\<not> ((\<forall> x. precludesContemplation x \<longrightarrow> destroysHabit x)) \<and> precludesContemplation maritalAct"
  using assms by blast

lemma a_penal_impairment_in_a_power_does_not_imply_present_fault_without_consent_to_disorder:
  fixes act :: "'e"
    and penalImpairment presentFault consentsToDisorder :: "'e \<Rightarrow> bool"
  assumes "penalImpairment act"
      "\<not> consentsToDisorder act"
      "(\<forall> x. presentFault x \<longrightarrow> consentsToDisorder x)"
  shows "penalImpairment act \<and> \<not> presentFault act"
  using assms by blast

lemma full_excuse_can_remove_all_fault_even_when_an_act_has_an_outward_likeness_to_disorder:
  fixes act :: "'e"
    and resemblesDisorder fullyExcused remainsAtFault :: "'e \<Rightarrow> bool"
  assumes "resemblesDisorder act"
      "fullyExcused act"
      "(\<forall> x. fullyExcused x \<longrightarrow> \<not> remainsAtFault x)"
  shows "(\<exists> x. resemblesDisorder x \<and> \<not> remainsAtFault x)"
  using assms by blast

lemma a_circumstance_can_distinguish_the_moral_species_of_acts_with_one_natural_endpoint:
  fixes marriageAct adultery :: "'e"
    and naturalKind :: "'e \<Rightarrow> 'f"
    and moralKind :: "'e \<Rightarrow> 'g"
    and withSpouse :: "'e \<Rightarrow> bool"
  assumes "naturalKind marriageAct = naturalKind adultery"
      "withSpouse marriageAct \<and> \<not> withSpouse adultery"
      "(\<forall> x y. withSpouse x \<longrightarrow> \<not> withSpouse y \<longrightarrow> moralKind x \<noteq> moralKind y)"
  shows "naturalKind marriageAct = naturalKind adultery \<and> moralKind marriageAct \<noteq> moralKind adultery"
  using assms by blast

lemma a_prior_rational_choice_can_order_an_act_during_which_reason_is_not_currently_deliberating:
  fixes act :: "'e"
    and previouslyOrdered currentlyDeliberating morallyDisordered :: "'e \<Rightarrow> bool"
  assumes "previouslyOrdered act"
      "\<not> currentlyDeliberating act"
      "(\<forall> x. previouslyOrdered x \<longrightarrow> \<not> morallyDisordered x)"
  shows "\<not> ((\<forall> x. \<not> currentlyDeliberating x \<longrightarrow> morallyDisordered x))"
  using assms by blast

lemma denial_of_every_reward_would_exclude_merit_under_the_reward_relation:
  fixes act :: "'e"
    and earnsReward meritorious :: "'e \<Rightarrow> bool"
  assumes "\<not> earnsReward act"
      "(\<forall> x. meritorious x \<longrightarrow> earnsReward x)"
  shows "\<not> meritorious act"
  using assms by blast

lemma praise_for_renunciation_excludes_merit_only_if_no_meritorious_act_may_be_set_aside_for_a_greater_good:
  fixes conjugalAct :: "'e"
    and praisedToForego meritorious :: "'e \<Rightarrow> bool"
  assumes "praisedToForego conjugalAct"
      "(\<forall> x. meritorious x \<longrightarrow> \<not> praisedToForego x)"
  shows "\<not> meritorious conjugalAct"
  using assms by blast

lemma receiving_a_concession_excludes_merit_only_if_merit_cannot_attach_to_the_use_of_a_benefit:
  fixes act :: "'e"
    and usesConcession receivesBenefit meritorious :: "'e \<Rightarrow> bool"
  assumes "usesConcession act"
      "(\<forall> x. usesConcession x \<longrightarrow> receivesBenefit x)"
      "(\<forall> x. receivesBenefit x \<longrightarrow> \<not> meritorious x)"
  shows "\<not> meritorious act"
  using assms by blast

lemma a_pleasurable_act_excludes_merit_only_if_pleasure_precludes_every_kind_of_difficulty_required_for_merit:
  fixes act :: "'e"
    and pleasurable difficult meritorious :: "'e \<Rightarrow> bool"
  assumes "pleasurable act"
      "(\<forall> x. pleasurable x \<longrightarrow> \<not> difficult x)"
      "(\<forall> x. meritorious x \<longrightarrow> difficult x)"
  shows "\<not> meritorious act"
  using assms by blast

lemma the_first_movement_excludes_merit_if_it_is_always_venially_disordered_in_the_act:
  fixes act :: "'e"
    and firstMovement veniallyDisordered meritorious :: "'e \<Rightarrow> bool"
  assumes "firstMovement act"
      "(\<forall> x. firstMovement x \<longrightarrow> veniallyDisordered x)"
      "(\<forall> x. veniallyDisordered x \<longrightarrow> \<not> meritorious x)"
  shows "\<not> meritorious act"
  using assms by blast

lemma charity_and_fulfillment_of_the_command_supply_a_case_of_merit:
  fixes dueAct :: "'e"
    and fulfillsPrecept fromCharity meritorious :: "'e \<Rightarrow> bool"
  assumes "fulfillsPrecept dueAct"
      "fromCharity dueAct"
      "(\<forall> x. fulfillsPrecept x \<longrightarrow> fromCharity x \<longrightarrow> meritorious x)"
  shows "meritorious dueAct"
  using assms by blast

lemma rendering_a_due_can_merit_through_the_virtue_of_justice:
  fixes dueAct :: "'e"
    and rendersDue actOfJustice meritorious :: "'e \<Rightarrow> bool"
  assumes "rendersDue dueAct"
      "(\<forall> x. rendersDue x \<longrightarrow> actOfJustice x)"
      "(\<forall> x. actOfJustice x \<longrightarrow> meritorious x)"
  shows "meritorious dueAct"
  using assms by blast

datatype conjugal_intention = ConjugalJustice | ConjugalReligion | BoundedDesire | UnboundedDesire
datatype conjugal_assessment = MeritoriousConjugalAct | VenialConjugalAct | MortalConjugalAct
fun assess_conjugal_intention :: "conjugal_intention \<Rightarrow> conjugal_assessment" where
  "assess_conjugal_intention ConjugalJustice = MeritoriousConjugalAct" |
  "assess_conjugal_intention ConjugalReligion = MeritoriousConjugalAct" |
  "assess_conjugal_intention BoundedDesire = VenialConjugalAct" |
  "assess_conjugal_intention UnboundedDesire = MortalConjugalAct"

lemma the_assessment_of_a_deliberate_act_in_grace_distinguishes_two_virtuous_intentions_and_two_extents_of_desire:
  "(assess_conjugal_intention motive = MeritoriousConjugalAct \<longleftrightarrow> motive = ConjugalJustice \<or> motive = ConjugalReligion) \<and>
   (assess_conjugal_intention motive = VenialConjugalAct \<longleftrightarrow> motive = BoundedDesire) \<and>
   (assess_conjugal_intention motive = MortalConjugalAct \<longleftrightarrow> motive = UnboundedDesire)"
  by (cases motive) simp_all

lemma the_absence_of_an_accidental_reward_for_labor_can_coexist_with_substantial_merit_from_charity:
  fixes act :: "'e"
    and hasCharity hasLabor substantialMerit laborReward :: "'e \<Rightarrow> bool"
  assumes "hasCharity act"
      "\<not> hasLabor act"
      "(\<forall> x. hasCharity x \<longrightarrow> substantialMerit x)"
      "(\<forall> x. laborReward x \<longrightarrow> hasLabor x)"
  shows "substantialMerit act \<and> \<not> laborReward act"
  using assms by blast

lemma choosing_a_higher_positive_merit_is_compatible_with_the_merit_of_the_lower_good:
  fixes lesser greater :: "'e"
    and merit :: "'e \<Rightarrow> nat"
  assumes "0 < merit lesser"
      "merit lesser < merit greater"
  shows "0 < merit lesser \<and> 0 < merit greater \<and> merit lesser \<noteq> merit greater"
  using assms by auto

lemma a_good_use_of_a_granted_benefit_can_merit_even_when_a_tolerated_fault_cannot:
  fixes permittedGood toleratedFault :: "'e"
    and granted wellUsed meritorious venial :: "'e \<Rightarrow> bool"
  assumes "granted permittedGood \<and> wellUsed permittedGood"
      "(\<forall> x. granted x \<longrightarrow> wellUsed x \<longrightarrow> meritorious x)"
      "venial toleratedFault"
      "(\<forall> x. venial x \<longrightarrow> \<not> meritorious x)"
  shows "meritorious permittedGood \<and> \<not> meritorious toleratedFault"
  using assms by blast

lemma difficulty_in_ordering_the_mean_can_be_present_without_laborious_effort:
  fixes act :: "'e"
    and difficultyOfMean laborious eligibleEssential eligibleAccidental :: "'e \<Rightarrow> bool"
  assumes "difficultyOfMean act"
      "\<not> laborious act"
      "(\<forall> x. difficultyOfMean x \<longrightarrow> eligibleEssential x)"
      "(\<forall> x. eligibleAccidental x \<longrightarrow> laborious x)"
  shows "eligibleEssential act \<and> \<not> eligibleAccidental act"
  using assms by blast

lemma a_first_movement_toward_an_ordered_good_fails_the_authors_condition_for_venial_fault_as_a_first_movement:
  fixes movement :: "'e"
    and target :: "'e \<Rightarrow> 'f"
    and disordered :: "'f \<Rightarrow> bool"
    and veniallyFaultyFirstMovement :: "'e \<Rightarrow> bool"
  assumes "\<not> disordered (target movement)"
      "(\<forall> x. veniallyFaultyFirstMovement x \<longrightarrow> disordered (target x))"
  shows "\<not> veniallyFaultyFirstMovement movement"
  using assms by blast

end
