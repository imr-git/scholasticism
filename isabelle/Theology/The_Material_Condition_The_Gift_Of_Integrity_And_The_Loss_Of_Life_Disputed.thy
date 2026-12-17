theory The_Material_Condition_The_Gift_Of_Integrity_And_The_Loss_Of_Life_Disputed
  imports Loss_Of_Original_Integrity Aquinas_SecondaryAgents Aquinas_Paradise The_First_Fall_Two_Kinds_Of_Gravity_And_The_Two_Objects_Of_Deception_Disputed
begin

lemma the_natural_corruptibility_of_bodily_matter_does_not_exclude_a_preserving_gift:
  fixes adam :: "'p"
    and obedient endowed preserved corruptible :: "'p \<Rightarrow> bool"
  assumes "obedient adam"
    "endowed adam"
    "corruptible adam"
    "\<forall> p. obedient p \<longrightarrow> endowed p \<longrightarrow> preserved p"
  shows "preserved adam \<and> corruptible adam"
  by (rule conditional_preservation_differs_from_intrinsic_indissolubility[where adam=adam and obedient=obedient and endowed=endowed and preserved=preserved and dissolubleByNature=corruptible, OF assms])

lemma the_shared_mortality_in_ecclesiastes_does_not_establish_that_every_explanation_of_it_is_shared:
  fixes mortal hadProtection :: "'p \<Rightarrow> bool"
    and human animal :: "'p"
  assumes "mortal human \<and> mortal animal"
    "hadProtection human \<and> \<not> hadProtection animal"
  shows "\<not> (\<forall> a b. mortal a \<longrightarrow> mortal b \<longrightarrow> (hadProtection a \<longleftrightarrow> hadProtection b))"
  using assms by blast

lemma a_personal_act_can_affect_descendants_if_a_shared_condition_depends_on_what_is_transmitted:
  fixes descendant unaffected receivesGift :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. unaffected p \<longrightarrow> receivesGift p"
    "\<forall> p. descendant p \<longrightarrow> \<not> receivesGift p"
  shows "\<forall> p. descendant p \<longrightarrow> \<not> unaffected p"
  using assms by blast

lemma common_descent_alone_implies_equal_timing_of_death_only_under_a_determinacy_assumption:
  fixes inherited :: "'p \<Rightarrow> bool"
    and duration :: "'p \<Rightarrow> nat"
    and first second :: "'p"
  assumes "inherited first \<and> inherited second"
    "duration first \<noteq> duration second"
  shows "\<not> (\<forall> a b. inherited a \<longrightarrow> inherited b \<longrightarrow> duration a = duration b)"
  using assms by blast

lemma wisdoms_denial_of_divine_authorship_excludes_a_penal_order_only_under_an_identification_of_the_two_aspects:
  fixes sourceOfDefect ordersJustly :: "'a \<Rightarrow> bool"
    and caseOfLoss :: "'a"
  assumes "\<not> sourceOfDefect caseOfLoss"
  shows "(\<forall> a. ordersJustly a \<longrightarrow> sourceOfDefect a) \<longrightarrow> \<not> ordersJustly caseOfLoss"
  using assms by blast

lemma the_martyrs_endurance_can_witness_charity_even_when_death_is_suffered_as_a_loss:
  fixes enduresDeath expressesLove excellentAsSign :: "'a \<Rightarrow> bool"
    and testimony :: "'a"
  assumes "enduresDeath testimony"
    "expressesLove testimony"
    "\<forall> a. expressesLove a \<longrightarrow> excellentAsSign a"
  shows "\<exists> a. enduresDeath a \<and> excellentAsSign a"
  by (rule the_value_of_martyrdom_as_a_sign_depends_on_the_charity_it_expresses[where enduresDeath=enduresDeath and expressesGreatCharity=expressesLove and excellentAsSign=excellentAsSign and testimony=testimony, OF assms])

lemma the_absence_of_sensation_in_completed_death_excludes_pain_then_without_excluding_loss:
  fixes living senses pain :: "'s \<Rightarrow> bool"
    and afterDeath :: "'s"
  assumes "\<not> living afterDeath"
    "\<forall> s. senses s \<longrightarrow> living s"
    "\<forall> s. pain s \<longrightarrow> senses s"
  shows "\<not> pain afterDeath"
  using assms by blast

lemma survival_after_the_breach_excludes_immediate_death_but_not_the_immediate_loss_of_protection:
  fixes alive immune :: "'t \<Rightarrow> bool"
    and day :: "'t"
  assumes "alive day"
    "\<not> immune day"
  shows "\<not> (\<forall> t. alive t \<longrightarrow> immune t)"
  using assms by blast

lemma pauls_connection_from_sin_to_death_can_be_read_through_the_loss_of_original_protection:
  fixes retainsIntegrity bodilyProtection :: "'p \<Rightarrow> bool"
    and fallen :: "'p"
  assumes "\<not> retainsIntegrity fallen"
    "\<forall> p. bodilyProtection p \<longrightarrow> retainsIntegrity p"
  shows "\<not> bodilyProtection fallen"
  by (rule loss_of_a_preternatural_gift_can_explain_the_loss_of_its_effect_under_an_explicit_dependency[where retainsIntegrity=retainsIntegrity and retainsOriginalProtection=bodilyProtection and fallen=fallen, OF assms])

lemma an_iron_saws_suitability_for_cutting_does_not_make_its_susceptibility_to_rust_the_purpose_for_which_its_matter_was_chosen:
  fixes propertyOfIron intendedForCutting :: "'f \<Rightarrow> bool"
    and hardness rustLiability :: "'f"
  assumes "propertyOfIron hardness \<and> propertyOfIron rustLiability"
    "intendedForCutting hardness"
    "\<not> intendedForCutting rustLiability"
  shows "(\<exists> f. propertyOfIron f \<and> intendedForCutting f) \<and> \<not> (\<forall> f. propertyOfIron f \<longrightarrow> intendedForCutting f)"
  using assms by blast

lemma an_agreement_as_to_material_corruptibility_leaves_open_a_difference_under_the_account_of_form:
  fixes corruptibleBody incorruptibleForm :: "'p \<Rightarrow> bool"
    and human animal :: "'p"
  assumes "corruptibleBody human \<and> corruptibleBody animal"
    "incorruptibleForm human \<and> \<not> incorruptibleForm animal"
  shows "\<exists> x y. corruptibleBody x \<and> corruptibleBody y \<and> (incorruptibleForm x \<and> \<not> incorruptibleForm y)"
  using assms by blast

lemma the_parents_role_as_principles_of_transmission_extends_loss_of_a_common_protection_to_descendants:
  fixes descendant receives hasOriginalProtection :: "'p \<Rightarrow> bool"
    and sourceRetains :: "bool"
  assumes "\<forall> p. receives p \<longrightarrow> sourceRetains"
    "\<forall> p. descendant p \<longrightarrow> hasOriginalProtection p \<longrightarrow> receives p"
    "\<not> sourceRetains"
  shows "\<forall> p. descendant p \<longrightarrow> \<not> hasOriginalProtection p"
  using assms by blast

lemma unequal_later_outcomes_need_not_differ_in_the_initial_loss_or_be_explained_by_premortal_merit:
  fixes soul :: "'p"
    and beforeUnion naturallyComplete initiallyPerfect :: "'p \<Rightarrow> bool"
    and byPremortalMerit :: "'p \<Rightarrow> bool"
  assumes "initiallyPerfect soul"
    "\<forall> p. initiallyPerfect p \<longrightarrow> naturallyComplete p"
    "\<forall> p. beforeUnion p \<longrightarrow> \<not> naturallyComplete p"
    "\<forall> p. byPremortalMerit p \<longrightarrow> beforeUnion p"
  shows "\<not> byPremortalMerit soul"
proof -
 have "\<not> beforeUnion soul" by (rule prior_disembodied_existence_conflicts_with_the_first_integrity_of_human_nature[where soul=soul and madeBeforeUnion=beforeUnion and naturalCompletion=naturallyComplete and initiallyPerfect=initiallyPerfect, OF assms(1-3)])
 with assms(4) show ?thesis by blast
qed

lemma the_defect_of_death_and_its_order_as_punishment_can_have_distinct_descriptions_in_wisdom_and_augustine:
  fixes fromGod :: "'d \<Rightarrow> bool"
    and defect justOrder :: "'d"
  assumes "\<not> fromGod defect"
    "fromGod justOrder"
  shows "defect \<noteq> justOrder"
  using assms by metis

lemma the_goodness_of_using_a_thing_is_not_determined_by_whether_the_thing_used_is_a_good:
  fixes goodThing goodUse :: "'a \<Rightarrow> bool"
    and law death :: "'a"
  assumes "goodThing law \<and> \<not> goodUse law"
    "\<not> goodThing death \<and> goodUse death"
  shows "(\<not> (\<forall> a. goodThing a \<longrightarrow> goodUse a)) \<and> \<not> (\<forall> a. goodUse a \<longrightarrow> goodThing a)"
  using assms by blast

lemma the_process_of_dying_can_be_felt_before_the_completed_privation_in_which_sensation_has_ceased:
  fixes undergoing completed feels :: "'s \<Rightarrow> bool"
    and process terminus :: "'s"
  assumes "undergoing process \<and> feels process"
    "completed terminus \<and> \<not> feels terminus"
  shows "\<exists> a b. undergoing a \<and> completed b \<and> feels a \<and> \<not> feels b \<and> a \<noteq> b"
  using assms by metis

lemma the_day_a_condition_of_mortality_begins_can_precede_the_day_bodily_life_ends: fixes firstDay interval :: nat assumes "0 < interval" shows "firstDay < firstDay + interval" using assms by simp

end
