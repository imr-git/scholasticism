theory Aquinas_AdamsConditionalPreservationAndTheHealthOfTheRisenBody
  imports Aquinas_TheShepherdsFreeSubjectsAndTheServiceOfCounsel Nature_Fault_And_Goodwill_Disputed Lombard_Rib_And_Immortality_Arguments
begin

lemma mortality_in_the_definition_of_the_human_species_is_compatible_with_the_prevention_of_death_on_a_given_course:
  fixes adam :: "'state"
    and obedient endowed preserved dissoluble :: "'state \<Rightarrow> bool"
  assumes "obedient adam"
    "endowed adam"
    "dissoluble adam"
    "\<forall> t. obedient t \<longrightarrow> endowed t \<longrightarrow> preserved t"
  shows "(preserved adam \<and> dissoluble adam) \<and> \<not> (\<forall> t. dissoluble t \<longrightarrow> \<not> preserved t)"
  using conditional_preservation_differs_from_intrinsic_indissolubility[where adam=adam and obedient=obedient and endowed=endowed and preserved=preserved and dissolubleByNature=dissoluble, OF assms] by blast

lemma a_change_in_the_presence_of_a_preserving_gift_need_not_be_a_change_of_the_bodys_natural_kind:
  fixes early late :: "'stage"
    and kind :: "'stage \<Rightarrow> 'species"
    and preserved :: "'stage \<Rightarrow> bool"
  assumes "kind early = kind late"
    "preserved early \<and> \<not> preserved late"
  shows "early \<noteq> late \<and> kind early = kind late \<and> \<not> (\<forall> x y. kind x = kind y \<longrightarrow> preserved x \<longrightarrow> preserved y)"
  using assms by blast

lemma recovery_of_remitting_grace_does_not_entail_recovery_of_every_benefit_before_the_fall:
  fixes first penitent :: "'stage"
    and grace bodilyProtection remitted :: "'stage \<Rightarrow> bool"
  assumes "grace first \<and> bodilyProtection first"
    "grace penitent \<and> remitted penitent \<and> \<not> bodilyProtection penitent"
  shows "(grace first \<and> grace penitent) \<and> first \<noteq> penitent \<and> \<not> (\<forall> x. grace x \<longrightarrow> bodilyProtection x)"
  using assms by blast

lemma a_future_promise_of_irrevocable_life_does_not_exclude_an_earlier_conditional_freedom_from_death:
  fixes trial reward :: "'state"
    and dies canDie :: "'state \<Rightarrow> bool"
  assumes "\<not> dies trial \<and> canDie trial"
    "\<not> canDie reward"
    "\<forall> t. dies t \<longrightarrow> canDie t"
  shows "(\<not> dies trial \<and> \<not> dies reward) \<and> trial \<noteq> reward \<and> \<not> (\<forall> t. \<not> dies t \<longrightarrow> \<not> canDie t)"
  using assms by blast

lemma the_entry_of_human_death_through_sin_excludes_prior_death_under_the_same_kind_of_historical_dependence:
  fixes first afterFault :: "'period"
    and humanSin humanDeath :: "'period \<Rightarrow> bool"
  assumes "\<not> humanSin first"
    "humanDeath afterFault"
    "\<forall> t. humanDeath t \<longrightarrow> humanSin t"
  shows "\<not> humanDeath first \<and> humanSin afterFault \<and> first \<noteq> afterFault"
  using assms by blast

lemma the_angel_and_the_heavenly_body_exclude_material_corruption_for_different_reasons_in_the_physics_used_by_aquinas:
  fixes angel sky :: "'being"
    and current :: "'form"
    and angelic corruptible losesForm material :: "'being \<Rightarrow> bool"
    and receives :: "'being \<Rightarrow> 'form \<Rightarrow> bool"
  assumes "angelic angel"
    "\<forall> x. corruptible x \<longrightarrow> losesForm x"
    "\<forall> x. losesForm x \<longrightarrow> material x"
    "\<forall> x. angelic x \<longrightarrow> \<not> material x"
    "material sky"
    "\<forall> f. receives sky f \<longrightarrow> f = current"
    "corruptible sky \<longrightarrow> (\<exists> f. receives sky f \<and> f \<noteq> current)"
  shows "(\<not> corruptible angel \<and> \<not> corruptible sky) \<and> \<not> (\<forall> x. \<not> corruptible x \<longrightarrow> \<not> material x)"
  using a_subsisting_form_is_naturally_incorruptible[where angel=angelic and corruptible=corruptible and losesForm=losesForm and material=material, OF assms(2,3,4)] assms by blast

lemma the_risen_bodys_reception_of_incorruption_does_not_assign_to_the_body_the_act_of_enjoying_god:
  fixes saint :: "'human"
    and enjoys :: "'human \<Rightarrow> bool"
    and bodyOf :: "'human \<Rightarrow> 'body"
    and incorrupt bodilyFruition :: "'body \<Rightarrow> bool"
  assumes "enjoys saint"
    "\<forall> p. enjoys p \<longrightarrow> incorrupt (bodyOf p)"
    "\<not> bodilyFruition (bodyOf saint)"
  shows "(\<exists> b. incorrupt b \<and> \<not> bodilyFruition b) \<and> \<not> (\<forall> b. incorrupt b \<longrightarrow> bodilyFruition b)"
  using bodily_participation_in_beatitude_can_be_consequent_on_the_souls_fruition[where enjoysGod=enjoys and bodyOf=bodyOf and sharesInIncorruption=incorrupt and directlyKnowsGod=bodilyFruition and person=saint, OF assms] by blast

lemma the_external_preservation_recounted_in_ambrosiaster_can_be_derived_without_his_assigning_an_inherent_supernatural_power_to_the_soul:
  fixes faithful :: "'course"
    and obeys access eats preserved :: "'course \<Rightarrow> bool"
  assumes "obeys faithful"
    "\<forall> c. obeys c \<longrightarrow> access c"
    "\<forall> c. access c \<longrightarrow> eats c"
    "\<forall> c. eats c \<longrightarrow> preserved c"
  shows "(access faithful \<and> preserved faithful) \<and> (\<exists> inward :: 'course \<Rightarrow> bool. preserved faithful \<and> \<not> inward faithful) \<and> (\<exists> inward :: 'course \<Rightarrow> bool. preserved faithful \<and> inward faithful)"
  proof -
  have e: "access faithful" and p: "preserved faithful" using assms by blast+
  have n: "preserved faithful \<and> \<not> (\<lambda>_::'course. False) faithful" using p by simp
  have y: "preserved faithful \<and> (\<lambda>_::'course. True) faithful" using p by simp
  show ?thesis using e p n y by blast
qed

lemma the_single_reply_to_the_first_two_objections_leaves_intrinsic_mortality_in_place_under_an_extrinsic_preservation:
  fixes adam :: "'state"
    and obedient endowed preserved dissoluble :: "'state \<Rightarrow> bool"
  assumes "obedient adam"
    "endowed adam"
    "dissoluble adam"
    "\<forall> t. obedient t \<longrightarrow> endowed t \<longrightarrow> preserved t"
  shows "(dissoluble adam \<and> preserved adam) \<and> \<not> (\<forall> t. preserved t \<longrightarrow> \<not> dissoluble t)"
  using mortality_in_the_definition_of_the_human_species_is_compatible_with_the_prevention_of_death_on_a_given_course[where adam=adam and obedient=obedient and endowed=endowed and preserved=preserved and dissoluble=dissoluble, OF assms] by blast

lemma forgiveness_and_the_capacity_for_merit_after_repentance_can_precede_the_body_repaired_in_christ:
  fixes penance resurrection :: "'stage"
    and forgiven canMerit restoredBody :: "'stage \<Rightarrow> bool"
  assumes "forgiven penance \<and> canMerit penance \<and> \<not> restoredBody penance"
    "restoredBody resurrection"
  shows "(forgiven penance \<and> canMerit penance) \<and> penance \<noteq> resurrection \<and> \<not> (\<forall> t. forgiven t \<longrightarrow> restoredBody t)"
  using assms by blast

lemma the_conditional_preservation_of_the_obedient_is_weaker_than_the_glorified_persons_exclusion_of_death_on_every_course:
  fixes steadfast fault :: "'course"
    and obeys dies :: "'course \<Rightarrow> bool"
  assumes "obeys steadfast"
    "\<forall> x. obeys x \<longrightarrow> \<not> dies x"
    "dies fault"
  shows "(\<exists> x. obeys x \<and> \<not> dies x) \<and> \<not> obeys fault \<and> \<not> (\<forall> x. \<not> dies x)"
  using being_able_to_avoid_death_and_being_unable_to_die_under_an_obedience_condition_have_different_modal_force[where obedient=obeys and dies=dies] assms by blast

end
