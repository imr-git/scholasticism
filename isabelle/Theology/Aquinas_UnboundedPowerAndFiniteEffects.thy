theory Aquinas_UnboundedPowerAndFiniteEffects
  imports Lombard_Intrinsic_Properties_Arguments Aquinas_ActingReceivingAndExecutingAnIntention
begin

lemma the_incompleteness_of_quantitative_infinity_excludes_infinite_power_only_under_a_uniform_reading:
  fixes power :: "'kind"
    and infinite alwaysFurther incomplete :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. infinite x \<longrightarrow> alwaysFurther x"
    "\<forall> x. alwaysFurther x \<longrightarrow> incomplete x"
    "\<not> incomplete power"
  shows "\<not> infinite power"
  using assms by auto

lemma exact_manifestation_in_one_effect_would_transfer_the_agents_infinity_to_a_created_effect:
  fixes god :: "'person"
    and infinite :: "'person \<Rightarrow> bool"
    and produced unbounded :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. infinite x \<longrightarrow> (\<exists> e. produced e \<and> unbounded e)"
    "\<forall> e. produced e \<longrightarrow> \<not> unbounded e"
  shows "\<not> infinite god"
  using assms by auto

lemma successive_motion_excludes_infinite_power_if_the_bodily_speed_rule_is_applied_to_every_mover:
  fixes god :: "'person"
    and spirit body :: "'kind"
    and moves :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and takesTime traversesSpace :: "'kind \<Rightarrow> bool"
    and infinite :: "'person \<Rightarrow> bool"
  assumes "moves god spirit \<and> moves god body"
    "takesTime spirit \<and> takesTime body \<and> traversesSpace body"
    "\<forall> p x. infinite p \<longrightarrow> moves p x \<longrightarrow> \<not> takesTime x"
  shows "\<not> infinite god \<and> (takesTime spirit \<and> traversesSpace body)"
  using assms by auto

lemma hilarys_argument_against_spatial_confinement_and_the_summas_inference_from_immeasurability_have_different_premises:
  fixes here there :: "'kind"
    and body god :: "'person"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and manifest :: "'kind \<Rightarrow> bool"
    and measured finitelyBounded :: "'person \<Rightarrow> bool"
  assumes "here \<noteq> there"
    "present body here"
    "\<forall> p q. present body p \<longrightarrow> p \<noteq> q \<longrightarrow> \<not> present body q"
    "\<forall> p. manifest p \<longrightarrow> present god p"
    "\<forall> p. manifest p"
    "\<not> measured god"
    "\<forall> a. finitelyBounded a \<longrightarrow> measured a"
  shows "(present god here \<and> present god there) \<and> \<not> (\<forall> p q. present god p \<longrightarrow> p \<noteq> q \<longrightarrow> \<not> present god q) \<and> \<not> finitelyBounded god"
  using hilarys_contrast_of_bodily_and_divine_presence_excludes_bodily_circumscription_at_a_place[where here=here and there=there and body=body and god=god and present=present and intrinsicManifestation=manifest, OF assms(1-5)] assms(6,7) by blast

lemma any_finite_bound_on_active_power_would_require_a_recipient_limiting_the_agents_act:
  fixes god :: "'person"
    and receives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and limited :: "'person \<Rightarrow> bool"
    and boundsPower boundsAct :: "'kind \<Rightarrow> bool"
  assumes "\<forall> s. limited s \<longrightarrow> (\<exists> r. receives r s)"
    "\<forall> r. \<not> receives r god"
    "\<forall> n. boundsPower n \<longrightarrow> boundsAct n"
    "\<forall> n. boundsAct n \<longrightarrow> limited god"
  shows "\<not> limited god \<and> \<not> (\<exists> n. boundsPower n)"
  proof -
  have free: "\<not> limited god" by (rule subsisting_act_is_unbounded[where god=god and receives=receives and limited=limited, OF assms(1,2)])
  have noLimit: "\<forall> n. \<not> boundsAct n" using free assms(4) by blast
  have noPowerLimit: "\<not> (\<exists> n. boundsPower n)" by (rule unlimited_act_excludes_a_bound_on_power[where boundsPower=boundsPower and boundsAct=boundsAct, OF assms(3) noLimit])
  then show ?thesis using free by simp
qed

lemma a_form_unlimited_by_reception_can_be_complete_although_a_material_quantity_is_open_to_further_determination:
  fixes material divine :: "'kind"
    and undetermined unrestricted incomplete :: "'kind \<Rightarrow> bool"
  assumes "undetermined material"
    "\<forall> x. undetermined x \<longrightarrow> incomplete x"
    "unrestricted divine \<and> \<not> incomplete divine"
  shows "incomplete material \<and> \<not> (\<forall> x. (undetermined x \<or> unrestricted x) \<longrightarrow> incomplete x)"
  using assms by auto

lemma no_one_finite_measure_exhausts_a_power_which_can_exceed_every_assigned_finite_measure:
  fixes attainable :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. attainable (n + 1)"
  shows "(\<forall> n. \<exists> m. attainable m \<and> n < m) \<and> \<not> (\<exists> n. \<forall> m. attainable m \<longrightarrow> m \<le> n)"
  proof -
  have h: "\<forall> n. \<exists> m. attainable m \<and> n < m" proof
    fix n
    have a: "attainable (n + 1)" using assms by blast
    have l: "n < n + 1" by simp
    show "\<exists> m. attainable m \<and> n < m" by (rule exI[where x="n + 1"], intro conjI, rule a, rule l)
  qed
  then show ?thesis by (meson leD)
qed

lemma failure_to_produce_an_effect_is_frustration_only_for_a_power_ordered_to_that_effect_as_its_end:
  fixes god creature :: "'kind"
    and endOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and frustrated :: "'kind \<Rightarrow> bool"
    and attained :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "endOf creature god"
    "\<forall> e. \<not> endOf god e"
    "\<forall> p. frustrated p \<longrightarrow> (\<exists> e. endOf p e \<and> \<not> attained p e)"
  shows "endOf creature god \<and> \<not> frustrated god"
  using assms by auto

lemma a_temporal_effect_restricts_the_bodily_rule_without_making_an_incorporeal_mover_finite:
  fixes god :: "'person"
    and motion :: "'kind"
    and bodily infinite :: "'person \<Rightarrow> bool"
    and moves :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and takesTime :: "'kind \<Rightarrow> bool"
  assumes "infinite god"
    "moves god motion \<and> takesTime motion"
    "\<forall> a m. bodily a \<longrightarrow> infinite a \<longrightarrow> moves a m \<longrightarrow> \<not> takesTime m"
  shows "(\<forall> a. infinite a \<longrightarrow> moves a motion \<longrightarrow> takesTime motion \<longrightarrow> \<not> bodily a) \<and> \<not> (\<forall> a m. infinite a \<longrightarrow> moves a m \<longrightarrow> \<not> takesTime m)"
  using assms by auto

end
