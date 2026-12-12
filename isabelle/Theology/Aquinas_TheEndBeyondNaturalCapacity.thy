theory Aquinas_TheEndBeyondNaturalCapacity
  imports Aquinas_TheOxAndTheMoralPrecept
begin

lemma excluding_determination_of_free_merit_excludes_predestination_only_if_the_plan_requires_compulsion:
  fixes agent :: "'person"
    and work :: "'kind"
    and free compelled :: "'kind \<Rightarrow> bool"
    and planned :: "'person \<Rightarrow> bool"
  assumes "free work"
    "\<forall> e. free e \<longrightarrow> \<not> compelled e"
    "planned agent \<longrightarrow> compelled work"
  shows "\<not> planned agent"
  using assms by auto

lemma the_comparison_to_other_creatures_requires_uniform_naming_under_providence:
  fixes human beast :: "'kind"
    and governed predestined :: "'kind \<Rightarrow> bool"
  assumes "governed human \<and> governed beast"
    "\<not> predestined beast"
    "\<forall> x y. governed x \<longrightarrow> governed y \<longrightarrow> (predestined x \<longleftrightarrow> predestined y)"
  shows "\<not> predestined human"
  using assms by auto

lemma restricting_mercy_to_prior_misery_would_exclude_a_blessed_angel_and_any_subject_transferred_by_the_analogy:
  fixes angel human :: "'kind"
    and predestined miserable capable :: "'kind \<Rightarrow> bool"
  assumes "\<not> miserable angel"
    "\<forall> x. predestined x \<longrightarrow> miserable x"
    "capable human \<and> capable angel"
    "\<forall> x y. capable x \<longrightarrow> capable y \<longrightarrow> predestined x \<longrightarrow> predestined y"
  shows "\<not> predestined angel \<and> \<not> predestined human"
  using assms by auto

lemma a_hidden_benefit_rules_out_universal_disclosure_and_only_conditionally_excludes_predestination:
  fixes person :: "'kind"
    and predestined given disclosed known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. predestined x \<longrightarrow> given x"
    "\<forall> x. given x \<longrightarrow> disclosed x"
    "\<forall> x. disclosed x \<longrightarrow> known x"
    "\<not> known person"
  shows "\<not> predestined person"
  using assms by auto

lemma pauls_chain_places_the_foreknown_person_among_the_predestined_and_the_called:
  fixes recipient :: "'kind"
    and foreknown predestined called :: "'kind \<Rightarrow> bool"
  assumes "foreknown recipient"
    "\<forall> x. foreknown x \<longrightarrow> predestined x"
    "\<forall> x. predestined x \<longrightarrow> called x"
  shows "\<exists> x. predestined x \<and> called x"
  using assms by auto

lemma direction_to_glory_is_a_proper_part_of_providential_direction_when_a_proportionate_end_is_also_present:
  fixes glory naturalEnd :: "'kind"
    and rational other :: "'person"
    and destined attainable directed inPlan :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. \<not> attainable x glory"
    "\<forall> x f. destined x f \<longrightarrow> \<not> attainable x f \<longrightarrow> directed x f"
    "\<forall> x f. directed x f \<longrightarrow> inPlan x f"
    "destined rational glory"
    "inPlan other naturalEnd"
    "naturalEnd \<noteq> glory"
  shows "(directed rational glory \<and> inPlan rational glory) \<and> \<not> (\<forall> x f. inPlan x f \<longrightarrow> f = glory)"
  using direction_to_a_supernatural_end[where glory=glory and destined=destined and naturallyAttainable=attainable and directed=directed and inProvidentialPlan=inPlan, OF assms(1-3)] assms(4-6) by blast

lemma direction_through_a_freely_chosen_good_does_not_impose_the_necessity_rejected_by_damascene:
  fixes agent :: "'person"
    and work :: "'kind"
    and predestined :: "'person \<Rightarrow> bool"
    and known free compelled :: "'kind \<Rightarrow> bool"
    and executes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "predestined agent"
    "executes agent work"
    "\<forall> x e. predestined x \<longrightarrow> executes x e \<longrightarrow> free e"
    "\<forall> x e. executes x e \<longrightarrow> known e"
    "\<forall> e. free e \<longrightarrow> \<not> compelled e"
  shows "known work \<and> \<not> compelled work \<and> \<not> (\<forall> x e. predestined x \<longrightarrow> executes x e \<longrightarrow> compelled e)"
  using assms by auto

lemma an_irrational_creature_with_a_natural_end_falls_outside_the_proper_sense_of_predestination:
  fixes beast :: "'kind"
    and governed capable proper extended :: "'kind \<Rightarrow> bool"
  assumes "governed beast"
    "\<not> capable beast"
    "\<forall> x. proper x \<longrightarrow> capable x"
    "\<forall> x. governed x \<longrightarrow> extended x"
  shows "extended beast \<and> \<not> proper beast \<and> \<not> (\<forall> x. extended x \<longrightarrow> proper x)"
  using assms by auto

lemma different_initial_colors_can_share_a_single_species_of_whitening:
  fixes first second :: "'person"
    and white :: "'kind"
    and start finish species :: "'person \<Rightarrow> 'kind"
    and classification :: "'kind \<Rightarrow> 'kind"
  assumes "start first \<noteq> start second"
    "finish first = white \<and> finish second = white"
    "\<forall> x. species x = classification (finish x)"
  shows "species first = species second \<and> start first \<noteq> start second"
  proof -
  have h: "species first = species second" using assms(2) assms(3)[rule_format,of first] assms(3)[rule_format,of second] by simp
  show ?thesis using h assms(1) by blast
qed

lemma a_blessed_angel_can_receive_an_unowed_good_and_so_exemplify_the_broader_sense_of_mercy:
  fixes angel :: "'kind"
    and benefit miserable relieved governed excess broadMercy :: "'kind \<Rightarrow> bool"
  assumes "benefit angel"
    "\<not> miserable angel"
    "\<forall> p. relieved p \<longrightarrow> miserable p"
    "governed angel"
    "excess angel"
    "\<forall> x. benefit x \<longrightarrow> excess x \<longrightarrow> broadMercy x"
  shows "broadMercy angel \<and> \<not> (\<forall> x. benefit x \<longrightarrow> relieved x)"
  using the_wide_use_of_mercy_in_every_work_cannot_be_replaced_by_the_relief_of_preexisting_misery[where blessed=angel and benefits=benefit and miserable=miserable and relieved=relieved and governed=governed, OF assms(1-4)] assms(1,5,6) by blast

lemma an_exceptional_disclosure_does_not_make_universal_disclosure_prudent:
  fixes privileged excluded chosen :: "'kind"
    and special general wouldDespair wouldNeglect :: "'kind \<Rightarrow> bool"
  assumes "special privileged"
    "general excluded \<longrightarrow> wouldDespair excluded"
    "general chosen \<longrightarrow> wouldNeglect chosen"
    "\<not> (wouldDespair excluded \<or> wouldNeglect chosen)"
  shows "(\<exists> x. special x) \<and> \<not> general excluded \<and> \<not> general chosen \<and> \<not> (\<forall> x. general x)"
  using assms by auto

end
