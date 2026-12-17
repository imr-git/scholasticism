theory Aquinas_TheInitialMeaningAndExtendedUseOfLight
  imports Aquinas_TimeAtTheBeginningAndTheMeasuresOfChange
begin

lemma augustines_different_judgments_about_light_and_stone_exclude_a_uniform_rule_for_every_sensible_name_of_christ:
  fixes light stone :: "'kind"
    and bodilyName properInChrist :: "'kind \<Rightarrow> bool"
  assumes "bodilyName light \<and> bodilyName stone"
    "properInChrist light \<and> \<not> properInChrist stone"
  shows "(\<not> (\<forall> n. bodilyName n \<longrightarrow> \<not> properInChrist n) \<and> \<not> (\<forall> n. bodilyName n \<longrightarrow> properInChrist n)) \<and> light \<noteq> stone"
  using assms by blast

lemma dionysiuss_account_of_light_reaching_an_intellect_applies_to_the_removal_of_ignorance_without_a_visible_ray:
  fixes mind :: "'person"
    and freedFromIgnorance understands intellectualLight seesRay :: "'person \<Rightarrow> bool"
  assumes "freedFromIgnorance mind"
    "\<forall> p. freedFromIgnorance p \<longrightarrow> understands p"
    "\<forall> p. understands p \<longrightarrow> intellectualLight p"
    "\<not> seesRay mind"
  shows "(intellectualLight mind \<and> \<not> seesRay mind) \<and> \<not> (\<forall> p. intellectualLight p \<longrightarrow> seesRay p)"
  using assms by blast

lemma pauls_connection_of_light_with_disclosure_extends_to_intellectual_manifestation_given_the_objectors_reading_of_its_scope:
  fixes thought :: "'kind"
    and madeKnown spiritual visible namedLight :: "'kind \<Rightarrow> bool"
  assumes "spiritual thought \<and> madeKnown thought"
    "\<forall> x. madeKnown x \<longrightarrow> namedLight x"
    "\<forall> x. spiritual x \<longrightarrow> \<not> visible x"
  shows "(namedLight thought \<and> \<not> visible thought) \<and> \<not> (\<forall> x. namedLight x \<longrightarrow> visible x)"
  using assms by blast

lemma the_bodily_origin_of_radiance_as_a_likeness_can_coexist_with_its_role_in_ambroses_confession_of_the_son:
  fixes radiance wisdom :: "'kind"
    and likeness unity confesses transferred :: "'kind \<Rightarrow> bool"
  assumes "likeness radiance \<and> unity wisdom"
    "\<forall> n. likeness n \<longrightarrow> confesses n"
    "\<forall> n. unity n \<longrightarrow> confesses n"
    "transferred radiance"
  shows "(confesses radiance \<and> confesses wisdom) \<and> transferred radiance \<and> \<not> (\<forall> n. transferred n \<longrightarrow> \<not> confesses n)"
  proof -
  note h = the_likeness_and_unity_titles_in_ambroses_argument_both_bear_on_the_sons_divinity[where mirror=radiance and wisdom=wisdom and indicatesLikeness=likeness and indicatesUnity=unity and supportsDivineConfession=confesses, OF assms(1,2,3)]
  show ?thesis using h assms(4) by blast
qed

lemma a_name_initially_confined_to_sight_can_apply_properly_to_a_nonvisual_manifestation_under_its_established_broader_use:
  fixes mental ocular :: "'kind"
    and visible manifests broad narrow :: "'kind \<Rightarrow> bool"
  assumes "manifests mental \<and> \<not> visible mental"
    "manifests ocular \<and> narrow ocular"
    "\<forall> x. broad x \<longleftrightarrow> manifests x"
    "\<forall> x. narrow x \<longrightarrow> visible x"
  shows "(broad mental \<and> \<not> narrow mental) \<and> (broad ocular \<and> narrow ocular) \<and> \<not> (\<forall> x. broad x \<longrightarrow> narrow x)"
  proof -
  have m: "manifests mental" and n: "\<not> visible mental" using assms(1) by auto
  note h = literal_light_depends_on_the_scope_of_the_name[where insight=mental and visible=visible and manifests=manifests and literalBroad=broad and literalNarrow=narrow, OF m n assms(3,4)]
  show ?thesis using h assms(2,3) by blast
qed

lemma the_extension_of_seeing_to_tasting_and_to_knowledge_of_god_preserves_a_difference_between_sensory_and_intellectual_objects:
  fixes flavor divineVision :: "'kind"
    and spokenOfAsSeeing otherSense intellectual bodily :: "'kind \<Rightarrow> bool"
  assumes "spokenOfAsSeeing flavor \<and> spokenOfAsSeeing divineVision"
    "otherSense flavor"
    "intellectual divineVision"
    "\<forall> x. otherSense x \<longrightarrow> bodily x"
    "\<forall> x. intellectual x \<longrightarrow> \<not> bodily x"
  shows "(spokenOfAsSeeing flavor \<and> bodily flavor) \<and> (spokenOfAsSeeing divineVision \<and> \<not> bodily divineVision) \<and> \<not> (\<forall> x. spokenOfAsSeeing x \<longrightarrow> bodily x)"
  using assms by blast

end
