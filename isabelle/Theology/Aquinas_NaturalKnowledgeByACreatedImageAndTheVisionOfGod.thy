theory Aquinas_NaturalKnowledgeByACreatedImageAndTheVisionOfGod
  imports Aquinas_KnowingAnotherSpiritThroughALikeness
begin

lemma taking_all_knowledge_as_comprehension_would_turn_dionysiuss_denial_of_comprehension_into_a_denial_of_every_created_knowledge:
  fixes creature knows comprehends :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. creature x \<longrightarrow> \<not> comprehends x"
    "\<forall> x. knows x \<longrightarrow> comprehends x"
  shows "(\<forall> x. creature x \<longrightarrow> \<not> knows x) \<and> \<not> (\<exists> x. creature x \<and> knows x)"
  using assms by blast

lemma an_unbounded_difference_excludes_knowing_only_if_every_cognitive_contact_must_span_that_difference:
  fixes angel :: "'person"
    and reaches knows distant :: "'person \<Rightarrow> bool"
  assumes "distant angel"
    "\<forall> x. distant x \<longrightarrow> \<not> reaches x"
    "\<forall> x. knows x \<longrightarrow> reaches x"
  shows "\<not> reaches angel \<and> \<not> knows angel"
  using assms by blast

lemma the_two_modes_in_corinthians_exclude_natural_angelic_knowledge_only_if_every_mirror_requires_sensory_acquisition:
  fixes naturalAct face mirror sensibleSource :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. naturalAct x \<longrightarrow> face x \<or> mirror x"
    "\<forall> x. naturalAct x \<longrightarrow> \<not> face x"
    "\<forall> x. mirror x \<longrightarrow> sensibleSource x"
    "\<forall> x. naturalAct x \<longrightarrow> \<not> sensibleSource x"
  shows "\<not> (\<exists> x. naturalAct x)"
  using assms by blast

lemma the_human_knowledge_affirmed_in_romans_transfers_to_a_greater_natural_capacity_only_for_the_same_attainable_object:
  fixes god effect :: "'person"
    and perceived inadequate :: "'person \<Rightarrow> bool"
    and causeOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and humanExists humanEssence angelAttainable :: "'person \<Rightarrow> bool"
  assumes "perceived effect"
    "causeOf god effect"
    "\<forall> c e. perceived e \<longrightarrow> causeOf c e \<longrightarrow> humanExists c"
    "inadequate effect"
    "humanEssence god \<longrightarrow> \<not> inadequate effect"
    "\<forall> x. humanExists x \<longrightarrow> angelAttainable x"
  shows "(humanExists god \<and> angelAttainable god) \<and> \<not> humanEssence god"
  using natural_knowledge_from_sensible_effects[where god=god and effect=effect and perceived=perceived and inadequate=inadequate and causeOf=causeOf and knownToExist=humanExists and knownByEssence=humanEssence] assms by blast

lemma light_the_stones_likeness_and_the_man_in_the_mirror_exhibit_three_different_relations_to_a_medium:
  fixes light stone man :: "'kind"
    and essencePresent furtherReflector :: "'kind \<Rightarrow> bool"
  assumes "essencePresent light"
    "\<not> essencePresent stone \<and> \<not> furtherReflector stone"
    "\<not> essencePresent man \<and> furtherReflector man"
  shows "light \<noteq> stone \<and> light \<noteq> man \<and> stone \<noteq> man"
  using assms by metis

lemma the_angels_own_essence_gives_a_created_image_of_its_source_and_so_supports_a_natural_knowledge_distinct_from_essential_vision:
  fixes angel god :: "'person"
    and formOf :: "'person \<Rightarrow> 'kind"
    and actual present selfThrough :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and images :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and knowsByImage :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and created finite adequate vision :: "'kind \<Rightarrow> bool"
  assumes "actual (formOf angel) angel"
    "present (formOf angel) angel"
    "\<forall> f x. actual f x \<longrightarrow> present f x \<longrightarrow> selfThrough f x"
    "images (formOf angel) god"
    "\<forall> x f y. selfThrough f x \<longrightarrow> images f y \<longrightarrow> knowsByImage x y"
    "created (formOf angel)"
    "\<forall> f. created f \<longrightarrow> finite f"
    "\<forall> f. finite f \<longrightarrow> \<not> adequate f"
    "\<forall> f. vision f \<longrightarrow> adequate f"
  shows "knowsByImage angel god \<and> \<not> vision (formOf angel)"
  using an_immaterial_subsistent_form_knows_itself[where angel=angel and ownForm=formOf and actuallyIntelligible=actual and presentIn=present and knowsThrough=selfThrough] natural_knowledge_of_god_by_created_likeness[where angel=angel and god=god and ownForm="formOf angel" and knowsThrough="\<lambda>x f. selfThrough f x" and images=images and reachesByLikeness=knowsByImage] no_created_species_suffices_for_vision[where created=created and represents=adequate and finiteMode=finite and visionsThrough=vision] assms by blast

lemma the_exclusion_of_comprehension_for_every_created_intellect_can_be_applied_without_excluding_its_knowledge_of_a_revealed_or_naturally_available_truth:
  fixes angel :: "'person"
    and created comprehends unlimited knows :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. created x \<longrightarrow> \<not> unlimited x"
    "\<forall> x. comprehends x \<longrightarrow> unlimited x"
    "created angel \<and> knows angel"
  shows "(\<forall> x. created x \<longrightarrow> \<not> comprehends x) \<and> (knows angel \<and> \<not> comprehends angel)"
  using vision_falls_short_of_comprehension[where created=created and comprehends=comprehends and unlimitedLight=unlimited] assms by blast

lemma a_nonempty_bounded_range_can_fall_short_of_an_unbounded_range_at_arbitrarily_high_levels:
  fixes witness :: "'kind"
    and bound :: "nat"
    and level :: "'kind \<Rightarrow> nat"
    and angelic divine :: "'kind \<Rightarrow> bool"
  assumes "angelic witness"
    "\<forall> x. angelic x \<longrightarrow> level x \<le> bound"
    "\<forall> n. (\<exists> x. divine x \<and> n < level x)"
  shows "(\<exists> x. angelic x) \<and> (\<forall> n. (\<exists> x. divine x \<and> n < level x \<and> \<not> angelic x))"
  proof -
  have gap: "\<And>n. \<exists>x. divine x \<and> n < level x \<and> \<not> angelic x"
  proof -
    fix n :: nat
    obtain x where d: "divine x" and high: "n + bound < level x" using assms(3) by blast
    have out: "\<not> angelic x" using assms(2) high by (meson le_add2 le_less_trans not_less)
    have "n < level x" using high by arith
    with d out show "\<exists>x. divine x \<and> n < level x \<and> \<not> angelic x" by blast
  qed
  show ?thesis using gap assms(1) by blast
qed

lemma the_angelic_mode_shares_intrinsic_presence_with_immediate_knowledge_and_created_representation_with_mirror_knowledge:
  fixes immediate angelic exterior :: "'kind"
    and intrinsic createdMedium :: "'kind \<Rightarrow> bool"
  assumes "intrinsic immediate \<and> \<not> createdMedium immediate"
    "intrinsic angelic \<and> createdMedium angelic"
    "\<not> intrinsic exterior \<and> createdMedium exterior"
  shows "(intrinsic immediate \<and> intrinsic angelic) \<and> (createdMedium angelic \<and> createdMedium exterior) \<and> immediate \<noteq> angelic \<and> angelic \<noteq> exterior"
  using assms by metis

end
