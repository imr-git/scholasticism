theory Aquinas_NaturalQualitiesAndThePermanenceOfIllumination
  imports Aquinas_IlluminationAsAChangeAndTheHistoricalArgumentsAgainstItsBeingABody Instrumental_Operation_And_The_Presence_Of_Grace
begin

lemma the_retention_of_heat_but_not_light_tests_the_proposed_criterion_for_being_a_quality:
  fixes heat light :: "'kind"
    and quality persists :: "'kind \<Rightarrow> bool"
  assumes "quality heat \<and> persists heat"
    "\<not> persists light"
    "\<forall> x. quality x \<longrightarrow> persists x"
  shows "(quality heat \<and> \<not> quality light) \<and> heat \<noteq> light"
  using assms by blast

lemma a_privation_cannot_supply_a_positive_contrary_for_light_under_the_objectors_distinction:
  fixes light dark :: "'kind"
    and positiveContrary :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and privative sensibleQuality :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. positiveContrary light x \<longrightarrow> x = dark"
    "privative dark"
    "\<forall> x y. positiveContrary x y \<longrightarrow> \<not> privative y"
    "\<forall> x. sensibleQuality x \<longrightarrow> (\<exists> y. positiveContrary x y)"
  shows "(\<not> (\<exists> y. positiveContrary light y)) \<and> \<not> sensibleQuality light"
  using assms by blast

lemma the_objection_from_generation_and_visibility_requires_measuring_the_causes_power_in_its_own_right:
  fixes light :: "'kind"
    and generates actualizesColor sensibleQuality substantial spiritual :: "'kind \<Rightarrow> bool"
  assumes "generates light \<and> actualizesColor light"
    "\<forall> x. sensibleQuality x \<longrightarrow> \<not> generates x"
    "sensibleQuality light \<or> substantial light \<or> spiritual light"
  shows "(\<not> sensibleQuality light \<and> (substantial light \<or> spiritual light)) \<and> actualizesColor light"
  using assms by blast

lemma the_damascenes_analogy_of_fire_and_radiance_stops_where_the_sons_distinct_subsistence_begins:
  fixes light son :: "'kind"
    and fromSource inseparable properSubsistence naturalQuality :: "'kind \<Rightarrow> bool"
  assumes "(fromSource light \<and> inseparable light) \<and> (fromSource son \<and> inseparable son)"
    "naturalQuality light \<and> \<not> properSubsistence light"
    "properSubsistence son"
  shows "(fromSource light \<and> inseparable light \<and> naturalQuality light \<and> \<not> properSubsistence light) \<and> (fromSource son \<and> inseparable son \<and> properSubsistence son) \<and> \<not> (\<forall> x. fromSource x \<longrightarrow> inseparable x \<longrightarrow> \<not> properSubsistence x)"
  using assms by blast

lemma the_same_air_can_be_actually_luminous_while_transmitting_a_color_without_becoming_that_color:
  fixes light color :: "'kind"
    and presentInAir qualifiesAir qualifiesWall :: "'kind \<Rightarrow> bool"
  assumes "presentInAir light \<and> presentInAir color"
    "qualifiesAir light \<and> \<not> qualifiesAir color"
    "qualifiesWall color"
  shows "(presentInAir light \<and> qualifiesAir light) \<and> (presentInAir color \<and> qualifiesWall color \<and> \<not> qualifiesAir color) \<and> light \<noteq> color"
  using assms by blast

lemma the_warming_effect_of_sunlight_and_its_direct_visibility_select_an_active_quality_under_the_three_proposals:
  fixes light :: "'kind"
    and image substantial quality seen acts heats :: "'kind \<Rightarrow> bool"
  assumes "image light \<or> substantial light \<or> quality light"
    "heats light"
    "\<forall> x. heats x \<longrightarrow> acts x"
    "seen light"
    "\<forall> x. image x \<longrightarrow> \<not> acts x"
    "\<forall> x. substantial x \<longrightarrow> \<not> seen x"
  shows "(quality light \<and> acts light) \<and> \<not> image light \<and> \<not> substantial light"
  proof -
  have e: "acts light" using assms(2,3) by blast
  note q = illumination_as_a_natural_quality[where light=light and merelyIntentional=image and substantialForm=substantial and quality=quality and sensible=seen and naturallyActive=acts, OF assms(1) e assms(4,5,6)]
  show ?thesis using q e assms(4,5,6) by blast
qed

lemma the_mediums_survival_in_darkness_excludes_the_shared_light_as_a_species_constituting_form_of_the_sun_under_the_articles_account:
  fixes sun air :: "'kind"
    and hasLight substantialLight survivesWithdrawal :: "'kind \<Rightarrow> bool"
  assumes "hasLight air \<and> survivesWithdrawal air"
    "\<forall> x y. substantialLight x \<longrightarrow> hasLight y \<longrightarrow> substantialLight y"
    "\<forall> x. substantialLight x \<longrightarrow> \<not> survivesWithdrawal x"
  shows "\<not> substantialLight air \<and> \<not> substantialLight sun"
  using assms by blast

lemma diversity_of_effects_in_the_article_is_a_sign_of_different_sources_under_the_assumed_uniformity_for_identical_sources:
  fixes first second :: "'person"
    and nature effect :: "'person \<Rightarrow> 'kind"
  assumes "effect first \<noteq> effect second"
    "nature first = nature second \<longrightarrow> effect first = effect second"
  shows "nature first \<noteq> nature second \<and> first \<noteq> second"
  using assms by blast

lemma a_luminous_moon_with_a_characteristic_effect_does_not_follow_from_its_distinct_effect_to_be_an_independent_source_of_light:
  fixes sun moon :: "'person"
    and sourceOf :: "'person \<Rightarrow> 'person"
    and effect :: "'person \<Rightarrow> 'kind"
    and selfLuminous :: "'person \<Rightarrow> bool"
  assumes "sourceOf sun = sun"
    "sourceOf moon = sun"
    "effect sun \<noteq> effect moon"
    "\<forall> p. selfLuminous p \<longrightarrow> sourceOf p = p"
  shows "(sourceOf moon = sourceOf sun \<and> effect moon \<noteq> effect sun) \<and> \<not> selfLuminous moon \<and> \<not> (\<forall> x y. effect x \<noteq> effect y \<longrightarrow> sourceOf x \<noteq> sourceOf y)"
  using assms by metis

lemma a_temporary_residue_of_heat_and_the_immediate_loss_of_light_express_different_degrees_of_dependence_on_the_agent:
  fixes converted warmed lit :: "'kind"
    and soon later countsAsQuality :: "'kind \<Rightarrow> bool"
  assumes "soon converted \<and> later converted"
    "soon warmed \<and> \<not> later warmed"
    "countsAsQuality lit \<and> \<not> soon lit"
  shows "(converted \<noteq> warmed \<and> warmed \<noteq> lit \<and> converted \<noteq> lit) \<and> \<not> (\<forall> x. countsAsQuality x \<longrightarrow> soon x)"
  using assms by blast

lemma a_quality_attributed_to_the_first_celestial_agent_without_positive_contrariety_refutes_the_unrestricted_contrary_test:
  fixes light heat cold :: "'kind"
    and naturalToFirst quality :: "'kind \<Rightarrow> bool"
    and contrary :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "naturalToFirst light"
    "\<forall> x. naturalToFirst x \<longrightarrow> quality x \<and> \<not> (\<exists> y. contrary x y)"
    "quality heat \<and> contrary heat cold"
  shows "(quality light \<and> \<not> (\<exists> y. contrary light y)) \<and> (quality heat \<and> (\<exists> y. contrary heat y)) \<and> \<not> (\<forall> x. quality x \<longrightarrow> (\<exists> y. contrary x y))"
  using assms by blast

lemma light_can_serve_the_generation_of_a_form_in_another_subject_without_itself_being_that_generated_form:
  fixes form :: "'kind"
    and ray recipient :: "'person"
    and mediates inheres :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and rendersVisible :: "'person \<Rightarrow> bool"
  assumes "mediates form ray"
    "inheres form recipient"
    "ray \<noteq> recipient"
    "\<forall> a x y. inheres a x \<longrightarrow> inheres a y \<longrightarrow> x = y"
    "rendersVisible ray"
  shows "(mediates form ray \<and> \<not> inheres form ray) \<and> rendersVisible ray \<and> \<not> (\<forall> x. mediates form x \<longrightarrow> inheres form x)"
  proof -
  note h = production_of_a_form_in_a_subject_does_not_require_prior_inherence_of_the_numerically_same_form_in_the_instrument[where grace=form and instrument=ray and recipient=recipient and mediates=mediates and inheres=inheres, OF assms(1,2,3,4)]
  show ?thesis using h assms(5) by blast
qed

end
