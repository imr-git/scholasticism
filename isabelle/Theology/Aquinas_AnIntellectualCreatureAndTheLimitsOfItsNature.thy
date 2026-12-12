theory Aquinas_AnIntellectualCreatureAndTheLimitsOfItsNature
  imports Aquinas_OppositionPrivationAndTheLimitsOfAFirstEvil Lombard_First_Creation_Arguments Lombard_Presence_And_Foresight_Arguments
begin

lemma a_relative_use_of_material_can_exclude_absolute_incorporeality_only_if_it_detects_a_bodily_constituent:
  fixes angel god human :: "'kind"
    and materialCompared immaterialCompared :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and bodilyPart :: "'kind \<Rightarrow> bool"
  assumes "materialCompared angel god \<and> immaterialCompared angel human"
    "\<forall> x y. materialCompared x y \<longrightarrow> bodilyPart x"
  shows "(bodilyPart angel \<and> immaterialCompared angel human) \<and> \<not> (\<forall> x y. immaterialCompared x y \<longrightarrow> \<not> bodilyPart x)"
  using assms by blast

lemma the_inference_from_a_perpetually_active_intelligence_to_a_body_requires_univocal_motion:
  fixes angel :: "'kind"
    and alwaysActive physicalMotion body :: "'kind \<Rightarrow> bool"
  assumes "alwaysActive angel"
    "\<forall> x. alwaysActive x \<longrightarrow> physicalMotion x"
    "\<forall> x. physicalMotion x \<longrightarrow> body x"
  shows "physicalMotion angel \<and> body angel"
  using assms by blast

lemma the_created_angels_are_limited_in_nature_and_the_bodily_conclusion_needs_a_further_identification_of_limits:
  fixes angel :: "'kind"
    and addressed created bounded spatiallyEnclosed body :: "'kind \<Rightarrow> bool"
  assumes "addressed angel"
    "\<forall> x. addressed x \<longrightarrow> created x"
    "\<forall> x. created x \<longrightarrow> bounded x"
    "\<forall> x. spatiallyEnclosed x \<longrightarrow> body x"
  shows "(created angel \<and> bounded angel) \<and> ((\<forall> x. bounded x \<longrightarrow> spatiallyEnclosed x) \<longrightarrow> body angel)"
  using assms by blast

lemma augustines_distinction_between_the_ministers_nature_and_office_preserves_a_spirit_before_its_commission:
  fixes earlier mission :: "'kind"
    and spirit sent actingAsMessenger :: "'kind \<Rightarrow> bool"
  assumes "spirit earlier \<and> spirit mission"
    "\<not> sent earlier \<and> sent mission"
    "\<forall> t. actingAsMessenger t \<longleftrightarrow> sent t"
  shows "(spirit mission \<and> actingAsMessenger mission) \<and> ((spirit earlier \<and> \<not> actingAsMessenger earlier) \<and> \<not> (\<forall> t. spirit t \<longrightarrow> actingAsMessenger t))"
  using assms by blast

lemma appointing_winds_as_messengers_does_not_by_itself_predicate_incorporeal_nature_of_every_messenger:
  fixes wind :: "'kind"
    and naturalWind servesAsMessenger incorporeal :: "'kind \<Rightarrow> bool"
  assumes "naturalWind wind \<and> servesAsMessenger wind"
    "\<forall> x. naturalWind x \<longrightarrow> \<not> incorporeal x"
  shows "(servesAsMessenger wind \<and> \<not> incorporeal wind) \<and> \<not> (\<forall> x. servesAsMessenger x \<longrightarrow> incorporeal x)"
  using assms by blast

lemma imitating_the_creators_intellectual_mode_of_production_requires_created_intellectual_activity_under_the_full_likeness_premise:
  fixes god :: "'person"
    and mind :: "'kind"
    and createsThrough :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and likenessRealized :: "'kind \<Rightarrow> bool"
    and creature :: "'person \<Rightarrow> bool"
    and imitates :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and understands :: "'person \<Rightarrow> bool"
  assumes "createsThrough god mind"
    "\<forall> m. createsThrough god m \<longrightarrow> likenessRealized m"
    "\<forall> m. likenessRealized m \<longrightarrow> (\<exists> x. creature x \<and> imitates x m)"
    "\<forall> x. imitates x mind \<longrightarrow> understands x"
  shows "(\<exists> x. creature x \<and> understands x) \<and> likenessRealized mind"
  using assms by blast

lemma the_existence_of_a_nonbodily_operation_and_the_existence_of_a_wholly_incorporeal_creature_require_different_premises:
  fixes knower :: "'person"
    and insight :: "'kind"
    and exercises :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and confined bodilyAct :: "'kind \<Rightarrow> bool"
    and creature separate :: "'person \<Rightarrow> bool"
  assumes "creature knower \<and> exercises knower insight"
    "\<not> confined insight"
    "\<forall> a. bodilyAct a \<longrightarrow> confined a"
    "(\<exists> x a. creature x \<and> (exercises x a \<and> \<not> bodilyAct a)) \<longrightarrow> (\<exists> y. creature y \<and> separate y)"
  shows "(\<not> bodilyAct insight \<and> (\<exists> x. creature x \<and> exercises x insight)) \<and> (\<exists> x. creature x \<and> separate x)"
  using assms by blast

lemma a_model_with_one_embodied_thinker_and_a_nonbodily_act_refutes_the_inference_from_operation_to_a_wholly_separate_subject:
  shows "\<exists> (embodied :: unit \<Rightarrow> bool) (bodilyAct :: unit \<Rightarrow> bool) (exercises :: unit \<Rightarrow> unit \<Rightarrow> bool). (((\<exists> p a. exercises p a \<and> \<not> bodilyAct a) \<and> (\<forall> p. embodied p)) \<and> \<not> (\<exists> p. \<not> embodied p))"
  apply (rule exI[of _ "\<lambda>_. True"])
  apply (rule exI[of _ "\<lambda>_. False"])
  apply (rule exI[of _ "\<lambda>_ _. True"])
  by simp

lemma the_division_of_rational_creatures_distinguishes_a_wholly_spiritual_exemplar_from_a_human_with_a_spiritual_power:
  fixes angel human :: "'person"
    and rational spiritualPart whollySpiritual embodied beatitude :: "'person \<Rightarrow> bool"
  assumes "rational angel \<and> whollySpiritual angel"
    "rational human \<and> spiritualPart human \<and> embodied human"
    "\<forall> x. whollySpiritual x \<longrightarrow> \<not> embodied x"
    "\<forall> x. rational x \<longrightarrow> beatitude x"
  shows "(beatitude angel \<and> beatitude human) \<and> ((whollySpiritual angel \<and> \<not> whollySpiritual human) \<and> \<not> (\<forall> x. rational x \<longrightarrow> whollySpiritual x))"
  using an_angel_and_a_human_share_the_rational_end_while_only_the_human_whole_includes_a_body[where angel=angel and human=human and rational=rational and spiritualPart=spiritualPart and whollySpiritual=whollySpiritual and embodied=embodied and orderedToBeatitude=beatitude] assms by blast

lemma the_limits_of_imagination_warrant_a_limit_on_being_only_if_its_objects_exhaust_what_can_be_known:
  fixes object :: "'kind"
    and knowable imaginable body :: "'kind \<Rightarrow> bool"
  assumes "knowable object \<and> \<not> body object"
    "\<forall> x. imaginable x \<longrightarrow> body x"
  shows "(knowable object \<and> \<not> imaginable object) \<and> \<not> (\<forall> x. knowable x \<longrightarrow> imaginable x)"
  using assms by blast

lemma a_middle_degree_can_be_described_from_both_extremes_without_being_either_extreme:
  fixes cold tepid hot :: "nat"
  assumes "cold < tepid \<and> tepid < hot"
  shows "(cold < hot \<and> tepid \<noteq> cold) \<and> (tepid \<noteq> hot \<and> cold \<noteq> hot)"
  using assms by linarith

lemma a_perpetually_exercised_act_of_understanding_does_not_require_alternation_between_potency_and_act:
  fixes now :: "'kind"
    and understands :: "'kind \<Rightarrow> bool"
    and beginsAfter :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. understands t"
    "\<forall> t u. beginsAfter u t \<longrightarrow> \<not> understands t \<and> understands u"
  shows "understands now \<and> \<not> (\<exists> t u. beginsAfter u t)"
  using assms by blast

lemma a_created_spirit_can_be_present_for_its_mission_at_one_place_without_being_extended_through_bodily_dimensions:
  fixes angel :: "'person"
    and here elsewhere :: "'kind"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and extended :: "'person \<Rightarrow> bool"
  assumes "present angel here"
    "\<not> present angel elsewhere"
    "\<not> extended angel"
  shows "((\<exists> p q. present angel p \<and> \<not> present angel q) \<and> \<not> extended angel) \<and> \<not> (\<forall> x. (\<exists> p q. present x p \<and> \<not> present x q) \<longrightarrow> extended x)"
  using a_created_spirit_can_be_locally_limited_without_bodily_dimensions[where angel=angel and here=here and elsewhere=elsewhere and present=present and extended=extended] assms by blast

lemma the_angel_can_be_limited_in_essence_without_spatial_enclosure_while_the_unrestricted_spirit_is_excluded_from_the_created_class:
  fixes angel spirit :: "'person"
    and created boundedByNature enclosedByPlace unrestrictedPower :: "'person \<Rightarrow> bool"
  assumes "created angel"
    "\<forall> x. created x \<longrightarrow> boundedByNature x"
    "\<not> enclosedByPlace angel"
    "unrestrictedPower spirit"
    "\<forall> x. boundedByNature x \<longrightarrow> \<not> unrestrictedPower x"
  shows "((boundedByNature angel \<and> \<not> enclosedByPlace angel) \<and> \<not> created spirit) \<and> angel \<noteq> spirit"
  using the_invisible_creatures_limit_of_nature_does_not_require_spatial_enclosure_while_the_spirits_power_excludes_a_creaturely_nature[where angel=angel and spirit=spirit and created=created and boundedByNature=boundedByNature and enclosedByPlace=enclosedByPlace and unrestrictedPower=unrestrictedPower] assms by metis

end
