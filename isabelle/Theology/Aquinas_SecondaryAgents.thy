theory Aquinas_SecondaryAgents
  imports Aquinas_SpiritualMinistry
begin

lemma the_reduction_of_bodily_potency_uses_an_actual_bodily_agent:
  fixes fire fuel :: "'e"
    and heat :: "'f"
    and actual potential :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and actsOn :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
    and suitablyJoined :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "actual fire heat"
      "potential fuel heat"
      "suitablyJoined fire fuel"
      "(\<forall> x y f. actual x f \<longrightarrow> potential y f \<longrightarrow> suitablyJoined x y \<longrightarrow> actsOn x y f)"
  shows "actsOn fire fuel heat"
  using assms by blast

lemma a_particular_seed_is_downstream_from_the_universal_created_powers:
  fixes elements parent seed :: "'e"
    and powerFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and dependsOn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "powerFrom parent elements"
      "powerFrom seed parent"
      "(\<forall> x y. powerFrom x y \<longrightarrow> dependsOn x y)"
      "(\<forall> x y z. dependsOn x y \<longrightarrow> dependsOn y z \<longrightarrow> dependsOn x z)"
  shows "dependsOn seed elements"
  using assms by blast

lemma the_celestial_causal_order_depends_on_a_historical_physical_premise:
  fixes heaven elemental :: "'e"
    and lessChangeable sourceOfMotion :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and movesOnlyLocally variedChanges :: "'e \<Rightarrow> bool"
  assumes "movesOnlyLocally heaven"
      "variedChanges elemental"
      "(\<forall> x y. movesOnlyLocally x \<longrightarrow> variedChanges y \<longrightarrow> lessChangeable x y)"
      "(\<forall> x y. lessChangeable x y \<longrightarrow> sourceOfMotion x y)"
  shows "sourceOfMotion heaven elemental"
  using assms by blast

lemma bodily_influence_on_passion_cannot_determine_every_choice:
  fixes episode :: "'e"
    and passionPresent assents resists :: "'e \<Rightarrow> bool"
  assumes "passionPresent episode"
      "resists episode"
      "(\<forall> x. resists x \<longrightarrow> \<not> assents x)"
  shows "\<not> ((\<forall> x. passionPresent x \<longrightarrow> assents x))"
  using assms by blast

lemma a_disembodied_intellect_lacks_the_organic_route_of_celestial_influence:
  fixes spirit :: "'e"
    and bodilySubject unitedToBody affectedByStars :: "'e \<Rightarrow> bool"
  assumes "\<not> bodilySubject spirit \<and> \<not> unitedToBody spirit"
      "(\<forall> x. affectedByStars x \<longrightarrow> bodilySubject x \<or> unitedToBody x)"
  shows "\<not> affectedByStars spirit"
  using assms by blast

lemma separate_causal_tendencies_do_not_necessitate_their_coincidence:
  fixes strike miss :: "'e"
    and fallingFire fuelPresent meets burns :: "'e \<Rightarrow> bool"
  assumes "fallingFire strike \<and> fuelPresent strike \<and> meets strike"
      "fallingFire miss \<and> fuelPresent miss \<and> \<not> meets miss"
      "(\<forall> s. burns s \<longleftrightarrow> fallingFire s \<and> fuelPresent s \<and> meets s)"
  shows "burns strike \<and> \<not> burns miss"
  using assms by blast

lemma an_encounter_unintended_by_the_servants_can_be_intended_by_the_master:
  fixes master left right :: "'e"
    and meeting :: "'f"
    and intends :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and arranged :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "arranged master left meeting \<and> arranged master right meeting"
      "(\<forall> x y e. arranged x y e \<longrightarrow> intends x e)"
      "\<not> intends left meeting \<and> \<not> intends right meeting"
  shows "intends master meeting \<and> \<not> intends left meeting \<and> \<not> intends right meeting"
  using assms by blast

lemma one_planned_effect_can_have_a_created_order_of_execution:
  fixes god :: "'e"
    and effect :: "'f"
    and plans :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and throughCreatedSeries underFate :: "'f \<Rightarrow> bool"
  assumes "plans god effect"
      "throughCreatedSeries effect"
      "(\<forall> e. plans god e \<longrightarrow> throughCreatedSeries e \<longrightarrow> underFate e)"
  shows "plans god effect \<and> underFate effect"
  using assms by blast

lemma infallible_foreknowledge_imposes_only_conditional_necessity:
  fixes actual alternative :: "'e"
    and foreknown occurs :: "'e \<Rightarrow> bool"
  assumes "(\<forall> w. foreknown w \<longrightarrow> occurs w)"
      "foreknown actual"
      "\<not> occurs alternative"
  shows "occurs actual \<and> \<not> ((\<forall> w. occurs w)) \<and> \<not> foreknown alternative"
  using assms by blast

lemma immediate_divine_production_lies_outside_the_series_of_created_causes:
  fixes creation :: "'e"
    and immediatelyProduced throughCreatedCause underFate :: "'e \<Rightarrow> bool"
  assumes "immediatelyProduced creation"
      "(\<forall> x. immediatelyProduced x \<longrightarrow> \<not> throughCreatedCause x)"
      "(\<forall> x. underFate x \<longrightarrow> throughCreatedCause x)"
  shows "\<not> underFate creation"
  using assms by blast

lemma a_teacher_can_supply_the_order_by_which_a_learner_demonstrates:
  fixes pupil teacher :: "'e"
    and premise conclusion :: "'f"
    and knows :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and showsConnection :: "'e \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
    and canInfer :: "'e \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "knows pupil premise"
      "showsConnection teacher premise conclusion"
      "(\<forall> p q. showsConnection teacher p q \<longrightarrow> canInfer pupil p q)"
      "(\<forall> x p q. knows x p \<longrightarrow> canInfer x p q \<longrightarrow> knows x q)"
  shows "knows pupil conclusion"
  using assms by blast

lemma a_human_can_disclose_a_concept_to_an_angel_without_illuminating_it:
  fixes human angel :: "'e"
    and speaks illuminates ranksHigher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "speaks human angel"
      "\<not> ranksHigher human angel"
      "(\<forall> x y. illuminates x y \<longrightarrow> ranksHigher x y)"
  shows "speaks human angel \<and> \<not> illuminates human angel"
  using assms by blast

lemma a_human_soul_cannot_immediately_reform_extrinsic_matter:
  fixes soul god :: "'e"
    and bodilyComposite immediatelyForms :: "'e \<Rightarrow> bool"
  assumes "soul \<noteq> god"
      "\<not> bodilyComposite soul"
      "(\<forall> x. immediatelyForms x \<longrightarrow> x = god \<or> bodilyComposite x)"
  shows "\<not> immediatelyForms soul"
  using assms by blast

lemma a_separated_soul_has_no_living_member_under_its_natural_motor_power:
  fixes soul :: "'e"
    and separated :: "'e \<Rightarrow> bool"
    and animates movesByNature :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "separated soul"
      "(\<forall> x y. separated x \<longrightarrow> \<not> animates x y)"
      "(\<forall> x y. movesByNature x y \<longrightarrow> animates x y)"
  shows "(\<forall> b. \<not> movesByNature soul b)"
  using assms by blast

lemma sensitive_generation_can_be_attributed_to_an_instrument_and_its_principal:
  fixes parent seed :: "'e"
    and offspring :: "'f"
    and communicatesPower :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and produces :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and principalCause :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "communicatesPower parent seed"
      "produces seed offspring"
      "(\<forall> x y f. communicatesPower x y \<longrightarrow> produces y f \<longrightarrow> principalCause x f)"
  shows "produces seed offspring \<and> principalCause parent offspring"
  using assms by blast

lemma the_subsistent_intellectual_soul_exceeds_the_power_of_bodily_generation:
  fixes soul :: "'e"
    and subsistentIntellect immaterial generatedByBodilyPower :: "'e \<Rightarrow> bool"
  assumes "subsistentIntellect soul"
      "(\<forall> x. subsistentIntellect x \<longrightarrow> immaterial x)"
      "(\<forall> x. generatedByBodilyPower x \<longrightarrow> \<not> immaterial x)"
  shows "\<not> generatedByBodilyPower soul"
  using assms by blast

lemma prior_disembodied_existence_conflicts_with_the_first_integrity_of_human_nature:
  fixes soul :: "'e"
    and madeBeforeUnion naturalCompletion initiallyPerfect :: "'e \<Rightarrow> bool"
  assumes "initiallyPerfect soul"
      "(\<forall> x. initiallyPerfect x \<longrightarrow> naturalCompletion x)"
      "(\<forall> x. madeBeforeUnion x \<longrightarrow> \<not> naturalCompletion x)"
  shows "\<not> madeBeforeUnion soul"
  using assms by blast

lemma nutritive_replacement_is_genuine_bodily_assimilation:
  fixes nourishment :: "'e"
    and replacesLostTissue receivesFleshForm belongsToLivingBody :: "'e \<Rightarrow> bool"
  assumes "replacesLostTissue nourishment"
      "(\<forall> x. replacesLostTissue x \<longrightarrow> receivesFleshForm x)"
      "(\<forall> x. receivesFleshForm x \<longrightarrow> belongsToLivingBody x)"
  shows "belongsToLivingBody nourishment"
  using assms by blast

lemma the_generative_material_is_potential_to_the_whole_in_aquinas_account:
  fixes material :: "'e"
    and fromNutrition determinateMember potentialToWhole suitableAsSeed :: "'e \<Rightarrow> bool"
  assumes "fromNutrition material"
      "potentialToWhole material"
      "(\<forall> x. potentialToWhole x \<longrightarrow> \<not> determinateMember x)"
      "(\<forall> x. fromNutrition x \<longrightarrow> potentialToWhole x \<longrightarrow> suitableAsSeed x)"
  shows "suitableAsSeed material \<and> \<not> determinateMember material"
  using assms by blast

end
