theory Aquinas_HumanOrigins
  imports Aquinas_ReflectiveKnowledge
begin

lemma a_potential_intellect_cannot_share_the_divine_substance:
  fixes soul god :: "'e"
    and sometimesPotential :: "'e \<Rightarrow> bool"
    and ofSubstance :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sometimesPotential soul"
      "\<not> sometimesPotential god"
      "(\<forall> x y. ofSubstance x y \<longrightarrow> (sometimesPotential x \<longleftrightarrow> sometimesPotential y))"
  shows "\<not> ofSubstance soul god"
  using assms by blast

lemma a_subsistent_soul_comes_to_be_without_preexisting_matter:
  fixes soul :: "'e"
    and produced generatedBodily transformedSpiritually created :: "'e \<Rightarrow> bool"
  assumes "produced soul"
      "(\<forall> x. produced x \<longrightarrow> generatedBodily x \<or> transformedSpiritually x \<or> created x)"
      "\<not> generatedBodily soul"
      "\<not> transformedSpiritually soul"
  shows "created soul"
  using assms by blast

lemma the_soul_has_no_created_maker_as_intermediate_creator:
  fixes god :: "'e"
    and soul :: "'f"
    and produces creates :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<exists> x. produces x soul)"
      "(\<forall> x. produces x soul \<longrightarrow> creates x soul)"
      "(\<forall> x y. creates x y \<longrightarrow> x = god)"
  shows "produces god soul \<and> ((\<forall> x. produces x soul \<longrightarrow> x = god))"
  using assms by metis

lemma initial_integrity_excludes_the_souls_creation_in_isolation:
  fixes soul :: "'e"
    and initiallyPerfect naturallyEmbodied madeApart :: "'e \<Rightarrow> bool"
  assumes "initiallyPerfect soul"
      "naturallyEmbodied soul"
      "(\<forall> x. naturallyEmbodied x \<longrightarrow> madeApart x \<longrightarrow> \<not> initiallyPerfect x)"
  shows "\<not> madeApart soul"
  using assms by blast

lemma the_mixture_called_slime_contains_earth_and_water:
  fixes material :: "'e"
    and earthy watery mixed lowerElementsAbundant calledSlime :: "'e \<Rightarrow> bool"
  assumes "lowerElementsAbundant material"
      "(\<forall> x. lowerElementsAbundant x \<longrightarrow> earthy x \<and> watery x)"
      "mixed material"
      "(\<forall> x. mixed x \<longrightarrow> earthy x \<longrightarrow> watery x \<longrightarrow> calledSlime x)"
  shows "calledSlime material"
  using assms by blast

lemma the_first_human_body_lacks_a_prior_human_generator:
  fixes firstBody :: "'e"
    and ordinaryGeneration directlyFormed :: "'e \<Rightarrow> bool"
    and priorOfKind :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "ordinaryGeneration firstBody \<or> directlyFormed firstBody"
      "(\<forall> b. ordinaryGeneration b \<longrightarrow> (\<exists> p. priorOfKind p b))"
      "(\<forall> p. \<not> priorOfKind p firstBody)"
  shows "directlyFormed firstBody"
  using assms by blast

lemma the_best_arrangement_is_relative_to_form_and_operation:
  fixes humanBody :: "'e"
    and rationalActivity :: "'f"
    and proximateEnd :: "'e \<Rightarrow> 'f"
    and fittedFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and wiselyFormed :: "'e \<Rightarrow> bool"
  assumes "wiselyFormed humanBody"
      "proximateEnd humanBody = rationalActivity"
      "(\<forall> b. wiselyFormed b \<longrightarrow> fittedFor b (proximateEnd b))"
  shows "fittedFor humanBody rationalActivity"
  using assms by metis

lemma divine_workmanship_is_shared_by_humankind_and_the_heavens:
  fixes human heavens :: "'e"
    and divineWork bearsImage :: "'e \<Rightarrow> bool"
  assumes "divineWork heavens"
      "bearsImage human"
      "\<not> bearsImage heavens"
  shows "\<not> ((\<forall> x. divineWork x \<longrightarrow> bearsImage x)) \<and> bearsImage human"
  using assms by blast

lemma let_us_make_and_the_scope_of_creative_authorship:
  fixes participant angel :: "'e \<Rightarrow> bool"
    and divinePerson :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. participant x \<longrightarrow> divinePerson x)"
      "(\<forall> x. angel x \<longrightarrow> \<not> divinePerson x)"
  shows "(\<forall> x. angel x \<longrightarrow> \<not> participant x)"
  using assms by blast

lemma the_living_soul_clause_identifies_the_breath_as_animation:
  fixes breath :: "'e"
    and explainsAnimalLife mereGiftOfSpirit animates :: "'e \<Rightarrow> bool"
  assumes "explainsAnimalLife breath"
      "(\<forall> x. mereGiftOfSpirit x \<longrightarrow> \<not> explainsAnimalLife x)"
      "animates breath \<or> mereGiftOfSpirit breath"
  shows "animates breath"
  using assms by blast

lemma the_sensible_organs_explain_the_narrative_reference_to_the_face:
  fixes face :: "'e"
    and sensesLocated lifeManifest narrativelyNamed :: "'e \<Rightarrow> bool"
  assumes "sensesLocated face"
      "(\<forall> p. sensesLocated p \<longrightarrow> lifeManifest p)"
      "(\<forall> p. lifeManifest p \<longrightarrow> narrativelyNamed p)"
  shows "narrativelyNamed face"
  using assms by blast

lemma simultaneous_six_days_place_the_soul_at_the_sixth:
  fixes firstDay sixthDay :: "'e"
    and timeOf :: "'e \<Rightarrow> 'f"
    and soulAt :: "'f \<Rightarrow> bool"
  assumes "timeOf firstDay = timeOf sixthDay"
      "soulAt (timeOf firstDay)"
  shows "soulAt (timeOf sixthDay)"
  using assms by metis

lemma generation_as_a_shared_task_in_the_genesis_reading:
  fixes man woman :: "'e"
    and generation :: "'f"
    and contributes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sharedTask :: "'f \<Rightarrow> bool"
  assumes "contributes man generation"
      "contributes woman generation"
      "man \<noteq> woman"
      "(\<forall> f x y. contributes x f \<longrightarrow> contributes y f \<longrightarrow> x \<noteq> y \<longrightarrow> sharedTask f)"
  shows "sharedTask generation"
  using assms by blast

lemma origin_from_a_spouse_as_a_sign_of_enduring_union:
  fixes pair :: "'e"
    and sharedOrigin attachment lastingAssociation :: "'e \<Rightarrow> bool"
  assumes "sharedOrigin pair"
      "(\<forall> p. sharedOrigin p \<longrightarrow> attachment p)"
      "(\<forall> p. attachment p \<longrightarrow> lastingAssociation p)"
  shows "lastingAssociation pair"
  using assms by blast

lemma the_side_signifies_companionship_in_the_rib_reading:
  fixes head foot side :: "'e"
    and domination servitude companionship :: "'f"
    and signifies :: "'e \<Rightarrow> 'f"
  assumes "signifies head = domination"
      "signifies foot = servitude"
      "signifies side = companionship"
      "companionship \<noteq> domination \<and> companionship \<noteq> servitude"
  shows "signifies side \<noteq> signifies head \<and> signifies side \<noteq> signifies foot"
  using assms by metis

lemma formation_from_a_rib_exceeds_the_assumed_mode_of_generation:
  fixes rib :: "'e"
    and naturalMatter naturalProduction extraordinaryWork :: "'e \<Rightarrow> bool"
  assumes "\<not> naturalMatter rib"
      "(\<forall> m. naturalProduction m \<longrightarrow> naturalMatter m)"
      "naturalProduction rib \<or> extraordinaryWork rib"
  shows "extraordinaryWork rib"
  using assms by blast

end
