theory Aquinas_Genesis
  imports Aquinas_AngelicEnd
begin

lemma visible_beings_share_the_first_good_source:
  fixes god :: "'e"
    and visible existsFromFirst :: "'e \<Rightarrow> bool"
    and hasBeing :: "'e \<Rightarrow> bool"
    and madeBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. visible x \<longrightarrow> hasBeing x)"
      "(\<forall> x. hasBeing x \<longrightarrow> existsFromFirst x)"
      "(\<forall> x. existsFromFirst x \<longrightarrow> madeBy god x)"
  shows "(\<forall> x. visible x \<longrightarrow> madeBy god x)"
  using assms by blast

lemma corporeal_creation_has_an_intended_final_good:
  fixes god :: "'f"
    and bodily :: "'e \<Rightarrow> bool"
    and contribution :: "'e \<Rightarrow> 'f"
    and perfectsWhole :: "'f \<Rightarrow> bool"
    and orderedTo :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. bodily x \<longrightarrow> perfectsWhole (contribution x))"
      "(\<forall> c. perfectsWhole c \<longrightarrow> orderedTo c god)"
  shows "(\<forall> x. bodily x \<longrightarrow> orderedTo (contribution x) god)"
  using assms by blast

lemma a_creator_of_matter_must_be_the_first_cause:
  fixes god :: "'e"
    and body :: "'f"
    and creates suppliesAllBeing :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> a x. creates a x \<longrightarrow> suppliesAllBeing a x)"
      "(\<forall> a x. suppliesAllBeing a x \<longrightarrow> a = god)"
      "(\<exists> a. creates a body)"
  shows "creates god body"
  using assms by metis

lemma natural_agents_bring_potential_forms_to_act:
  fixes agent :: "'e"
    and form :: "'f"
    and causesActual inducesFromPotential :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and explainsOrder :: "'f \<Rightarrow> bool"
  assumes "inducesFromPotential agent form"
      "(\<forall> a f. inducesFromPotential a f \<longrightarrow> causesActual a f)"
      "(\<forall> f. ((\<exists> a. causesActual a f)) \<longrightarrow> explainsOrder f)"
  shows "causesActual agent form \<and> explainsOrder form"
  using assms by blast

lemma absolutely_formless_matter_cannot_exist_earlier:
  fixes matter :: "'e"
    and existsAt hasAnyForm :: "'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "(\<forall> x t. existsAt x t \<longrightarrow> hasAnyForm x t)"
  shows "\<not> (\<exists> t. existsAt matter t \<and> \<not> hasAnyForm matter t)"
  using assms by blast

lemma different_potencies_in_the_two_kinds_of_body:
  fixes heaven element :: "'e"
    and matterOf :: "'e \<Rightarrow> 'f"
    and canReceiveSubstantialForm :: "'f \<Rightarrow> bool"
  assumes "\<not> canReceiveSubstantialForm (matterOf heaven)"
      "canReceiveSubstantialForm (matterOf element)"
  shows "matterOf heaven \<noteq> matterOf element"
  using assms by metis

lemma the_empyrean_under_a_particular_reading_of_heaven:
  fixes initial starry :: "'e"
    and createdFirst :: "'e \<Rightarrow> bool"
  assumes "createdFirst initial"
      "\<not> createdFirst starry"
  shows "initial \<noteq> starry"
  using assms by blast

lemma temporal_priority_requires_a_measure_of_duration:
  fixes earlyFormation durationBefore measurable :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. earlyFormation x \<longrightarrow> durationBefore x)"
      "(\<forall> x. durationBefore x \<longrightarrow> measurable x)"
  shows "(\<forall> x. earlyFormation x \<longrightarrow> measurable x)"
  using assms by blast

lemma literal_light_depends_on_the_scope_of_the_name:
  fixes insight :: "'e"
    and visible manifests :: "'e \<Rightarrow> bool"
    and literalBroad literalNarrow :: "'e \<Rightarrow> bool"
  assumes "manifests insight"
      "\<not> visible insight"
      "(\<forall> x. literalBroad x \<longleftrightarrow> manifests x)"
      "(\<forall> x. literalNarrow x \<longrightarrow> visible x)"
  shows "literalBroad insight \<and> \<not> literalNarrow insight"
  using assms by blast

lemma light_and_air_in_a_common_place:
  fixes light air :: "'e"
    and region :: "'f"
    and occupies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and body :: "'e \<Rightarrow> bool"
  assumes "body air"
      "light \<noteq> air"
      "occupies light region \<and> occupies air region"
      "(\<forall> a b r. body a \<longrightarrow> body b \<longrightarrow> occupies a r \<longrightarrow> occupies b r \<longrightarrow> a = b)"
  shows "\<not> body light"
  using assms by blast

lemma illumination_as_a_natural_quality:
  fixes light :: "'e"
    and merelyIntentional substantialForm quality sensible naturallyActive :: "'e \<Rightarrow> bool"
  assumes "merelyIntentional light \<or> substantialForm light \<or> quality light"
      "naturallyActive light"
      "sensible light"
      "(\<forall> x. merelyIntentional x \<longrightarrow> \<not> naturallyActive x)"
      "(\<forall> x. substantialForm x \<longrightarrow> \<not> sensible x)"
  shows "quality light"
  using assms by blast

lemma illumination_and_the_first_day:
  fixes day :: "'e"
    and aDay lightPresent :: "'e \<Rightarrow> bool"
    and intelligibleLight corporealLight :: "'e \<Rightarrow> bool"
  assumes "aDay day"
      "(\<forall> x. aDay x \<longrightarrow> lightPresent x)"
      "(\<forall> x. lightPresent x \<longrightarrow> intelligibleLight x \<or> corporealLight x)"
  shows "lightPresent day \<and> (intelligibleLight day \<or> corporealLight day)"
  using assms by blast

lemma discarding_a_reading_contradicted_by_evidence:
  fixes scriptural :: "'e"
    and proposes secured refuted admissible :: "'e \<Rightarrow> bool"
  assumes "secured scriptural"
      "(\<forall> x. proposes x \<longrightarrow> admissible x \<longrightarrow> \<not> refuted x)"
  shows "secured scriptural \<and> ((\<forall> x. proposes x \<longrightarrow> refuted x \<longrightarrow> \<not> admissible x))"
  using assms by blast

lemma the_waters_above_and_the_identity_of_the_firmament:
  fixes firmament :: "'e"
    and upperWaters :: "'f"
    and above :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and airy starry :: "'e \<Rightarrow> bool"
  assumes "above upperWaters firmament"
      "airy firmament \<or> starry firmament"
  shows "(airy firmament \<and> above upperWaters firmament) \<or> (starry firmament \<and> above upperWaters firmament)"
  using assms by blast

lemma a_division_between_two_regions_of_water:
  fixes sky :: "'e"
    and upper lower :: "'f"
    and above below :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "above upper sky"
      "below lower sky"
      "(\<forall> x y. above x y \<longrightarrow> \<not> below x y)"
  shows "upper \<noteq> lower"
  using assms by metis

lemma one_heaven_and_several_regions:
  fixes regionA regionB :: "'e"
    and whole :: "'f"
    and belongs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and commonName :: "'f \<Rightarrow> bool"
  assumes "belongs regionA whole \<and> belongs regionB whole"
      "regionA \<noteq> regionB"
      "commonName whole"
  shows "commonName whole \<and> ((\<exists> a b. a \<noteq> b \<and> belongs a whole \<and> belongs b whole))"
  using assms by blast

end
