theory Aquinas_TertiaConception
  imports Aquinas_TertiaMotherAndAnnunciation
begin

lemma the_nature_receiving_the_remedy_is_identified_by_its_adamic_descent:
  fixes christ adam :: "'e"
    and descendsFrom sharesHumanStock :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and assumesForHealing :: "'e \<Rightarrow> bool"
  assumes "descendsFrom christ adam"
      "(\<forall> x y. descendsFrom x y \<longrightarrow> sharesHumanStock x y)"
      "assumesForHealing christ"
  shows "sharesHumanStock christ adam \<and> assumesForHealing christ"
  using assms by blast

lemma descent_from_david_and_abraham_places_one_subject_under_both_promises:
  fixes christ david abraham :: "'e"
    and descendsFrom inPromisedLine :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "descendsFrom christ david"
      "descendsFrom christ abraham"
      "(\<forall> x y. descendsFrom x y \<longrightarrow> inPromisedLine x y)"
  shows "inPromisedLine christ david \<and> inPromisedLine christ abraham"
  using assms by blast

lemma two_ordered_genealogies_need_not_use_the_same_direction:
  fixes matthew luke :: "'e"
    and firstEntry lastEntry :: "'e \<Rightarrow> 'f"
    and christ ancestor :: "'f"
  assumes "firstEntry matthew = ancestor \<and> lastEntry matthew = christ"
      "firstEntry luke = christ \<and> lastEntry luke = ancestor"
      "ancestor \<noteq> christ"
  shows "lastEntry matthew = firstEntry luke \<and> firstEntry matthew \<noteq> firstEntry luke"
  using assms by metis

lemma the_four_modes_of_origin_include_from_woman_without_man:
  fixes adam eve ordinary christ :: "'e"
    and fromMan fromWoman :: "'e \<Rightarrow> bool"
  assumes "\<not> fromMan adam \<and> \<not> fromWoman adam"
      "fromMan eve \<and> \<not> fromWoman eve"
      "fromMan ordinary \<and> fromWoman ordinary"
      "\<not> fromMan christ \<and> fromWoman christ"
  shows "((\<exists> x. \<not> fromMan x \<and> \<not> fromWoman x)) \<and> ((\<exists> x. fromMan x \<and> \<not> fromWoman x)) \<and> ((\<exists> x. fromMan x \<and> fromWoman x)) \<and> ((\<exists> x. \<not> fromMan x \<and> fromWoman x))"
  using assms by blast

lemma a_maternal_material_contribution_is_distinguished_from_the_active_cause:
  fixes material :: "'e"
    and maternallyPrepared fitForConception furnishedForChrist :: "'e \<Rightarrow> bool"
  assumes "maternallyPrepared material"
      "(\<forall> x. maternallyPrepared x \<longrightarrow> fitForConception x)"
      "furnishedForChrist material"
  shows "fitForConception material \<and> furnishedForChrist material"
  using assms by blast

lemma mediated_descent_need_not_preserve_a_designated_portion_of_matter:
  fixes christ mary ancestor :: "'e"
    and descendsFrom containsSameParcel :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "descendsFrom christ mary"
      "descendsFrom mary ancestor"
      "(\<forall> x y z. descendsFrom x y \<longrightarrow> descendsFrom y z \<longrightarrow> descendsFrom x z)"
      "\<not> containsSameParcel christ ancestor"
  shows "descendsFrom christ ancestor \<and> \<not> containsSameParcel christ ancestor"
  using assms by blast

lemma origin_in_an_ancestor_does_not_establish_an_immune_parcel_in_that_ancestor:
  fixes ancestralPart :: "'e \<Rightarrow> bool"
    and liable immune :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. ancestralPart x \<longrightarrow> liable x)"
      "(\<forall> x. liable x \<longrightarrow> \<not> immune x)"
  shows "\<not> ((\<exists> x. ancestralPart x \<and> immune x))"
  using assms by blast

lemma bodily_descent_alone_does_not_make_christ_a_tithe_payer_in_abraham:
  fixes christ :: "'e"
    and bodilyDescent seminalDescent tithedInAncestor :: "'e \<Rightarrow> bool"
  assumes "bodilyDescent christ"
      "\<not> seminalDescent christ"
      "(\<forall> x. tithedInAncestor x \<longrightarrow> seminalDescent x)"
  shows "bodilyDescent christ \<and> \<not> tithedInAncestor christ"
  using assms by blast

lemma appropriation_to_the_spirit_does_not_exclude_the_common_trinitarian_work:
  fixes conception :: "'e"
    and commonWork appropriatedToSpirit attributedExclusively :: "'e \<Rightarrow> bool"
  assumes "commonWork conception"
      "appropriatedToSpirit conception"
      "(\<forall> x. commonWork x \<longrightarrow> \<not> attributedExclusively x)"
  shows "appropriatedToSpirit conception \<and> \<not> attributedExclusively conception"
  using assms by blast

lemma efficiency_and_consubstantiality_can_be_predicated_in_distinct_respects:
  fixes spirit body son :: "'e"
    and efficientlyForms consubstantialWith :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "efficientlyForms spirit body"
      "consubstantialWith son spirit"
  shows "((\<exists> x. efficientlyForms spirit x)) \<and> consubstantialWith son spirit"
  using assms by blast

lemma producing_the_assumed_body_does_not_constitute_eternal_paternity:
  fixes spirit son :: "'e"
    and formsBody eternalGeneration fatherOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "formsBody spirit son"
      "\<not> eternalGeneration spirit son"
      "(\<forall> x y. fatherOf x y \<longrightarrow> eternalGeneration x y)"
  shows "formsBody spirit son \<and> \<not> fatherOf spirit son"
  using assms by blast

lemma a_prior_act_of_preparation_is_distinct_from_immediate_efficient_formation:
  fixes mary :: "'e"
    and preparedMaterial directlyFormed furnishedMaterial :: "'e \<Rightarrow> bool"
  assumes "preparedMaterial mary"
      "(\<forall> x. preparedMaterial x \<longrightarrow> furnishedMaterial x)"
      "\<not> directlyFormed mary"
  shows "furnishedMaterial mary \<and> \<not> directlyFormed mary"
  using assms by blast

lemma formation_and_assumption_are_located_at_the_same_first_instant:
  fixes firstInstant formation assumption :: "'e"
    and timeOf :: "'e \<Rightarrow> 'e"
  assumes "timeOf formation = firstInstant"
      "timeOf assumption = firstInstant"
  shows "timeOf formation = timeOf assumption"
  using assms by metis

lemma immediate_assumption_of_a_human_body_requires_a_rational_soul_in_that_instant:
  fixes firstInstant :: "'e"
    and bodyAssumed rationallyAnimated :: "'e \<Rightarrow> bool"
  assumes "bodyAssumed firstInstant"
      "(\<forall> t. bodyAssumed t \<longrightarrow> rationallyAnimated t)"
  shows "rationallyAnimated firstInstant"
  using assms by blast

lemma the_assumed_humanity_does_not_begin_as_an_independent_preexisting_person:
  fixes firstInstant :: "'e"
    and personalAssumption independentHypostasis :: "'e \<Rightarrow> bool"
  assumes "personalAssumption firstInstant"
      "(\<forall> t. personalAssumption t \<longrightarrow> \<not> independentHypostasis t)"
  shows "\<not> independentHypostasis firstInstant"
  using assms by blast

lemma a_natural_material_contribution_is_compatible_with_supernatural_principal_agency:
  fixes conception :: "'e"
    and naturalMatter supernaturalAgent miraculousWithoutQualification :: "'e \<Rightarrow> bool"
  assumes "naturalMatter conception"
      "supernaturalAgent conception"
      "(\<forall> x. supernaturalAgent x \<longrightarrow> miraculousWithoutQualification x)"
  shows "naturalMatter conception \<and> miraculousWithoutQualification conception"
  using assms by blast

lemma personal_union_at_conception_places_the_fullness_of_grace_there:
  fixes firstInstant :: "'e"
    and unitedToWord graceFromUnion :: "'e \<Rightarrow> bool"
  assumes "unitedToWord firstInstant"
      "(\<forall> t. unitedToWord t \<longrightarrow> graceFromUnion t)"
  shows "graceFromUnion firstInstant"
  using assms by blast

lemma the_operation_of_a_perfected_capacity_need_not_require_successive_formation:
  fixes act :: "'e"
    and perfectedIntellectualOperation requiresSuccessiveCompletion :: "'e \<Rightarrow> bool"
  assumes "perfectedIntellectualOperation act"
      "(\<forall> x. perfectedIntellectualOperation x \<longrightarrow> \<not> requiresSuccessiveCompletion x)"
  shows "\<not> requiresSuccessiveCompletion act"
  using assms by blast

lemma graced_free_choice_contributes_the_principle_of_merit:
  fixes firstAct :: "'e"
    and proceedsFromGrace freelyTurnsToGod meritorious :: "'e \<Rightarrow> bool"
  assumes "proceedsFromGrace firstAct"
      "freelyTurnsToGod firstAct"
      "(\<forall> x. proceedsFromGrace x \<longrightarrow> freelyTurnsToGod x \<longrightarrow> meritorious x)"
  shows "meritorious firstAct"
  using assms by blast

lemma perfect_grace_in_act_furnishes_the_argument_for_vision_at_conception:
  fixes firstInstant :: "'e"
    and gloryLevelGrace graceInAct seesEssence :: "'e \<Rightarrow> bool"
  assumes "gloryLevelGrace firstInstant"
      "graceInAct firstInstant"
      "(\<forall> t. gloryLevelGrace t \<longrightarrow> graceInAct t \<longrightarrow> seesEssence t)"
  shows "seesEssence firstInstant"
  using assms by blast

end
