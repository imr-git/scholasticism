theory Aquinas_Paradise
  imports Aquinas_ImageAndInnocence
begin

lemma universal_prudence_governs_participated_particular_direction:
  fixes human brute :: "'e"
    and universalPrudence particularInstinct :: "'e \<Rightarrow> bool"
    and participatesIn subjectTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "universalPrudence human"
      "particularInstinct brute"
      "(\<forall> x y. particularInstinct x \<longrightarrow> universalPrudence y \<longrightarrow> participatesIn x y)"
      "(\<forall> x y. participatesIn x y \<longrightarrow> subjectTo x y)"
  shows "subjectTo brute human"
  using assms by blast

lemma use_and_command_are_different_modes_of_dominion:
  fixes animal tree :: "'e"
    and sensitive purelyVegetative commandable usable :: "'e \<Rightarrow> bool"
  assumes "sensitive animal"
      "purelyVegetative tree"
      "(\<forall> x. sensitive x \<longrightarrow> commandable x)"
      "(\<forall> x. purelyVegetative x \<longrightarrow> usable x)"
      "(\<forall> x. purelyVegetative x \<longrightarrow> \<not> commandable x)"
  shows "commandable animal \<and> usable tree \<and> \<not> commandable tree"
  using assms by blast

lemma natural_variation_is_compatible_with_original_integrity:
  fixes child adult :: "'e"
    and bodilyStage :: "'e \<Rightarrow> 'f"
    and integrity :: "'e \<Rightarrow> bool"
  assumes "integrity child \<and> integrity adult"
      "bodilyStage child \<noteq> bodilyStage adult"
  shows "(\<exists> x y. integrity x \<and> integrity y \<and> x \<noteq> y)"
  using assms by metis

lemma government_for_a_common_good_need_not_be_servitude:
  fixes office :: "'e"
    and aimsAtCommonGood guidesMany servile :: "'e \<Rightarrow> bool"
    and seeksOnlyPrivateAdvantage :: "'e \<Rightarrow> bool"
  assumes "guidesMany office"
      "aimsAtCommonGood office"
      "(\<forall> x. aimsAtCommonGood x \<longrightarrow> \<not> seeksOnlyPrivateAdvantage x)"
      "(\<forall> x. servile x \<longrightarrow> seeksOnlyPrivateAdvantage x)"
  shows "guidesMany office \<and> \<not> servile office"
  using assms by blast

lemma conditional_preservation_differs_from_intrinsic_indissolubility:
  fixes adam :: "'e"
    and obedient endowed preserved dissolubleByNature :: "'e \<Rightarrow> bool"
  assumes "obedient adam"
      "endowed adam"
      "dissolubleByNature adam"
      "(\<forall> x. obedient x \<longrightarrow> endowed x \<longrightarrow> preserved x)"
  shows "preserved adam \<and> dissolubleByNature adam"
  using assms by blast

lemma life_can_receive_perfections_without_suffering_harm:
  fixes state :: "'e"
    and senses changes harms preventsHarm :: "'e \<Rightarrow> bool"
  assumes "senses state"
      "(\<forall> x. senses x \<longrightarrow> changes x)"
      "preventsHarm state"
      "(\<forall> x. preventsHarm x \<longrightarrow> \<not> harms x)"
  shows "changes state \<and> \<not> harms state"
  using assms by blast

lemma animal_life_requires_nutrition_even_under_a_gift_of_preservation:
  fixes original risen :: "'e"
    and animalLife spiritualLife requiresFood :: "'e \<Rightarrow> bool"
  assumes "animalLife original"
      "spiritualLife risen"
      "(\<forall> s. animalLife s \<longrightarrow> requiresFood s)"
      "(\<forall> s. spiritualLife s \<longrightarrow> \<not> requiresFood s)"
  shows "requiresFood original \<and> \<not> requiresFood risen"
  using assms by blast

lemma finite_preservation_by_the_tree_calls_for_renewal_or_translation:
  fixes interval :: "'e"
    and expires persists renewed translated :: "'e \<Rightarrow> bool"
  assumes "expires interval"
      "persists interval"
      "(\<forall> t. expires t \<longrightarrow> persists t \<longrightarrow> renewed t \<or> translated t)"
      "\<not> translated interval"
  shows "renewed interval"
  using assms by blast

lemma the_end_of_human_multiplication_supports_generation_before_sin:
  fixes original :: "'e"
    and multiplicationIntended ordinaryGeneration :: "'e \<Rightarrow> bool"
    and intendedIndividuals :: "'e \<Rightarrow> bool"
  assumes "intendedIndividuals original"
      "(\<forall> s. intendedIndividuals s \<longrightarrow> multiplicationIntended s)"
      "(\<forall> s. multiplicationIntended s \<longrightarrow> ordinaryGeneration s)"
  shows "ordinaryGeneration original"
  using assms by blast

lemma generation_by_the_natural_act_does_not_require_unordered_desire:
  fixes firstState :: "'e"
    and generativeAct orderedPassions disorderedDesire :: "'e \<Rightarrow> bool"
  assumes "generativeAct firstState"
      "orderedPassions firstState"
      "(\<forall> s. orderedPassions s \<longrightarrow> \<not> disorderedDesire s)"
  shows "generativeAct firstState \<and> \<not> disorderedDesire firstState"
  using assms by blast

lemma innocent_infants_have_strength_proportioned_to_their_age:
  fixes suckling adultTask :: "'e"
    and suitable possible :: "'e \<Rightarrow> bool"
  assumes "suitable suckling"
      "\<not> suitable adultTask"
      "(\<forall> act. possible act \<longleftrightarrow> suitable act)"
  shows "possible suckling \<and> \<not> possible adultTask"
  using assms by blast

lemma the_ambit_of_generation_includes_both_sexes:
  fixes male female :: "'e"
    and belongsToHumanCompleteness realized :: "'e \<Rightarrow> bool"
  assumes "belongsToHumanCompleteness male \<and> belongsToHumanCompleteness female"
      "(\<forall> k. belongsToHumanCompleteness k \<longrightarrow> realized k)"
  shows "realized male \<and> realized female"
  using assms by blast

lemma a_gift_to_the_whole_nature_is_communicated_with_that_nature:
  fixes parent child :: "'e"
    and justice :: "'f"
    and sharesNature :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and speciesGift :: "'f \<Rightarrow> bool"
    and gifted :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "sharesNature child parent"
      "gifted parent justice"
      "speciesGift justice"
      "(\<forall> x y f. sharesNature x y \<longrightarrow> speciesGift f \<longrightarrow> gifted y f \<longrightarrow> gifted x f)"
  shows "gifted child justice"
  using assms by blast

lemma origination_in_justice_does_not_entail_confirmation:
  fixes infant :: "'e"
    and confirmed seesEssence generativeState :: "'e \<Rightarrow> bool"
  assumes "generativeState infant"
      "(\<forall> x. confirmed x \<longrightarrow> seesEssence x)"
      "(\<forall> x. seesEssence x \<longrightarrow> \<not> generativeState x)"
  shows "\<not> confirmed infant"
  using assms by blast

lemma natural_acquisition_excludes_complete_science_at_birth:
  fixes child :: "'e"
    and acquiresBySense alreadyComplete awaitsExperience :: "'e \<Rightarrow> bool"
  assumes "acquiresBySense child"
      "(\<forall> x. acquiresBySense x \<longrightarrow> awaitsExperience x)"
      "(\<forall> x. awaitsExperience x \<longrightarrow> \<not> alreadyComplete x)"
  shows "\<not> alreadyComplete child"
  using assms by blast

lemma immature_sensory_operations_limit_the_exercise_of_reason:
  fixes child :: "'e"
    and matureInnerSense completeUseOfReason :: "'e \<Rightarrow> bool"
  assumes "\<not> matureInnerSense child"
      "(\<forall> x. completeUseOfReason x \<longrightarrow> matureInnerSense x)"
  shows "\<not> completeUseOfReason child"
  using assms by blast

lemma the_spiritual_reading_preserves_the_literal_garden:
  fixes paradise :: "'e"
    and historicalNarrative bodilyPlace signifiesSpiritual :: "'e \<Rightarrow> bool"
  assumes "historicalNarrative paradise"
      "(\<forall> x. historicalNarrative x \<longrightarrow> bodilyPlace x)"
      "signifiesSpiritual paradise"
  shows "bodilyPlace paradise \<and> signifiesSpiritual paradise"
  using assms by blast

lemma paradise_supplies_food_and_a_temperate_environment:
  fixes garden :: "'e"
    and hasPlants mildAir repairsInternal protectsExternal suitableDwelling :: "'e \<Rightarrow> bool"
  assumes "hasPlants garden"
      "mildAir garden"
      "(\<forall> x. hasPlants x \<longrightarrow> repairsInternal x)"
      "(\<forall> x. mildAir x \<longrightarrow> protectsExternal x)"
      "(\<forall> x. repairsInternal x \<longrightarrow> protectsExternal x \<longrightarrow> suitableDwelling x)"
  shows "suitableDwelling garden"
  using assms by blast

lemma cultivating_and_keeping_the_garden_can_benefit_the_person:
  fixes work keeping :: "'e"
    and delightful preventsLoss benefitsPerson :: "'e \<Rightarrow> bool"
  assumes "delightful work"
      "preventsLoss keeping"
      "(\<forall> x. delightful x \<longrightarrow> benefitsPerson x)"
      "(\<forall> x. preventsLoss x \<longrightarrow> benefitsPerson x)"
  shows "benefitsPerson work \<and> benefitsPerson keeping"
  using assms by blast

lemma placement_after_creation_signifies_a_bestowed_good:
  fixes person :: "'e"
    and madeOutside laterPlaced grantedDwelling :: "'e \<Rightarrow> bool"
    and belongsByOriginalLocation :: "'e \<Rightarrow> bool"
  assumes "madeOutside person"
      "laterPlaced person"
      "(\<forall> x. laterPlaced x \<longrightarrow> grantedDwelling x)"
      "(\<forall> x. madeOutside x \<longrightarrow> \<not> belongsByOriginalLocation x)"
  shows "grantedDwelling person \<and> \<not> belongsByOriginalLocation person"
  using assms by blast

end
