theory Aquinas_HumanKnowledge
  imports Aquinas_RationalChoice
begin

lemma the_mode_of_a_known_form_follows_its_recipient:
  fixes body intellect :: "'e"
    and form :: "'f"
    and bodily immaterial :: "'e \<Rightarrow> bool"
    and received :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and immaterialReception :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "bodily body"
      "received intellect form"
      "immaterial intellect"
      "(\<forall> r f. immaterial r \<longrightarrow> received r f \<longrightarrow> immaterialReception r f)"
  shows "bodily body \<and> immaterialReception intellect form"
  using assms by blast

lemma knowledge_of_all_through_essence_is_unique_to_the_first_cause:
  fixes god soul :: "'e"
    and knowsAllByEssence containsAllImmaterially :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. knowsAllByEssence x \<longrightarrow> containsAllImmaterially x)"
      "(\<forall> x. containsAllImmaterially x \<longrightarrow> x = god)"
      "soul \<noteq> god"
  shows "\<not> knowsAllByEssence soul"
  using assms by blast

lemma the_missing_sense_tests_the_innate_species_account:
  fixes learner :: "'e"
    and color :: "'f"
    and hasInnate canKnow :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and universalStore :: "bool"
  assumes "universalStore \<longrightarrow> (\<forall> x f. hasInnate x f)"
      "(\<forall> x f. hasInnate x f \<longrightarrow> canKnow x f)"
      "\<not> canKnow learner color"
  shows "\<not> universalStore"
  using assms by blast

lemma a_separate_source_alone_cannot_explain_sense_specific_dependence:
  fixes learner :: "'e"
    and color :: "'f"
    and turnsToSource receives :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and otherSenseCalls :: "'e \<Rightarrow> bool"
    and directInflux :: "bool"
  assumes "otherSenseCalls learner"
      "(\<forall> x f. directInflux \<longrightarrow> otherSenseCalls x \<longrightarrow> turnsToSource x f)"
      "(\<forall> x f. turnsToSource x f \<longrightarrow> receives x f)"
      "\<not> receives learner color"
  shows "\<not> directInflux"
  using assms by blast

lemma a_participated_light_can_ground_knowledge_without_vision_of_its_source:
  fixes mind divineLight :: "'e"
    and nature :: "'f"
    and participates sees :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and perceives learnsUnder :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "participates mind divineLight"
      "perceives mind nature"
      "(\<forall> x l f. participates x l \<longrightarrow> perceives x f \<longrightarrow> learnsUnder x f)"
      "\<not> sees mind divineLight"
  shows "learnsUnder mind nature \<and> \<not> sees mind divineLight"
  using assms by blast

lemma sensory_origin_and_intellectual_actualization_both_contribute:
  fixes image :: "'e"
    and nature :: "'f"
    and sensible :: "'e \<Rightarrow> bool"
    and represents :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and abstracted actual :: "'f \<Rightarrow> bool"
    and sufficientAlone :: "'e \<Rightarrow> bool"
  assumes "sensible image"
      "represents image nature"
      "(\<forall> i f. sensible i \<longrightarrow> represents i f \<longrightarrow> abstracted f)"
      "(\<forall> f. abstracted f \<longrightarrow> actual f)"
      "(\<forall> i f. represents i f \<longrightarrow> abstracted f \<longrightarrow> \<not> sufficientAlone i)"
  shows "actual nature \<and> \<not> sufficientAlone image"
  using assms by blast

lemma embodied_understanding_requires_a_return_to_phantasms:
  fixes mind :: "'e"
    and nature :: "'f"
    and understands considersInParticular turnsToImage :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "understands mind nature"
      "(\<forall> x f. understands x f \<longrightarrow> considersInParticular x f)"
      "(\<forall> x f. considersInParticular x f \<longrightarrow> turnsToImage x f)"
  shows "turnsToImage mind nature"
  using assms by blast

lemma suspension_of_sense_limits_complete_judgment:
  fixes dreamer :: "'e"
    and perfectJudgment comparesToThings sensoryAccess :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. perfectJudgment x \<longrightarrow> comparesToThings x)"
      "(\<forall> x. comparesToThings x \<longrightarrow> sensoryAccess x)"
      "\<not> sensoryAccess dreamer"
  shows "\<not> perfectJudgment dreamer"
  using assms by blast

lemma abstraction_leaves_individuating_matter_out_of_consideration:
  fixes image :: "'e"
    and nature :: "'f"
    and presents :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and individuallyConditioned :: "'e \<Rightarrow> bool"
    and understoodApart abstractedFrom :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "presents image nature"
      "individuallyConditioned image"
      "understoodApart nature image"
      "(\<forall> i f. presents i f \<longrightarrow> individuallyConditioned i \<longrightarrow> understoodApart f i \<longrightarrow> abstractedFrom f i)"
  shows "abstractedFrom nature image"
  using assms by blast

lemma external_subject_matter_excludes_science_of_images_alone:
  fixes stone :: "'e"
    and scientificObject understood internalSpecies :: "'e \<Rightarrow> bool"
  assumes "scientificObject stone"
      "(\<forall> x. scientificObject x \<longrightarrow> understood x)"
      "\<not> internalSpecies stone"
  shows "\<not> ((\<forall> x. understood x \<longrightarrow> internalSpecies x))"
  using assms by blast

lemma indistinct_grasp_of_a_kind_precedes_distinct_understanding:
  fixes living animal human :: "'e"
    and isBroader earlier :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "isBroader living animal"
      "isBroader animal human"
      "(\<forall> x y. isBroader x y \<longrightarrow> earlier x y)"
      "(\<forall> x y z. earlier x y \<longrightarrow> earlier y z \<longrightarrow> earlier x z)"
  shows "earlier living human"
  using assms by blast

lemma distinct_simultaneous_intelligibles_require_a_common_form:
  fixes aThing bThing :: "'e"
    and moment :: "'f"
    and independentlyAttended :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and speciesAt :: "'f \<Rightarrow> 'e"
    and speciesOf :: "'e \<Rightarrow> 'e"
  assumes "speciesOf aThing \<noteq> speciesOf bThing"
      "(\<forall> x t. independentlyAttended x t \<longrightarrow> speciesOf x = speciesAt t)"
  shows "\<not> (independentlyAttended aThing moment \<and> independentlyAttended bThing moment)"
  using assms by metis

lemma successive_apprehension_requires_judgment_to_join_what_is_learned:
  fixes subject property :: "'e"
    and first later :: "'f"
    and grasps :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and judgesTogether :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and completesKnowledge :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "grasps first subject"
      "grasps later property"
      "(\<forall> x y. grasps first x \<longrightarrow> grasps later y \<longrightarrow> completesKnowledge x y \<longrightarrow> judgesTogether x y)"
      "completesKnowledge subject property"
  shows "judgesTogether subject property"
  using assms by blast

lemma a_false_definition_can_arise_by_assigning_it_to_another_kind:
  fixes circle triangle :: "'e"
    and definitionOf :: "'e \<Rightarrow> 'e"
    and applies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "circle \<noteq> triangle"
      "(\<forall> x y. applies (definitionOf x) y \<longrightarrow> x = y)"
  shows "\<not> applies (definitionOf circle) triangle"
  using assms by blast

lemma one_truth_can_be_understood_with_different_degrees_of_clarity:
  fixes first second :: "'e"
    and speciesOf :: "'e \<Rightarrow> 'f"
    and clarity :: "'e \<Rightarrow> 'g"
    and shared :: "'f"
  assumes "speciesOf first = shared"
      "speciesOf second = shared"
      "clarity first \<noteq> clarity second"
  shows "speciesOf first = speciesOf second \<and> first \<noteq> second"
  using assms by metis

lemma a_privative_definition_presupposes_knowledge_of_its_positive_term:
  fixes point part :: "'e"
    and privativelyDefinedThrough priorInKnowledge :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and usesInAccount :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "privativelyDefinedThrough point part"
      "(\<forall> x y. privativelyDefinedThrough x y \<longrightarrow> usesInAccount x y)"
      "(\<forall> x y. usesInAccount x y \<longrightarrow> priorInKnowledge y x)"
  shows "priorInKnowledge part point"
  using assms by blast

lemma indirect_singular_knowledge_through_a_return_to_the_image:
  fixes socrates :: "'e"
    and image :: "'f"
    and depicts :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and consulted :: "'f \<Rightarrow> bool"
    and indirectlyKnown directlyUniversal :: "'e \<Rightarrow> bool"
    and singular :: "'e \<Rightarrow> bool"
  assumes "depicts image socrates"
      "consulted image"
      "(\<forall> i x. consulted i \<longrightarrow> depicts i x \<longrightarrow> indirectlyKnown x)"
      "singular socrates"
      "(\<forall> x. singular x \<longrightarrow> \<not> directlyUniversal x)"
  shows "indirectlyKnown socrates \<and> \<not> directlyUniversal socrates"
  using assms by blast

lemma potentially_unbounded_enumeration_has_no_last_stage:
  fixes beyond :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and stageExhausts :: "'e \<Rightarrow> bool"
  assumes "(\<forall> n. (\<exists> m. beyond m n))"
      "(\<forall> n. stageExhausts n \<longrightarrow> (\<forall> m. \<not> beyond m n))"
  shows "\<not> ((\<exists> n. stageExhausts n))"
  using assms by blast

lemma a_contingent_run_can_have_a_necessary_consequence:
  fixes running moving :: "'e \<Rightarrow> bool"
    and now thenState :: "'e"
  assumes "running now"
      "\<not> running thenState"
      "(\<forall> s. running s \<longrightarrow> moving s)"
  shows "moving now \<and> \<not> ((\<forall> s. running s))"
  using assms by blast

lemma knowledge_from_a_necessary_cause_differs_from_conjecture:
  fixes eclipse storm :: "'e"
    and necessaryCause usualCause certain forecast :: "'e \<Rightarrow> bool"
  assumes "necessaryCause eclipse"
      "usualCause storm"
      "(\<forall> x. necessaryCause x \<longrightarrow> certain x)"
      "(\<forall> x. usualCause x \<longrightarrow> forecast x)"
  shows "certain eclipse \<and> forecast storm"
  using assms by blast

end
