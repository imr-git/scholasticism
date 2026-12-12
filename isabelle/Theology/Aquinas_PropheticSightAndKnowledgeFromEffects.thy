theory Aquinas_PropheticSightAndKnowledgeFromEffects
  imports Aquinas_OneExemplarAndSeveralObjects Lombard_Trinitarian_Witness_Arguments
begin

lemma transferring_pauls_future_sense_of_face_to_face_to_jacob_yields_a_mortal_witness:
  fixes jacob :: "'person"
    and inLife faceToFace seesEssence :: "'person \<Rightarrow> bool"
  assumes "inLife jacob \<and> faceToFace jacob"
    "\<forall> p. faceToFace p \<longrightarrow> seesEssence p"
  shows "\<exists> p. inLife p \<and> seesEssence p"
  using assms by auto

lemma the_objector_reads_numbers_as_attesting_essential_vision_to_moses_before_his_death:
  fixes moses :: "'person"
    and lives openSpeech sees :: "'person \<Rightarrow> bool"
  assumes "lives moses \<and> openSpeech moses"
    "\<forall> p. openSpeech p \<longrightarrow> sees p"
  shows "\<exists> p. lives p \<and> sees p"
  using assms by auto

lemma judging_in_a_common_truth_entails_essential_sight_only_if_the_standard_itself_is_directly_seen:
  fixes first second :: "'person"
    and truth :: "'kind"
    and judgesBy seesInItself :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "judgesBy first truth \<and> judgesBy second truth"
    "\<forall> p k. judgesBy p k \<longrightarrow> seesInItself p k"
  shows "seesInItself first truth \<and> seesInItself second truth"
  using assms by auto

lemma the_presence_argument_requires_every_essential_presence_to_be_presence_as_an_intelligible_object:
  fixes god :: "'kind"
    and reallyPresent presentAsObject intellectuallySeen :: "'kind \<Rightarrow> bool"
  assumes "reallyPresent god"
    "\<forall> k. reallyPresent k \<longrightarrow> presentAsObject k"
    "\<forall> k. presentAsObject k \<longrightarrow> intellectuallySeen k"
  shows "intellectuallySeen god"
  using assms by auto

lemma the_gloss_on_exodus_distinguishes_mortal_apparitions_from_vision_of_the_nature:
  fixes prophet :: "'person"
    and ordinary seesImage seesNature :: "'person \<Rightarrow> bool"
  assumes "ordinary prophet \<and> seesImage prophet"
    "\<forall> p. ordinary p \<longrightarrow> \<not> seesNature p"
  shows "\<exists> p. seesImage p \<and> \<not> seesNature p"
  using assms by auto

lemma a_materially_derived_representation_cannot_mediate_essential_vision_in_the_ordinary_embodied_mode:
  fixes ordinary sees :: "'person \<Rightarrow> bool"
    and created determinate represents adequateMedium :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. ordinary p \<longrightarrow> sees p \<longrightarrow> (\<exists> k. created k \<and> adequateMedium k)"
    "\<forall> k. created k \<longrightarrow> determinate k"
    "\<forall> k. determinate k \<longrightarrow> \<not> represents k"
    "\<forall> k. adequateMedium k \<longrightarrow> represents k"
  shows "\<forall> p. ordinary p \<longrightarrow> \<not> sees p"
  using no_created_species_suffices_for_vision[OF assms(2,3,4)] assms(1) by blast

lemma jacobs_words_admit_representative_prophecy_or_an_exceptional_contemplation:
  fixes imageVision elevatedContemplation reportedFace :: "bool"
  assumes "imageVision \<or> elevatedContemplation"
    "imageVision \<longrightarrow> reportedFace"
    "elevatedContemplation \<longrightarrow> reportedFace"
  shows "reportedFace"
  using assms by auto

lemma a_rapture_while_living_preserves_the_exclusion_of_vision_in_ordinary_sensory_activity:
  fixes moses paul :: "'person"
    and living sees usesSenses :: "'person \<Rightarrow> bool"
  assumes "(living moses \<and> sees moses) \<and> (living paul \<and> sees paul)"
    "\<forall> p. usesSenses p \<longrightarrow> \<not> sees p"
  shows "(living moses \<and> \<not> usesSenses moses) \<and> (living paul \<and> \<not> usesSenses paul)"
  using assms by auto

lemma illumination_by_a_source_does_not_require_seeing_the_source_itself:
  fixes observer :: "'person"
    and judgesUnderLight seesSource :: "'person \<Rightarrow> bool"
  assumes "judgesUnderLight observer"
    "\<not> seesSource observer"
  shows "\<not> (\<forall> p. judgesUnderLight p \<longrightarrow> seesSource p)"
  using assms by auto

lemma general_divine_presence_is_distinct_from_presence_as_the_immediate_object_of_vision:
  fixes pilgrim :: "'person"
    and presentByEssence presentToKnowledge seesIntellectually :: "'person \<Rightarrow> bool"
  assumes "presentByEssence pilgrim"
    "\<not> presentToKnowledge pilgrim"
    "\<forall> p. seesIntellectually p \<longrightarrow> presentToKnowledge p"
  shows "presentByEssence pilgrim \<and> \<not> seesIntellectually pilgrim"
  using assms by auto

lemma the_boethian_limit_on_grasping_simple_form_excludes_all_knowledge_only_under_an_extra_equivalence:
  fixes god :: "'kind"
    and simple knowsWhat knowsNaturally :: "'kind \<Rightarrow> bool"
  assumes "simple god"
    "\<forall> k. simple k \<longrightarrow> \<not> knowsWhat k"
    "\<forall> k. knowsNaturally k \<longrightarrow> knowsWhat k"
  shows "\<not> knowsNaturally god"
  using assms by auto

lemma the_phantasm_requirement_excludes_god_only_if_the_image_must_be_of_the_same_object:
  fixes god :: "'kind"
    and hasOwnPhantasm naturallyKnown incorporeal :: "'kind \<Rightarrow> bool"
  assumes "incorporeal god"
    "\<forall> k. incorporeal k \<longrightarrow> \<not> hasOwnPhantasm k"
    "\<forall> k. naturallyKnown k \<longrightarrow> hasOwnPhantasm k"
  shows "\<not> naturallyKnown god"
  using assms by auto

lemma the_purity_objection_needs_a_restriction_covering_every_kind_of_divine_knowledge:
  fixes impureKnower :: "'person"
    and knowsByReason knowsGod pure :: "'person \<Rightarrow> bool"
  assumes "\<not> pure impureKnower"
    "\<forall> p. knowsByReason p \<longrightarrow> knowsGod p"
    "\<forall> p. knowsGod p \<longrightarrow> pure p"
  shows "\<not> knowsByReason impureKnower"
  using assms by auto

lemma pauls_manifestation_claim_yields_a_natural_object_of_knowledge_on_the_stated_interpretation:
  fixes truth :: "'kind"
    and concerningGod manifest naturallyKnowable :: "'kind \<Rightarrow> bool"
  assumes "concerningGod truth \<and> manifest truth"
    "\<forall> k. manifest k \<longrightarrow> naturallyKnowable k"
  shows "\<exists> k. concerningGod k \<and> naturallyKnowable k"
  using assms by auto

lemma the_causal_description_of_an_effect_yields_an_existent_cause_without_defining_its_essence:
  fixes effect god :: "'kind"
    and existsNow isFirst :: "'kind \<Rightarrow> bool"
    and causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and comprehendsEssence :: "'kind \<Rightarrow> bool"
  assumes "existsNow effect"
    "existsNow effect \<longrightarrow> (\<exists> c. causes c effect)"
    "\<forall> c. causes c effect \<longrightarrow> existsNow c"
    "\<forall> c. causes c effect \<longrightarrow> isFirst c"
    "\<forall> c. isFirst c \<longrightarrow> c = god"
    "\<not> comprehendsEssence god"
  shows "existsNow god \<and> \<not> comprehendsEssence god"
  using proper_cause_from_effect[where exists_now=existsNow and causes=causes and proper=isFirst and effect=effect, OF assms(1) assms(2)[rule_format] assms(3)[rule_format] assms(4)[rule_format]] assms(5,6) by blast

lemma existential_knowledge_of_a_simple_thing_can_be_present_without_quidditative_knowledge:
  fixes god :: "'kind"
    and knownToExist knownInEssence :: "'kind \<Rightarrow> bool"
  assumes "knownToExist god"
    "\<not> knownInEssence god"
  shows "\<not> (\<forall> k. knownToExist k \<longrightarrow> knownInEssence k)"
  using assms by auto

lemma the_phantasm_of_an_effect_can_be_the_sensory_start_of_knowledge_of_its_cause:
  fixes image effect god :: "'kind"
    and presents causedBy reaches :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "presents image effect"
    "causedBy effect god"
    "\<forall> i e c. presents i e \<longrightarrow> causedBy e c \<longrightarrow> reaches i c"
  shows "reaches image god"
  using assms by auto

lemma augustines_reconsideration_supplies_a_counterexample_to_purity_as_a_condition_of_all_true_judgment:
  fixes p :: "'person"
    and truth :: "'kind"
    and pure :: "'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> pure p \<and> knows p truth"
  shows "\<not> (\<forall> x k. knows x k \<longrightarrow> pure x)"
  using assms by auto

lemma the_same_divine_object_can_be_known_naturally_by_an_impure_person_without_granting_that_person_essential_vision:
  fixes inquirer :: "'person"
    and god natural vision :: "'kind"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and pure :: "'person \<Rightarrow> bool"
  assumes "knows inquirer god natural"
    "\<not> pure inquirer"
    "\<forall> m. knows m god vision \<longrightarrow> pure m"
  shows "natural \<noteq> vision \<and> \<not> knows inquirer god vision \<and> \<not> (\<forall> m s. knows m god s \<longrightarrow> pure m)"
  using the_counterexample_to_undifferentiated_knowledge_leaves_open_a_purity_condition_for_its_specified_object_and_mode[where impure=inquirer and ordinary=god and highest=god and natural=natural and vision=vision and knows=knows and pure=pure] assms by blast

end
