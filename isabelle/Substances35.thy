theory Substances35
  imports Main
begin

text \<open>Could a created mind exist and think without bodily organs? Suárez distinguishes arguments for
  the possibility of such minds from arguments for their existence and from claims about what
  they could know or do.\<close>

text \<open>DM XXXV.1, paragraphs 3--9, 13--19, 23--26.\<close>
theorem possible_and_actual_separate_intelligences:
  fixes CoherentKindOfCreature CreatableKind PerfectCreatedOrder :: "'a \<Rightarrow> bool"
    and RequiresInstancesOfKind :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and RealizesIn :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and k u :: 'a
  assumes kind_coherent: "CoherentKindOfCreature k"
      and coherent_kinds_creatable: "\<forall> t. CoherentKindOfCreature t \<longrightarrow> CreatableKind t"
      and complete_order: "PerfectCreatedOrder u"
      and completeness_requires_kind: "\<forall> v. PerfectCreatedOrder v \<longrightarrow> RequiresInstancesOfKind v k"
      and required_kinds_instantiated: "\<forall> v t. RequiresInstancesOfKind v t \<longrightarrow> (\<exists> a. RealizesIn a t v)"
  shows "CreatableKind k \<and> (\<exists> a. RealizesIn a k u)"
  using assms by blast

text \<open>DM XXXV.2, paragraphs 2--9.\<close>
theorem knowledge_in_the_embodied_state:
  fixes NaturallyGraspsEssenceWhileEmbodied AdequateLikenessOf UnderCommonConcept
      HasNonspecificKnowledgeOf
      :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and SensibleRepresentation :: "'a \<Rightarrow> bool"
    and i a :: 'a
  assumes adequate_representation_required: "NaturallyGraspsEssenceWhileEmbodied i a \<longrightarrow> (\<exists> s. SensibleRepresentation s \<and> AdequateLikenessOf s a)"
      and senses_cannot_supply_it: "\<forall> s. SensibleRepresentation s \<longrightarrow> \<not> AdequateLikenessOf s a"
      and common_description: "UnderCommonConcept i a"
      and common_description_conveys_knowledge: "\<forall> x y. UnderCommonConcept x y \<longrightarrow> HasNonspecificKnowledgeOf x y"
  shows "(\<not> NaturallyGraspsEssenceWhileEmbodied i a) \<and> HasNonspecificKnowledgeOf i a"
  using assms by blast

text \<open>DM XXXV.3, paragraphs 6--23, 33--35, 45--58.\<close>
theorem created_spirits_have_finite_immaterial_perfection:
  fixes ThinksWithoutBodilyOrgans Immaterial NoBodilyParts ImmuneToNaturalDestruction Created
      FinitePerfection HasUnlimitedPresence FullyActualWithoutReceptivePotential
      KnowableToSuitablyCapableIntellect CanVaryOperation StrictlyEternal
      :: "'a \<Rightarrow> bool"
    and a :: 'a
  assumes activity_without_organs: "ThinksWithoutBodilyOrgans a"
      and operation_implies_immateriality: "ThinksWithoutBodilyOrgans a \<longrightarrow> Immaterial a"
      and consequences_of_immateriality: "Immaterial a \<longrightarrow> NoBodilyParts a \<and> ImmuneToNaturalDestruction a"
      and created_spirit: "Created a"
      and created_perfection_limited: "Created a \<longrightarrow> FinitePerfection a"
      and consequences_of_finitude: "FinitePerfection a \<longrightarrow> (\<not> HasUnlimitedPresence a) \<and> (\<not> FullyActualWithoutReceptivePotential a) \<and> KnowableToSuitablyCapableIntellect a"
      and activity_can_change: "CanVaryOperation a"
      and eternity_excludes_change: "StrictlyEternal a \<longrightarrow> \<not> CanVaryOperation a"
  shows "(NoBodilyParts a \<and> ImmuneToNaturalDestruction a) \<and> ((\<not> HasUnlimitedPresence a) \<and> (\<not> FullyActualWithoutReceptivePotential a) \<and> KnowableToSuitablyCapableIntellect a) \<and> \<not> StrictlyEternal a"
  using assms by blast

text \<open>DM XXXV.4, paragraphs 1--10, 16--24.\<close>
theorem angelic_representation_and_its_limits:
  fixes NaturallyUnderstands ImmediatelyPresent InfalliblyForesees :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and RepresentsTo :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and DeterminedByKnownCauses :: "'a \<Rightarrow> bool"
    and a x e :: 'a
  assumes natural_knowledge: "NaturallyUnderstands a x"
      and access_requires_presence_or_representation: "NaturallyUnderstands a x \<longrightarrow> ImmediatelyPresent x a \<or> (\<exists> s. RepresentsTo s x a)"
      and external_object: "\<not> ImmediatelyPresent x a"
      and foresight_requires_settled_causes: "InfalliblyForesees a e \<longrightarrow> DeterminedByKnownCauses e"
      and causes_leave_event_open: "\<not> DeterminedByKnownCauses e"
  shows "(\<exists> s. RepresentsTo s x a) \<and> \<not> InfalliblyForesees a e"
  using assms by blast

text \<open>DM XXXV.4, paragraphs 4--6, 18--20.\<close>
theorem knowledge_of_nature_and_free_thought:
  fixes KnowsNature FreeThoughtOf ReadsThought CommunicatedTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b t :: 'a
  assumes knowledge_of_nature: "KnowsNature a b"
      and private_thought: "FreeThoughtOf t b"
      and access_requires_disclosure: "\<forall> x. FreeThoughtOf x b \<longrightarrow> ReadsThought a x \<longrightarrow> CommunicatedTo x a"
      and no_disclosure: "\<not> CommunicatedTo t a"
  shows "KnowsNature a b \<and> \<not> ReadsThought a t"
  using assms by blast

text \<open>DM XXXV.5, paragraphs 1--8.\<close>
theorem free_spiritual_appetite:
  fixes IntellectualJudgment CapacityForFreeChoice MorallyDefective ClearlySeesSupremeGood :: "'a \<Rightarrow> bool"
    and AppearsGoodTo CanChoose NecessarilyLovesAboveAll :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a g x :: 'a
  assumes intellectual_judgment: "IntellectualJudgment a"
      and judgment_permits_choice: "\<forall> y. IntellectualJudgment y \<longrightarrow> CapacityForFreeChoice y"
      and appears_good: "AppearsGoodTo x a"
      and available_choice: "\<forall> y z. CapacityForFreeChoice y \<longrightarrow> AppearsGoodTo z y \<longrightarrow> CanChoose y z"
      and defective_option: "MorallyDefective x"
      and necessary_love_requires_vision: "NecessarilyLovesAboveAll a g \<longrightarrow> ClearlySeesSupremeGood a"
      and vision_absent: "\<not> ClearlySeesSupremeGood a"
  shows "CapacityForFreeChoice a \<and> (\<exists> z. CanChoose a z \<and> MorallyDefective z) \<and> \<not> NecessarilyLovesAboveAll a g"
  using assms by blast

text \<open>DM XXXV.6, paragraphs 2--15, 18--22, 28--30.\<close>
theorem transitive_power_of_created_intelligences:
  fixes DirectlyBringsSubstanceIntoExistence Creates ProducesSubstantialFormFromMatter
      HasPowerToMove CanChangeLocationOf
      :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b :: 'a
  assumes routes_of_direct_production: "DirectlyBringsSubstanceIntoExistence a b \<longrightarrow> Creates a b \<or> ProducesSubstantialFormFromMatter a b"
      and no_creation: "\<not> Creates a b"
      and no_immediate_generation: "\<not> ProducesSubstantialFormFromMatter a b"
      and power_of_motion: "HasPowerToMove a b"
      and movement_within_power: "\<forall> i x. HasPowerToMove i x \<longrightarrow> CanChangeLocationOf i x"
  shows "(\<not> DirectlyBringsSubstanceIntoExistence a b) \<and> CanChangeLocationOf a b"
  using assms by blast

text \<open>DM XXXV.6, paragraphs 15--22.\<close>
theorem local_motion_can_mediate_generation:
  fixes MovesTogether ArrangesForInteraction ProducesByInteraction :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and IndirectlyHelpsProduce DirectlyProducesFormFromMatter :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b c e :: 'a
  assumes brings_agents_together: "MovesTogether a b c"
      and motion_arranges_interaction: "\<forall> i x y. MovesTogether i x y \<longrightarrow> ArrangesForInteraction i x y"
      and bodily_agents_produce: "ProducesByInteraction b c e"
      and mediated_contribution: "\<forall> i. ArrangesForInteraction i b c \<longrightarrow> ProducesByInteraction b c e \<longrightarrow> IndirectlyHelpsProduce i e"
      and no_direct_generation: "\<not> DirectlyProducesFormFromMatter a e"
  shows "IndirectlyHelpsProduce a e \<and> \<not> DirectlyProducesFormFromMatter a e"
  using assms by blast

end
