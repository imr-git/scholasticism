/-! Disputation XXXV.

Could a created mind exist and think without bodily organs? Suárez distinguishes arguments for the
possibility of such minds from arguments for their existence and from claims about what they could
know or do.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXXV

/-- DM XXXV.1, §§3–9, 13–19, 23–26. -/
theorem possible_and_actual_separate_intelligences {α : Type u}
    (CoherentKindOfCreature CreatableKind PerfectCreatedOrder : α → Prop)
    (RequiresInstancesOfKind : α → α → Prop)
    (RealizesIn : α → α → α → Prop)
    (k u : α)
    (kind_coherent : CoherentKindOfCreature k)
    (coherent_kinds_creatable : ∀ t, CoherentKindOfCreature t → CreatableKind t)
    (complete_order : PerfectCreatedOrder u)
    (completeness_requires_kind : ∀ v, PerfectCreatedOrder v → RequiresInstancesOfKind v k)
    (required_kinds_instantiated : ∀ v t, RequiresInstancesOfKind v t → (∃ a, RealizesIn a t v)) :
    CreatableKind k ∧ (∃ a, RealizesIn a k u) := by
  exact ⟨coherent_kinds_creatable k kind_coherent, required_kinds_instantiated u k (completeness_requires_kind u complete_order)⟩

/-- DM XXXV.2, §§2–9. -/
theorem knowledge_in_the_embodied_state {α : Type u}
    (NaturallyGraspsEssenceWhileEmbodied AdequateLikenessOf UnderCommonConcept HasNonspecificKnowledgeOf
      : α → α → Prop)
    (SensibleRepresentation : α → Prop)
    (i a : α)
    (adequate_representation_required : NaturallyGraspsEssenceWhileEmbodied i a →
      (∃ s, SensibleRepresentation s ∧ AdequateLikenessOf s a))
    (senses_cannot_supply_it : ∀ s, SensibleRepresentation s → ¬ AdequateLikenessOf s a)
    (common_description : UnderCommonConcept i a)
    (common_description_conveys_knowledge : ∀ x y, UnderCommonConcept x y → HasNonspecificKnowledgeOf x y) :
    (¬ NaturallyGraspsEssenceWhileEmbodied i a) ∧ HasNonspecificKnowledgeOf i a := by
  exact ⟨fun h => (adequate_representation_required h).elim (fun s hs => senses_cannot_supply_it s hs.1 hs.2), common_description_conveys_knowledge i a common_description⟩

/-- DM XXXV.3, §§6–23, 33–35, 45–58. -/
theorem created_spirits_have_finite_immaterial_perfection {α : Type u}
    (ThinksWithoutBodilyOrgans Immaterial NoBodilyParts ImmuneToNaturalDestruction Created
      FinitePerfection HasUnlimitedPresence FullyActualWithoutReceptivePotential
      KnowableToSuitablyCapableIntellect CanVaryOperation StrictlyEternal
      : α → Prop)
    (a : α)
    (activity_without_organs : ThinksWithoutBodilyOrgans a)
    (operation_implies_immateriality : ThinksWithoutBodilyOrgans a → Immaterial a)
    (consequences_of_immateriality : Immaterial a → NoBodilyParts a ∧ ImmuneToNaturalDestruction a)
    (created_spirit : Created a)
    (created_perfection_limited : Created a → FinitePerfection a)
    (consequences_of_finitude : FinitePerfection a →
      (¬ HasUnlimitedPresence a) ∧ (¬ FullyActualWithoutReceptivePotential a) ∧ KnowableToSuitablyCapableIntellect a)
    (activity_can_change : CanVaryOperation a)
    (eternity_excludes_change : StrictlyEternal a → ¬ CanVaryOperation a) :
    (NoBodilyParts a ∧ ImmuneToNaturalDestruction a) ∧ ((¬ HasUnlimitedPresence a) ∧ (¬ FullyActualWithoutReceptivePotential a) ∧ KnowableToSuitablyCapableIntellect a) ∧ ¬ StrictlyEternal a := by
  exact ⟨consequences_of_immateriality (operation_implies_immateriality activity_without_organs), consequences_of_finitude (created_perfection_limited created_spirit), fun h => eternity_excludes_change h activity_can_change⟩

/-- DM XXXV.4, §§1–10, 16–24. -/
theorem angelic_representation_and_its_limits {α : Type u}
    (NaturallyUnderstands ImmediatelyPresent InfalliblyForesees : α → α → Prop)
    (RepresentsTo : α → α → α → Prop)
    (DeterminedByKnownCauses : α → Prop)
    (a x e : α)
    (natural_knowledge : NaturallyUnderstands a x)
    (access_requires_presence_or_representation : NaturallyUnderstands a x →
      ImmediatelyPresent x a ∨ (∃ s, RepresentsTo s x a))
    (external_object : ¬ ImmediatelyPresent x a)
    (foresight_requires_settled_causes : InfalliblyForesees a e → DeterminedByKnownCauses e)
    (causes_leave_event_open : ¬ DeterminedByKnownCauses e) :
    (∃ s, RepresentsTo s x a) ∧ ¬ InfalliblyForesees a e := by
  exact ⟨(access_requires_presence_or_representation natural_knowledge).elim (fun h => (external_object h).elim) id, fun h => causes_leave_event_open (foresight_requires_settled_causes h)⟩

/-- DM XXXV.4, §§4–6, 18–20. -/
theorem knowledge_of_nature_and_free_thought {α : Type u}
    (KnowsNature FreeThoughtOf ReadsThought CommunicatedTo : α → α → Prop)
    (a b t : α)
    (knowledge_of_nature : KnowsNature a b)
    (private_thought : FreeThoughtOf t b)
    (access_requires_disclosure : ∀ x, FreeThoughtOf x b → ReadsThought a x → CommunicatedTo x a)
    (no_disclosure : ¬ CommunicatedTo t a) :
    KnowsNature a b ∧ ¬ ReadsThought a t := by
  exact ⟨knowledge_of_nature, fun h => no_disclosure (access_requires_disclosure t private_thought h)⟩

/-- DM XXXV.5, §§1–8. -/
theorem free_spiritual_appetite {α : Type u}
    (IntellectualJudgment CapacityForFreeChoice MorallyDefective ClearlySeesSupremeGood : α → Prop)
    (AppearsGoodTo CanChoose NecessarilyLovesAboveAll : α → α → Prop)
    (a g x : α)
    (intellectual_judgment : IntellectualJudgment a)
    (judgment_permits_choice : ∀ y, IntellectualJudgment y → CapacityForFreeChoice y)
    (appears_good : AppearsGoodTo x a)
    (available_choice : ∀ y z, CapacityForFreeChoice y → AppearsGoodTo z y → CanChoose y z)
    (defective_option : MorallyDefective x)
    (necessary_love_requires_vision : NecessarilyLovesAboveAll a g → ClearlySeesSupremeGood a)
    (vision_absent : ¬ ClearlySeesSupremeGood a) :
    CapacityForFreeChoice a ∧ (∃ z, CanChoose a z ∧ MorallyDefective z) ∧ ¬ NecessarilyLovesAboveAll a g := by
  exact ⟨judgment_permits_choice a intellectual_judgment, ⟨x,available_choice a x (judgment_permits_choice a intellectual_judgment) appears_good,defective_option⟩, fun h => vision_absent (necessary_love_requires_vision h)⟩

/-- DM XXXV.6, §§2–15, 18–22, 28–30. -/
theorem transitive_power_of_created_intelligences {α : Type u}
    (DirectlyBringsSubstanceIntoExistence Creates ProducesSubstantialFormFromMatter HasPowerToMove
      CanChangeLocationOf
      : α → α → Prop)
    (a b : α)
    (routes_of_direct_production : DirectlyBringsSubstanceIntoExistence a b →
      Creates a b ∨ ProducesSubstantialFormFromMatter a b)
    (no_creation : ¬ Creates a b)
    (no_immediate_generation : ¬ ProducesSubstantialFormFromMatter a b)
    (power_of_motion : HasPowerToMove a b)
    (movement_within_power : ∀ i x, HasPowerToMove i x → CanChangeLocationOf i x) :
    (¬ DirectlyBringsSubstanceIntoExistence a b) ∧ CanChangeLocationOf a b := by
  exact ⟨fun h => (routes_of_direct_production h).elim no_creation no_immediate_generation, movement_within_power a b power_of_motion⟩

/-- DM XXXV.6, §§15–22. -/
theorem local_motion_can_mediate_generation {α : Type u}
    (MovesTogether ArrangesForInteraction ProducesByInteraction : α → α → α → Prop)
    (IndirectlyHelpsProduce DirectlyProducesFormFromMatter : α → α → Prop)
    (a b c e : α)
    (brings_agents_together : MovesTogether a b c)
    (motion_arranges_interaction : ∀ i x y, MovesTogether i x y → ArrangesForInteraction i x y)
    (bodily_agents_produce : ProducesByInteraction b c e)
    (mediated_contribution : ∀ i, ArrangesForInteraction i b c → ProducesByInteraction b c e → IndirectlyHelpsProduce i e)
    (no_direct_generation : ¬ DirectlyProducesFormFromMatter a e) :
    IndirectlyHelpsProduce a e ∧ ¬ DirectlyProducesFormFromMatter a e := by
  exact ⟨mediated_contribution a (motion_arranges_interaction a b c brings_agents_together) bodily_agents_produce,no_direct_generation⟩

end Suarez.DMXXXV
