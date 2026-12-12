import Scholasticism.Lombard.KnowledgeAndAuthorshipArguments
import Scholasticism.Aquinas.TheFacultyOfKnowingAndTheFormThroughWhichItKnows

namespace Aquinas.Prima

/-- ST I. 55.2, arg. 1 The exhaustive causal division. -/
theorem the_dilemma_of_exemplar_or_image_makes_a_cognitive_likeness_depend_on_the_object_only_if_the_two_causal_directions_are_exhaustive
    (Kind : Type)
    (thing likeness : Kind)
    (resembles causes : Kind → Kind → Prop)
    (represents : resembles likeness thing)
    (alternatives : ∀ a b, resembles a b → causes a b ∨ causes b a)
    (createdKnowledge : ¬ causes likeness thing)
    : causes thing likeness ∧ ¬ (causes thing likeness → causes likeness thing) := by
  have c := (alternatives _ _ represents).resolve_left createdKnowledge
  exact ⟨c,fun h => createdKnowledge (h c)⟩

/-- ST I. 55.2, arg. 2 A comparison across two axes. -/
theorem greater_intellectual_light_entails_the_proposed_abstraction_only_under_a_transfer_across_two_different_inputs
    (Person Kind : Type)
    (human angel : Person)
    (image thing : Kind)
    (strength : Person → Nat)
    (canAbstract : Person → Kind → Prop)
    (humanAct : canAbstract human image)
    (greater : strength human < strength angel)
    (transfer : ∀ x y f, strength x < strength y → canAbstract x f → canAbstract y f)
    : canAbstract angel image ∧ ((canAbstract angel image → canAbstract angel thing) ↔ canAbstract angel thing) := by
  have h := transfer _ _ _ greater humanAct
  exact ⟨h,⟨fun q => q h,fun actual _ => actual⟩⟩

/-- ST I. 55.2, arg. 3 The purpose assigned to motion. -/
theorem equal_access_to_nearby_and_remote_objects_makes_a_journey_useless_only_if_its_entire_purpose_is_to_learn
    (Person Kind : Type)
    (before after : Person)
    (knows : Person → Kind → Prop)
    (useful forLearning : Prop)
    (equalAccess : ∀ x, knows before x ↔ knows after x)
    (gain : forLearning → (∃ x, knows after x ∧ ¬ knows before x))
    (exclusive : useful → forLearning)
    : ¬ forLearning ∧ ¬ useful := by
  have n : ¬ forLearning := by
    intro h
    obtain ⟨x,k,no⟩ := gain h
    exact no ((equalAccess x).2 k)
  exact ⟨n,fun u => n (exclusive u)⟩

/-- ST I. 55.2, s. c. The unity of angelic apprehension. -/
theorem receiving_a_divine_truth_without_assembling_sensible_parts_refutes_a_universal_requirement_for_sensory_acquisition
    (Kind : Type)
    (truth : Kind)
    (divine known gatheredFromSenses : Kind → Prop)
    (participation : divine truth ∧ known truth)
    (dionysius : ∀ x, divine x → known x → ¬ gatheredFromSenses x)
    : (known truth ∧ ¬ gatheredFromSenses truth) ∧ ¬ (∀ x, known x → gatheredFromSenses x) := by
  have n := dionysius _ participation.1 participation.2
  exact ⟨⟨participation.2,n⟩,fun all => n (all _ participation.2)⟩

/-- ST I. 55.2, co. The comparison with higher and lower bodies. -/
theorem successive_reception_of_incompatible_forms_in_an_earthly_subject_and_the_possession_of_a_complete_range_give_two_patterns_of_perfection
    (Person Kind : Type)
    (lower upper : Person)
    (pending : Kind)
    (possible realized : Person → Kind → Prop)
    (matter : possible lower pending ∧ ¬ realized lower pending)
    (fullness : ∀ f, possible upper f → realized upper f)
    : (∃ f, possible lower f ∧ ¬ realized lower f) ∧ ¬ (∃ f, possible upper f ∧ ¬ realized upper f) ∧ lower ≠ upper := by
  have n : ¬ ∃ f, possible upper f ∧ ¬ realized upper f := by
    rintro ⟨f,p,r⟩
    exact r (fullness _ p)
  exact ⟨⟨_,matter⟩,n,fun e => matter.2 (e ▸ fullness _ (e ▸ matter.1))⟩

/-- ST I. 55.2, co. The two modes of receiving intellectual perfection. -/
theorem when_natural_species_are_either_abstracted_or_connatural_the_absence_of_sense_excludes_the_acquired_origin
    (Person Kind : Type)
    (angel : Person)
    (naturalForm abstracted connatural : Kind → Person → Prop)
    (needsSense : Person → Prop)
    (form : Kind)
    (sources : ∀ f, naturalForm f angel → abstracted f angel ∨ connatural f angel)
    (abstraction : ∀ f, abstracted f angel → needsSense angel)
    (incorporeal : ¬ needsSense angel)
    (given : naturalForm form angel)
    : (connatural form angel ∧ ¬ abstracted form angel) ∧ (∀ f, naturalForm f angel → connatural f angel) := by
  have c := connatural_species_without_sensory_abstraction Person Kind angel naturalForm abstracted connatural needsSense sources abstraction incorporeal
  exact ⟨⟨c _ given,fun h => incorporeal (abstraction _ h)⟩,c⟩

/-- ST I. 55.2, co. The first light and the later works. -/
theorem augustines_intellectual_light_knows_its_own_formation_in_being_formed_while_receiving_knowledge_of_lower_works_in_a_prior_order
    (Kind : Type)
    (light firmament : Kind)
    (knowledgeOrder naturalOrder : Kind → Nat)
    (formation : knowledgeOrder light = naturalOrder light)
    (work : knowledgeOrder firmament < naturalOrder firmament)
    : light ≠ firmament ∧ ¬ (∀ x, knowledgeOrder x < naturalOrder x) ∧ ¬ (∀ x, knowledgeOrder x = naturalOrder x) := by
  refine ⟨?_,?_,?_⟩
  · intro same
    subst firmament
    omega
  · intro general
    have := general light
    omega
  · intro general
    have := general firmament
    omega

/-- ST I. 55.2, ad 1 A common cause of likeness. -/
theorem two_distinct_effects_of_one_exemplar_supply_a_third_origin_for_a_likeness_besides_direct_causation_in_either_direction
    (Kind : Type)
    (source species thing : Kind)
    (gives represents : Kind → Kind → Prop)
    (origin : gives source species ∧ gives source thing)
    (concord : ∀ x y, gives source x → gives source y → represents x y)
    (direct : ¬ gives species thing ∧ ¬ gives thing species)
    : (represents species thing ∧ gives source species ∧ gives source thing) ∧ ¬ (∀ x y, represents x y → gives x y ∨ gives y x) := by
  have r := concord _ _ origin.1 origin.2
  exact ⟨⟨r,origin⟩,fun all => (all _ _ r).elim direct.1 direct.2⟩

/-- ST I. 55.2, ad 1 The Word, the instructed angel and the creature. -/
theorem the_divine_knowledge_preceding_the_work_and_its_disclosure_to_the_intellectual_creature_have_different_bearers
    (Kind : Type)
    (work : Kind)
    (planned divineKnowledge existsBefore disclosed angelicKnowledge : Kind → Prop)
    (chosen : planned work)
    (art : ∀ x, planned x → divineKnowledge x)
    (novelty : ∀ x, planned x → ¬ existsBefore x)
    (gift : disclosed work)
    (reception : ∀ x, divineKnowledge x → disclosed x → angelicKnowledge x)
    : (divineKnowledge work ∧ angelicKnowledge work) ∧ ¬ existsBefore work := by
  have d := Lombard.a_created_thing_is_known_before_its_natural_existence work planned divineKnowledge existsBefore chosen art novelty
  exact ⟨⟨d.1,reception _ d.1 gift⟩,d.2⟩

/-- ST I. 55.2, ad 2 Two answers to the claim about greater light. -/
theorem abstraction_through_the_intermediate_mode_of_an_image_requires_an_imaginative_capacity_and_even_possible_abstraction_does_not_show_its_use
    (Kind : Type)
    (angel : Kind)
    (canAbstract imagines exercises needsForm : Kind → Prop)
    (intermediate : ∀ a, canAbstract a → imagines a)
    (separate : ¬ imagines angel)
    (purpose : ∀ a, exercises a → needsForm a)
    (provided : ¬ needsForm angel)
    : (¬ canAbstract angel ∧ ¬ exercises angel) ∧ (canAbstract angel → ¬ exercises angel) := by
  have no := fun h => provided (purpose _ h)
  exact ⟨⟨fun h => separate (intermediate _ h),no⟩,fun _ => no⟩

/-- ST I. 55.2, ad 3 The purpose left open by equal knowledge. -/
theorem a_change_of_place_for_action_can_leave_the_range_of_known_objects_unchanged
    (Person Kind : Type)
    (angel : Person)
    (early late : Kind)
    (region : Kind → Nat)
    (acts : Person → Kind → Nat)
    (moves : Person → Kind → Kind → Prop)
    (knows : Kind → Nat → Prop)
    (start : acts angel early = region early)
    (finish : acts angel late = region late)
    (places : region early ≠ region late)
    (account : ∀ x u v, acts x u ≠ acts x v → moves x u v)
    (access : ∀ n, knows early n ↔ knows late n)
    : (moves angel early late ∧ early ≠ late) ∧ ¬ (∃ n, knows late n ∧ ¬ knows early n) := by
  have m := a_change_of_the_unique_field_of_application_defines_motion_and_requires_two_distinct_stages Person Kind angel early late region acts moves start finish places account
  refine ⟨m,?_⟩
  rintro ⟨n,k,h⟩
  exact h ((access n).2 k)

end Aquinas.Prima
