import Scholasticism.Lombard.RelationsAndKnowledge
import Scholasticism.Aquinas.RelativeOppositionAndUndividedEssence

namespace Aquinas.Prima

/-- ST I. 28.4, arg. 1 Two proposed further relations. -/
theorem adding_an_agent_object_relation_outside_the_four_would_refute_the_claim_of_exhaustion
    (Kind : Type)
    (knowing willing : Kind)
    (amongFour realRelation : Kind → Prop)
    (externalPair : ¬ amongFour knowing ∧ ¬ amongFour willing)
    (reality : realRelation knowing ∨ realRelation willing)
    : (∃ r, realRelation r ∧ ¬ amongFour r) ∧ ¬ (∀ r, realRelation r → amongFour r) := by
  have e : ∃ r, realRelation r ∧ ¬ amongFour r := reality.elim (fun h => ⟨knowing,h,externalPair.1⟩) (fun h => ⟨willing,h,externalPair.2⟩)
  exact ⟨e,fun f => e.elim (fun r h => h.2 (f _ h.1))⟩

/-- ST I. 28.4, arg. 2 What an unbounded intellectual comparison would prove. -/
theorem an_injective_assignment_of_real_relations_to_levels_of_reflection_would_give_a_new_relation_beyond_each_level
    (Kind : Type)
    (atLevel : Nat → Kind)
    (realRelation : Kind → Prop)
    (reality : ∀ n, realRelation (atLevel n))
    (distinct : ∀ n m, atLevel n = atLevel m → n = m)
    : ∀ n, realRelation (atLevel (n+1)) ∧ (∀ m, m ≤ n → atLevel (n+1) ≠ atLevel m) := by
  intro n
  refine ⟨reality _,?_⟩
  intro m prev e
  have h := distinct _ _ e
  omega

/-- ST I. 28.4, arg. 3 The plurality of eternal ideas. -/
theorem distinct_ideas_yield_distinct_eternal_real_relations_only_if_each_intelligible_content_is_so_instantiated
    (Person Kind : Type)
    (x y : Person)
    (mode means : Person → Kind)
    (ideaOf : Kind → Person → Prop)
    (realRelation : Kind → Prop)
    (different : mode x ≠ mode y)
    (exemplars : ∀ p, ideaOf (mode p) p)
    (essence : means x = means y)
    (transfer : ∀ f p, ideaOf f p → realRelation f)
    : means x = means y ∧ (∃ f g, f ≠ g ∧ realRelation f ∧ realRelation g) := by
  have h := one_essence_can_be_considered_under_several_creaturely_modes_of_imitation Person Kind x y mode ideaOf means different exemplars essence
  obtain ⟨f,g,n,i,j⟩ := h.2
  exact ⟨h.1,⟨f,g,n,transfer _ _ i,transfer _ _ j⟩⟩

/-- ST I. 28.4, arg. 4 Three eternal descriptions. -/
theorem the_eternity_of_equality_similarity_and_identity_adds_to_the_four_only_under_a_reality_criterion
    (Kind : Type)
    (equality similarity identityTerm : Kind)
    (eternal occursInFour realRelation : Kind → Prop)
    (descriptions : eternal equality ∧ eternal similarity ∧ eternal identityTerm)
    (fresh : ¬ occursInFour equality)
    (criterion : ∀ r, eternal r → realRelation r)
    : (realRelation equality ∧ realRelation similarity ∧ realRelation identityTerm) ∧ ¬ (∀ r, realRelation r → occursInFour r) := ⟨⟨criterion _ descriptions.1,criterion _ descriptions.2.1,criterion _ descriptions.2.2⟩,fun r => fresh (r _ (criterion _ descriptions.1))⟩

/-- ST I. 28.4, s. c. The contrary objection argues for fewer relations. -/
theorem one_undirected_road_would_collapse_its_directions_under_an_injective_map_from_directions_to_roads
    (Kind : Type)
    (outwards returnwards : Kind)
    (road : Kind → Kind)
    (common : road outwards = road returnwards)
    (determined : ∀ x y, road x = road y → x = y)
    : outwards = returnwards ∧ ¬ (outwards ≠ returnwards) := by
  have e := determined _ _ common
  exact ⟨e,fun n => n e⟩

/-- ST I. 28.4, co. Filtering the proposed grounds. -/
theorem removing_quantity_and_external_production_leaves_immanent_origin_as_the_ground_of_divine_real_relations
    (Kind : Type)
    (realRelation numerical outward inward : Kind → Prop)
    (grounds : ∀ r, realRelation r → numerical r ∨ outward r ∨ inward r)
    (immaterial : ∀ r, realRelation r → ¬ numerical r)
    (externalEffect : ∀ r, outward r → ¬ realRelation r)
    : ∀ r, realRelation r → inward r := by
  intro r h
  rcases grounds r h with a|b|c
  · exact (immaterial r h a).elim
  · exact (externalEffect r b h).elim
  · exact c

/-- ST I. 28.4, co. Applying the earlier count of processions. -/
theorem a_real_relation_grounded_in_an_immanent_procession_can_have_only_the_verbal_or_volitional_origin
    (Kind : Type)
    (word love : Kind)
    (grounding : Kind → Kind)
    (realRelation procession knows wills senses receives : Kind → Prop)
    (classification : ∀ p, procession p → knows p ∨ wills p ∨ senses p)
    (passivity : ∀ p, senses p → receives p)
    (purity : ∀ p, procession p → ¬ receives p)
    (verbal : ∀ p, knows p → p = word)
    (voluntary : ∀ p, wills p → p = love)
    (difference : word ≠ love)
    (actual : procession word ∧ procession love)
    (ground : ∀ r, realRelation r → procession (grounding r))
    : word ≠ love ∧ (∀ r, realRelation r → grounding r = word ∨ grounding r = love) := by
  have h := sensation_requires_exterior_reception_and_therefore_cannot_add_a_third_divine_immanent_operation Kind word love procession knows wills senses receives classification passivity purity verbal voluntary difference actual
  exact ⟨h.1.2.2,fun r hr => h.2 _ (ground _ hr)⟩

/-- ST I. 28.4, co. Two directions for each of the two origins. -/
theorem the_four_relational_names_exhaust_the_grounded_directions_and_each_names_a_real_relation
    (Kind : Type)
    (atSide : Bool → Bool → Kind)
    (realRelation : Kind → Prop)
    (fatherhood sonship spiration procession : Kind)
    (actual : ∀ p s, realRelation (atSide p s))
    (complete : ∀ r, realRelation r → (∃ p s, r = atSide p s))
    (injective : ∀ p s q t, atSide p s = atSide q t → p = q ∧ s = t)
    (names : fatherhood = atSide false false ∧ sonship = atSide false true ∧ spiration = atSide true false ∧ procession = atSide true true)
    : (∀ r, realRelation r ↔ r = fatherhood ∨ r = sonship ∨ r = spiration ∨ r = procession) ∧ fatherhood ≠ sonship ∧ spiration ≠ procession := by
  have h := four_relations_of_two_two_sided_origins Kind atSide realRelation actual complete injective
  obtain ⟨rfl,rfl,rfl,rfl⟩ := names
  refine ⟨?_,?_,?_⟩
  · intro r
    refine ⟨h.2.2 r,?_⟩
    rintro (rfl|rfl|rfl|rfl) <;> exact h.1 _ _
  · intro e
    have d := ((h.2.1 _ _ _ _).1 e).2
    contradiction
  · intro e
    have d := ((h.2.1 _ _ _ _).1 e).2
    contradiction

/-- ST I. 28.4, ad 1 Knowing a stone and conceiving its word. -/
theorem the_stone_as_object_and_the_word_as_conception_have_different_relations_to_the_intellect
    (Kind : Type)
    (intellect stone concept : Kind)
    (knows produces : Kind → Kind → Prop)
    (object : knows intellect stone)
    (conception : produces intellect concept)
    (externalObject : ¬ produces intellect stone)
    : concept ≠ stone ∧ ¬ (∀ x, knows intellect x → produces intellect x) := ⟨fun e => externalObject (e ▸ conception),fun f => externalObject (f _ object)⟩

/-- ST I. 28.4, ad 2 Thinking about the thought of a stone. -/
theorem distinct_reflexive_contents_need_not_mark_distinct_divine_acts
    (Kind : Type)
    (humanAct divineAct : Nat → Kind)
    (simpleAct : Kind)
    (human : ∀ n, humanAct n ≠ humanAct (n+1))
    (divine : ∀ n, divineAct n = simpleAct)
    : (∀ n, humanAct n ≠ humanAct (n+1) ∧ divineAct n = divineAct (n+1)) ∧ ¬ (∀ i j, divineAct i = divineAct j → i = j) := by
  have eq : ∀ i j, divineAct i = divineAct j := fun i j => (divine i).trans (divine j).symm
  refine ⟨fun n => ⟨human n,eq _ _⟩,?_⟩
  intro h
  have impossible := h 0 1 (eq 0 1)
  contradiction

/-- ST I. 28.4, ad 3 The status of the ideal references. -/
theorem knowing_several_ideal_relations_does_not_make_every_known_relation_a_personal_property
    (Kind : Type)
    (first second : Kind)
    (known solelyCreature personal : Kind → Prop)
    (firstCase : known first ∧ ¬ solelyCreature first ∧ ¬ personal first)
    (secondCase : known second)
    (different : first ≠ second)
    : (∃ a b, a ≠ b ∧ known a ∧ known b) ∧ ¬ (∀ x, known x → solelyCreature x ∨ personal x) := ⟨⟨first,second,different,firstCase.1,secondCase⟩,an_understood_relation_in_god_supplies_the_case_omitted_from_the_dilemma Kind first known solelyCreature personal firstCase⟩

/-- ST I. 28.4, ad 4 Equality and likeness as comparisons. -/
theorem reciprocal_equality_from_the_shared_nature_gives_no_additional_asymmetric_personal_origin
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (equalInPerfection origin : Person → Person → Prop)
    (common : nature father = nature son)
    (equality : ∀ p q, nature p = nature q → equalInPerfection p q)
    (asymmetry : ∀ p q, origin p q → ¬ origin q p)
    : (equalInPerfection son father ∧ equalInPerfection father son) ∧ ¬ (∀ p q, equalInPerfection p q → origin p q) := by
  have h := Lombard.reciprocal_equality_has_one_essential_ground father son nature equalInPerfection common equality
  exact ⟨h,fun r => asymmetry _ _ (r _ _ h.1) (r _ _ h.2)⟩

/-- ST I. 28.4, ad 5 Answer to the contrary objection. -/
theorem reversing_the_departure_city_changes_the_directed_route_while_preserving_the_road
    (Kind : Type)
    (outwards returnwards athens thebes highway : Kind)
    (road start : Kind → Kind)
    (common : road outwards = highway ∧ road returnwards = highway)
    (directions : start outwards = athens ∧ start returnwards = thebes)
    (different : athens ≠ thebes)
    : road outwards = road returnwards ∧ outwards ≠ returnwards ∧ ¬ (∀ a b, road a = road b → a = b) := the_one_motion_in_teaching_and_learning_can_be_considered_from_two_opposed_directions Kind outwards returnwards athens thebes highway road start common directions different

end Aquinas.Prima
