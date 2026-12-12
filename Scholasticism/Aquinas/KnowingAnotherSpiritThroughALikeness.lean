import Scholasticism.Aquinas.SelfKnowledgeAndTheOrderOfItsDivineSource

namespace Aquinas.Prima

/-- ST I. 56.2, arg. 1 The argument from a coloured pupil. -/
theorem the_coloured_pupil_analogy_depends_on_treating_a_determinate_intellectual_nature_as_an_obstructing_sensible_quality
    (Kind : Type)
    (own other : Kind)
    (intrinsic knowable : Kind → Prop)
    (determinate : intrinsic own)
    (difference : own ≠ other)
    (interference : ∀ x y, intrinsic x → x ≠ y → ¬ knowable y)
    : ¬ knowable other ∧ ¬ (∀ x, knowable x) := by
  have n := interference _ _ determinate difference
  exact ⟨n,fun all => n (all other)⟩

/-- ST I. 56.2, arg. 2 Knowing what is higher or lower. -/
theorem the_causal_reading_would_exclude_knowledge_of_another_angel_only_if_direct_causation_exhausted_its_grounds
    (Person : Type)
    (first second : Person)
    (causes knows : Person → Person → Prop)
    (independent : ¬ causes first second ∧ ¬ causes second first)
    (exhaustive : ∀ x y, knows x y → causes x y ∨ causes y x)
    : ¬ knows first second ∧ ¬ knows second first := by
  exact ⟨fun k => (exhaustive _ _ k).elim independent.1 independent.2,fun k => (exhaustive _ _ k).elim independent.2 independent.1⟩

/-- ST I. 56.2, arg. 3 The first of three possible media. -/
theorem a_generic_likeness_in_the_knowers_essence_cannot_disclose_two_different_specific_natures_without_a_further_distinction
    (Person Kind : Type)
    (first second : Person)
    (generic specific : Person → Kind)
    (likeness : generic first = generic second)
    (distinction : specific first ≠ specific second)
    : ¬ (∃ decode : Kind → Kind, decode (generic first) = specific first ∧ decode (generic second) = specific second) := by
  exact a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each Person Kind first second generic specific likeness distinction

/-- ST I. 56.2, arg. 3 The known essence and its species. -/
theorem equating_an_immaterial_representation_with_its_object_would_collapse_the_third_proposed_medium_into_the_second
    (Kind : Type)
    (likeness substance : Kind)
    (inMind immaterial : Kind → Prop)
    (present : inMind likeness)
    (alone : ¬ inMind substance)
    (spiritual : immaterial likeness ∧ immaterial substance)
    : likeness ≠ substance ∧ ¬ (∀ x y, immaterial x → immaterial y → x = y) := by
  have d := fun e : likeness = substance => alone (e ▸ present)
  exact ⟨d,fun all => d (all _ _ spiritual.1 spiritual.2)⟩

/-- ST I. 56.2, arg. 4 The dilemma for a newly created angel. -/
theorem an_unchanging_original_stock_and_a_prohibition_on_reception_from_below_would_jointly_exclude_knowledge_of_a_new_inferior
    (Person : Type)
    (futureLower : Person)
    (inOriginal receivedFrom knownByHigher : Person → Prop)
    (newcomer : ¬ inOriginal futureLower)
    (ordering : ¬ receivedFrom futureLower)
    (division : ∀ x, knownByHigher x → inOriginal x ∨ receivedFrom x)
    : ¬ knownByHigher futureLower ∧ ¬ (∀ x, knownByHigher x) := by
  have n := fun k => (division _ k).elim newcomer ordering
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 56.2, s. c. Applying the contrary’s proposition. -/
theorem the_unrestricted_knowledge_reading_includes_another_angel_once_its_incorruptibility_is_established
    (Person : Type)
    (a b : Person)
    (intelligence incorruptible : Person → Prop)
    (knows : Person → Person → Prop)
    (both : intelligence a ∧ intelligence b)
    (endures : ∀ x, intelligence x → incorruptible x)
    (reading : ∀ x y, intelligence x → incorruptible y → knows x y)
    : knows a b ∧ knows b a := by
  exact ⟨reading _ _ both.1 (endures _ both.2),reading _ _ both.2 (endures _ both.1)⟩

/-- ST I. 56.2, s. c. The demonstration in the Book of Causes. -/
theorem restricting_the_immediate_products_of_intellection_to_enduring_things_leaves_open_knowledge_of_corruptible_things
    (Kind : Type)
    (passing : Kind)
    (known enduring producedImmediately : Kind → Prop)
    (object : known passing ∧ ¬ enduring passing)
    (restriction : ∀ x, producedImmediately x → enduring x)
    : (known passing ∧ ¬ producedImmediately passing) ∧ ¬ (∀ x, known x → enduring x) ∧ ¬ (∀ x, known x → producedImmediately x) := by
  have n := fun h => object.2 (restriction _ h)
  exact ⟨⟨object.1,n⟩,fun all => object.2 (all _ object.1),fun all => n (all _ object.1)⟩

/-- ST I. 56.2, co. Two effects of the divine exemplar. -/
theorem the_same_divine_plan_can_give_the_other_angel_natural_subsistence_and_its_knower_an_intelligible_likeness
    (Kind : Type)
    (exemplar form other : Kind)
    (gives represents : Kind → Kind → Prop)
    (common : gives exemplar form ∧ gives exemplar other)
    (conformity : ∀ x y, gives exemplar x → gives exemplar y → represents x y)
    (independence : ¬ gives form other ∧ ¬ gives other form)
    : (represents form other ∧ gives exemplar other) ∧ ¬ (gives form other ∨ gives other form) := by
  have k := two_distinct_effects_of_one_exemplar_supply_a_third_origin_for_a_likeness_besides_direct_causation_in_either_direction Kind exemplar form other gives represents common conformity independence
  exact ⟨⟨k.1.1,k.1.2.2⟩,fun h => h.elim independence.1 independence.2⟩

/-- ST I. 56.2, co. The two directions of cognition. -/
theorem two_angels_can_reciprocally_know_one_another_by_impressed_forms_without_substantially_inhabiting_one_another
    (Person Kind : Type)
    (a b : Person)
    (angel : Person → Prop)
    (speciesOf : Person → Kind)
    (impressed represents : Kind → Person → Prop)
    (knows substantiallyIn : Person → Person → Prop)
    (pair : angel a ∧ angel b)
    (gifts : ∀ x y, angel x → angel y → impressed (speciesOf y) x)
    (likeness : ∀ x, angel x → represents (speciesOf x) x)
    (act : ∀ f x y, impressed f x → represents f y → knows x y)
    (separate : ¬ substantiallyIn a b ∧ ¬ substantiallyIn b a)
    : (knows a b ∧ knows b a) ∧ (¬ substantiallyIn a b ∧ ¬ substantiallyIn b a) := by
  have k := fun x y => one_angel_knows_another_through_an_impressed_species Person Kind x y angel speciesOf impressed represents knows gifts likeness act
  exact ⟨⟨k _ _ pair.1 pair.2,k _ _ pair.2 pair.1⟩,separate⟩

/-- ST I. 56.2, ad 1 Difference within an order. -/
theorem different_degrees_of_perfection_within_one_intelligible_order_supply_no_obstruction_of_the_kind_posited_in_the_coloured_pupil
    (Person : Type)
    (higher lower : Person)
    (inOrder affinity blocked : Person → Prop)
    (grade : Person → Nat)
    (family : inOrder higher ∧ inOrder lower)
    (degrees : grade lower < grade higher)
    (relation : ∀ x, inOrder x → affinity x)
    (compatible : ∀ x, affinity x → ¬ blocked x)
    : (¬ blocked higher ∧ ¬ blocked lower) ∧ higher ≠ lower := by
  refine ⟨⟨compatible _ (relation _ family.1),compatible _ (relation _ family.2)⟩,?_⟩
  intro eq
  subst higher
  omega

/-- ST I. 56.2, ad 2 The role played by likeness. -/
theorem a_causal_likeness_explains_one_route_to_knowledge_without_making_direct_causation_necessary_for_another_route
    (Person : Type)
    (a b : Person)
    (likeness knows causes : Person → Person → Prop)
    (representation : likeness a b)
    (cognition : ∀ x y, likeness x y → knows x y)
    (independence : ¬ causes a b ∧ ¬ causes b a)
    : knows a b ∧ ¬ (∀ x y, knows x y → causes x y ∨ causes y x) := by
  have k := cognition _ _ representation
  exact ⟨k,fun all => (all _ _ k).elim independence.1 independence.2⟩

/-- ST I. 56.2, ad 3 The wall and the medium. -/
theorem the_wall_and_the_transmitting_medium_distinguish_having_a_colour_naturally_from_carrying_its_likeness
    (Kind : Type)
    (wall medium : Kind)
    (carries natural : Kind → Prop)
    (surface : carries wall ∧ natural wall)
    (carrier : carries medium ∧ ¬ natural medium)
    : wall ≠ medium ∧ ¬ (∀ x, carries x → natural x) ∧ ¬ (∀ x y, carries x → carries y → (natural x ↔ natural y)) := by
  exact ⟨fun e => carrier.2 (e ▸ surface.2),fun all => carrier.2 (all _ carrier.1),fun all => carrier.2 ((all _ _ surface.1 carrier.1).mp surface.2)⟩

/-- ST I. 56.2, ad 4 Vary the whole plan. -/
theorem an_enlarged_plan_can_require_an_enlarged_foundation_and_an_enlarged_stock_of_representations_from_the_outset
    (Person Kind : Type)
    (original enlarged : Person)
    (added : Kind)
    (planned represented : Person → Kind → Prop)
    (foundation : Person → Nat)
    (newDesign : ¬ planned original added ∧ planned enlarged added)
    (provision : ∀ d x, represented d x ↔ planned d x)
    (architect : foundation original < foundation enlarged)
    : (¬ represented original added ∧ represented enlarged added) ∧ original ≠ enlarged ∧ foundation original < foundation enlarged := by
  have n := fun h => newDesign.1 ((provision _ _).mp h)
  exact ⟨⟨n,(provision _ _).mpr newDesign.2⟩,fun e => newDesign.1 (e.symm ▸ newDesign.2),architect⟩

end Aquinas.Prima
