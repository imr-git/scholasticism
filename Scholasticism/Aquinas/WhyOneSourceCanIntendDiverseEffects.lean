import Scholasticism.Aquinas.ThreeReadingsOfTheBeginningOfCreation

namespace Aquinas.Prima

/-- ST I. 47.1, arg. 1 The restriction to a single natural effect. -/
theorem a_natural_rule_assigning_only_one_effect_to_one_agent_excludes_any_second_effect_of_that_agent
    (Person Kind : Type)
    (god : Person)
    (first second : Kind)
    (singleAgent : Person → Prop)
    (made : Person → Kind → Prop)
    (unity : singleAgent god)
    (natural : ∀ g x y, singleAgent g → made g x → made g y → x = y)
    (different : first ≠ second)
    : ¬ (made god first ∧ made god second) := fun h => different (natural _ _ _ unity h.1 h.2)

/-- ST I. 47.1, arg. 2 Does an exemplar count its copies. -/
theorem likeness_to_one_exemplar_yields_one_effect_only_if_the_model_individuates_its_copies
    (Person Kind : Type)
    (first second : Kind)
    (model : Person)
    (exemplarOf : Kind → Person)
    (same : exemplarOf first = model ∧ exemplarOf second = model)
    (distinct : first ≠ second)
    : exemplarOf first = exemplarOf second ∧ ¬ (∀ x y, exemplarOf x = exemplarOf y → x = y) := by
  have e := same.1.trans same.2.symm
  exact ⟨e,fun rule => distinct (rule _ _ e)⟩

/-- ST I. 47.1, arg. 3 The inference from a common end. -/
theorem being_directed_to_the_same_end_excludes_diverse_means_only_where_that_end_uniquely_fixes_its_means
    (Kind : Type)
    (first second goodness : Kind)
    (toward : Kind → Kind → Prop)
    (goal : toward first goodness ∧ toward second goodness)
    (uniqueMeans : ∀ x y e, toward x e → toward y e → x = y)
    : first = second ∧ ¬ (first ≠ second) := by
  have e := uniqueMeans _ _ _ goal.1 goal.2
  exact ⟨e,fun h => h e⟩

/-- ST I. 47.1, s. c. Two acts of separation in Genesis. -/
theorem the_separations_of_light_and_waters_in_genesis_give_two_witnesses_to_divine_distinction
    (Kind : Type)
    (light dark upper lower : Kind)
    (separates : Kind → Kind → Prop)
    (genesis : separates light dark ∧ separates upper lower)
    (division : ∀ x, ¬ separates x x)
    : (light ≠ dark ∧ upper ≠ lower) ∧ (∃ x y, separates x y ∧ x ≠ y) := by
  have one : light ≠ dark := fun e => division dark (e ▸ genesis.1)
  have two : upper ≠ lower := fun e => division lower (e ▸ genesis.2)
  exact ⟨⟨one,two⟩,light,dark,genesis.1,one⟩

/-- ST I. 47.1, co. What a separation of preexisting constituents explains. -/
theorem an_explanation_of_order_by_separation_can_presuppose_the_same_material_that_universal_creation_explains
    (Person Kind : Type)
    (work : Person)
    (mixture : Kind)
    (constitutes : Kind → Person → Prop)
    (contributes fromFirst isUsedInSeparation : Kind → Prop)
    (material : constitutes mixture work)
    (link : ∀ f x, constitutes f x → contributes f)
    (universal : ∀ f, contributes f → fromFirst f)
    (sorting : isUsedInSeparation mixture)
    : (isUsedInSeparation mixture ∧ fromFirst mixture) ∧ ¬ (∀ f, isUsedInSeparation f → ¬ fromFirst f) := by
  have comes := prime_matter_depends_on_the_cause_of_being Person Kind work mixture constitutes contributes fromFirst material link universal
  exact ⟨⟨sorting,comes⟩,fun rule => rule _ sorting comes⟩

/-- ST I. 47.1, co. The direction of explanation from form to matter. -/
theorem the_forms_the_materials_must_receive_can_require_different_material_dispositions
    (Kind Person : Type)
    (first second : Person)
    (material : Person → Kind)
    (suitable : Person → Kind → Prop)
    (apt : suitable first (material first) ∧ suitable second (material second))
    (opposed : ∀ m, suitable first m → ¬ suitable second m)
    : material first ≠ material second ∧ ¬ (∃ m, suitable first m ∧ suitable second m) := by
  constructor
  · intro e
    exact opposed _ (e ▸ apt.1) apt.2
  · rintro ⟨m,p,q⟩
    exact opposed m p q

/-- ST I. 47.1, co. The three effects attributed to the first intelligence. -/
theorem avicennas_three_respects_specify_a_secondary_distribution_which_the_creation_premise_excludes_for_incorruptible_effects
    (Kind Person : Type)
    (towardFirst towardSelf asPossible : Kind)
    (lowerMind celestialSoul celestialBody secondary god : Person)
    (issuesIn : Kind → Person)
    (incorruptible : Person → Prop)
    (produces creates : Person → Person → Prop)
    (account : (issuesIn towardFirst = lowerMind ∧ issuesIn towardSelf = celestialSoul) ∧ issuesIn asPossible = celestialBody)
    (distinctions : (lowerMind ≠ celestialSoul ∧ lowerMind ≠ celestialBody) ∧ celestialSoul ≠ celestialBody)
    (nature : incorruptible lowerMind)
    (origin : ∀ a x, produces a x → incorruptible x → creates a x)
    (exclusive : ∀ a x, creates a x → a = god)
    (other : secondary ≠ god)
    : ((towardFirst ≠ towardSelf ∧ towardFirst ≠ asPossible) ∧ towardSelf ≠ asPossible) ∧ ¬ produces secondary lowerMind := by
  have respects := avicennas_distinct_respects_of_intellection_explain_how_one_first_intelligence_can_be_assigned_three_effects Kind Person towardFirst towardSelf asPossible lowerMind celestialSoul celestialBody issuesIn account distinctions
  exact ⟨respects,fun h => other (exclusive _ _ (origin _ _ h nature))⟩

/-- ST I. 47.1, co. The intention for the whole order. -/
theorem concurrence_without_an_intention_for_the_complete_order_would_make_that_order_incidental
    (Person Kind : Type)
    (god : Person)
    (whole : Kind)
    (concurs incidental : Kind → Prop)
    (intends : Person → Kind → Prop)
    (joint : concurs whole)
    (coordination : ∀ w, concurs w → (¬ (∃ a, intends a w)) → incidental w)
    (fitting : ¬ incidental whole)
    (first : ∀ a, intends a whole → a = god)
    : intends god whole ∧ ¬ (∀ a, ¬ intends a whole) := by
  classical
  have existence : ∃ a, intends a whole := Classical.byContradiction (fun h => fitting (coordination _ joint h))
  obtain ⟨a,h⟩ := existence
  exact ⟨first _ h ▸ h,fun none => none _ h⟩

/-- ST I. 47.1, co. The good made visible across a plurality. -/
theorem each_created_representative_can_receive_a_complement_within_the_communicated_good_of_the_whole
    (Person Kind : Type)
    (chosen : Person)
    (creature : Person → Prop)
    (manifests : Person → Kind → Prop)
    (due : Kind → Prop)
    (member : creature chosen)
    (part : ∀ x, creature x → (∃ f, due f ∧ ¬ manifests x f))
    (whole : ∀ f, due f → (∃ y, creature y ∧ manifests y f))
    : (∃ y f, creature y ∧ y ≠ chosen ∧ manifests y f ∧ ¬ manifests chosen f) ∧ ¬ (∀ z, creature z → z = chosen) := by
  have witness := complementary_creatures_and_diverse_perfections Person Kind creature manifests due part whole chosen member
  obtain ⟨y,f,p,d,m,n⟩ := witness
  exact ⟨⟨y,f,p,d,m,n⟩,fun solitary => d (solitary _ p)⟩

/-- ST I. 47.1, ad 1 Voluntary production through understood forms. -/
theorem one_voluntary_agent_can_actualize_more_than_one_form_conceived_by_that_agent
    (Person Kind : Type)
    (agent : Person)
    (one two : Kind)
    (understands chooses makes : Person → Kind → Prop)
    (objects : understands agent one ∧ understands agent two)
    (decisions : chooses agent one ∧ chooses agent two)
    (execution : ∀ a x, understands a x → chooses a x → makes a x)
    (different : one ≠ two)
    : (makes agent one ∧ makes agent two) ∧ ¬ (∀ x y, makes agent x → makes agent y → x = y) := by
  have p := execution _ _ objects.1 decisions.1
  have q := execution _ _ objects.2 decisions.2
  exact ⟨⟨p,q⟩,fun rule => different (rule _ _ p q)⟩

/-- ST I. 47.1, ad 2 One perfect Image and several imperfect imitations. -/
theorem diverse_intelligible_exemplars_are_compatible_with_the_one_divine_essence_as_their_common_principle
    (Person Kind : Type)
    (first second : Person)
    (mode means : Person → Kind)
    (ideaOf : Kind → Person → Prop)
    (difference : mode first ≠ mode second)
    (exemplar : ∀ x, ideaOf (mode x) x)
    (common : means first = means second)
    : (means first = means second ∧ (∃ f g, f ≠ g ∧ ideaOf f first ∧ ideaOf g second)) ∧ first ≠ second := by
  have ideas := one_essence_can_be_considered_under_several_creaturely_modes_of_imitation Person Kind first second mode ideaOf means difference exemplar common
  exact ⟨ideas,fun e => difference (congrArg mode e)⟩

/-- ST I. 47.1, ad 3 An adequate means and several partial means. -/
theorem a_single_inadequate_means_cannot_supply_every_perfection_required_of_the_created_order
    (Person Kind : Type)
    (sole : Person)
    (available : Person → Prop)
    (gives : Person → Kind → Prop)
    (due : Kind → Prop)
    (omission : ∃ f, due f ∧ ¬ gives sole f)
    (fulfilment : ∀ f, due f → (∃ m, available m ∧ gives m f))
    : ∃ m f, available m ∧ m ≠ sole ∧ gives m f ∧ ¬ gives sole f := by
  obtain ⟨f,h,no⟩ := omission
  obtain ⟨m,availableM,yes⟩ := fulfilment f h
  exact ⟨m,f,availableM,fun e => no (e ▸ yes),yes,no⟩

end Aquinas.Prima
