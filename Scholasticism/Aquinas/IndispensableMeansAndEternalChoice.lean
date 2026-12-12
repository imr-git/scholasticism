import Scholasticism.Aquinas.RestInTheGoodAndItsCommunication

namespace Aquinas.Prima

/-- ST I. 19.3, arg. 1 Always in this order and in every possible order. -/
theorem the_inference_from_eternal_willing_to_absolute_necessity_requires_a_change_of_quantifier
    (Person Kind : Type)
    (here : Person)
    (now : Kind)
    (wills : Person → Kind → Prop)
    (eternity : ∀ t, wills here t)
    (transfer : (∀ t, wills here t) → (∀ w t, wills w t))
    : ∀ w, wills w now := fun w => transfer eternity w now

/-- ST I. 19.3, arg. 2 The scope of willing for an end. -/
theorem necessity_of_the_end_transfers_to_a_means_only_if_the_means_cannot_be_missing_when_the_end_is_willed
    (Kind : Type)
    (willsGoodness willsEffect : Kind → Prop)
    (necessaryEnd : ∀ w, willsGoodness w)
    (indispensable : ∀ w, willsGoodness w → willsEffect w)
    : ∀ w, willsEffect w := fun w => indispensable _ (necessaryEnd _)

/-- ST I. 19.3, arg. 3 Natural and contrary to nature. -/
theorem excluding_what_is_contrary_to_nature_yields_necessity_only_if_every_noncontrary_act_is_naturally_determined
    (Kind : Type)
    (work : Kind)
    (contrary naturallyDetermined necessary : Kind → Prop)
    (accord : ¬ contrary work)
    (exhausts : ∀ x, ¬ contrary x → naturallyDetermined x)
    (necessity : ∀ x, naturallyDetermined x → necessary x)
    : necessary work := necessity _ (exhausts _ accord)

/-- ST I. 19.3, arg. 4 Possibility of the opposite. -/
theorem different_available_choices_imply_a_defect_only_if_every_agent_with_alternatives_is_mutable_and_imperfect
    (Kind : Type)
    (actual alternative : Kind)
    (wills : Kind → Prop)
    (deficient : Prop)
    (present : wills actual)
    (absent : ¬ wills alternative)
    (objection : (∃ x y, x ≠ y ∧ wills x ∧ ¬ wills y) → deficient)
    : deficient := objection ⟨actual,alternative,fun h => absent (h ▸ present),present,absent⟩

/-- ST I. 19.3, arg. 5 What needs to be determined by another?. -/
theorem an_external_determiner_would_be_prior_if_all_open_choices_resulted_from_intrinsic_indetermination
    (Kind : Type)
    (god : Kind)
    (externallyDetermined intrinsicallyOpen : Kind → Prop)
    (priorTo : Kind → Kind → Prop)
    (undetermined : intrinsicallyOpen god)
    (determination : ∀ x, intrinsicallyOpen x → externallyDetermined x)
    (priority : ∀ x, externallyDetermined x → (∃ y, priorTo y x))
    : ∃ y, priorTo y god := priority _ (determination _ undetermined)

/-- ST I. 19.3, arg. 6 Knowledge, willing and the single essence. -/
theorem identity_with_one_essence_does_not_by_itself_select_the_comparison_to_object_relations
    (Kind : Type)
    (knowledge volition essence object : Kind)
    (necessaryRelation : Kind → Kind → Prop)
    (identity : knowledge = essence ∧ volition = essence)
    (epistemic : necessaryRelation knowledge object)
    : necessaryRelation volition object := (identity.1.trans identity.2.symm) ▸ epistemic

/-- ST I. 19.3, s. c. Counsel of the will in Ephesians. -/
theorem ephesians_provides_a_willed_work_under_counsel_once_aquinas_interprets_counsel_as_excluding_compulsion_to_this_work
    (Kind : Type)
    (inheritance : Kind)
    (doneByCounsel willed absolutelyNecessary : Kind → Prop)
    (paul : doneByCounsel inheritance)
    (interpretation : ∀ x, doneByCounsel x → willed x ∧ ¬ absolutelyNecessary x)
    : ¬ (∀ x, willed x → absolutelyNecessary x) := by
  have h := interpretation _ paul
  exact fun universal => h.2 (universal _ h.1)

/-- ST I. 19.3, co. An arithmetical example of absolute necessity. -/
theorem every_natural_number_is_even_or_odd_and_no_number_has_both_remainders
    (n : Nat)
    : (n % 2 = 0 ∨ n % 2 = 1) ∧ ¬ (n % 2 = 0 ∧ n % 2 = 1) := by omega

/-- ST I. 19.3, co. Food for life and a horse for a journey. -/
theorem the_needs_of_an_end_select_indispensable_means_but_a_journey_on_foot_excludes_a_necessary_horse
    (Kind : Type)
    (footJourney : Kind)
    (preservesLife usesFood crossesSea usesShip travels usesHorse : Kind → Prop)
    (nutrition : ∀ w, preservesLife w → usesFood w)
    (crossing : ∀ w, crossesSea w → usesShip w)
    (pedestrian : travels footJourney ∧ ¬ usesHorse footJourney)
    : (∀ w, preservesLife w ∧ crossesSea w → usesFood w ∧ usesShip w) ∧ ¬ (∀ w, travels w → usesHorse w) := ⟨fun w h => ⟨nutrition _ h.1,crossing _ h.2⟩,fun h => pedestrian.2 (h _ pedestrian.1)⟩

/-- ST I. 19.3, co. Necessity upon supposition. -/
theorem given_an_immutable_choice_a_work_remains_willed_throughout_its_order_even_if_another_order_omits_it
    (Person Kind : Type)
    (actual alternative : Person)
    (now : Kind)
    (wills : Person → Kind → Prop)
    (choice : wills actual now)
    (permanence : ∀ w t v, wills w t → wills w v)
    (omit : ¬ wills alternative now)
    : (∀ t, wills actual t) ∧ ¬ (∀ w, wills w now) := necessary_upon_supposition_and_absolute_necessity Person Kind actual alternative now wills choice permanence omit

/-- ST I. 19.3, ad 1 Lombard on an eternal alternative. -/
theorem two_eternal_dispositions_can_differ_without_either_history_containing_a_new_act_of_willing
    (Person Kind : Type)
    (actual alternative : Person)
    (wills : Person → Kind → Prop)
    (omission : ∀ t, ¬ wills actual t)
    (eternity : ∀ t, wills alternative t)
    : (∀ t, wills alternative t ∧ ¬ wills actual t) ∧ ¬ (∃ t v, ¬ wills alternative t ∧ wills alternative v) := Lombard.a_different_eternal_willing_in_an_alternative_order_need_not_be_a_new_willing_within_that_order actual alternative wills omission eternity

/-- ST I. 19.3, ad 2 A counterexample to the transfer from end to effect. -/
theorem necessary_divine_goodness_does_not_force_a_particular_effect_that_can_be_absent_without_loss_of_perfection
    (Kind : Type)
    (alternative : Kind)
    (goodnessPerfect willsGoodness willsEffect : Kind → Prop)
    (principal : ∀ w, goodnessPerfect w → willsGoodness w)
    (sufficient : goodnessPerfect alternative ∧ ¬ willsEffect alternative)
    : ¬ (∀ w, willsGoodness w → willsEffect w) := fun h => sufficient.2 (h _ (principal _ sufficient.1))

/-- ST I. 19.3, ad 3 A voluntary object and the nature of the will. -/
theorem a_voluntary_choice_can_agree_with_nature_without_being_divinely_willed_by_natural_necessity
    (Kind : Type)
    (work : Kind)
    (contrary necessary voluntary : Kind → Prop)
    (decision : voluntary work)
    (character : ∀ x, voluntary x → ¬ necessary x ∧ ¬ contrary x)
    : ¬ (∀ x, necessary x ∨ contrary x) := by
  have h := character _ decision
  intro division
  exact (division work).elim h.1 h.2

/-- ST I. 19.3, ad 4 The illustration of the sun. -/
theorem a_power_may_remain_constant_while_a_contingent_effect_fails_under_different_conditions
    (Kind : Type)
    (first second : Kind)
    (powerPresent effectOccurs : Kind → Prop)
    (constant : powerPresent first ∧ powerPresent second)
    (different : effectOccurs first ∧ ¬ effectOccurs second)
    : ¬ (∀ w, powerPresent w → effectOccurs w) ∧ ¬ (∀ w, ¬ effectOccurs w → ¬ powerPresent w) := ⟨fun h => different.2 (h _ constant.2),fun h => h _ different.2 constant.2⟩

/-- ST I. 19.3, ad 5 The condition on the external determiner. -/
theorem requiring_an_external_determiner_for_an_intrinsically_contingent_cause_leaves_a_self_determining_choice_possible
    (Kind : Type)
    (god : Kind)
    (determinesEffect : Kind → Prop)
    (directsFromOutside : Kind → Kind → Prop)
    (operation : determinesEffect god)
    (first : ∀ p, ¬ directsFromOutside p god)
    : ¬ (∀ x, determinesEffect x → (∃ p, directsFromOutside p x)) := by
  intro all
  obtain ⟨p,h⟩ := all _ operation
  exact first p h

/-- ST I. 19.3, ad 6 The modal profiles of knowing and willing. -/
theorem the_exemplar_can_be_present_to_knowledge_in_every_order_while_a_corresponding_product_is_absent_in_one
    (Kind : Type)
    (alternative : Kind)
    (exemplarKnown willedInNature produced : Kind → Prop)
    (intellect : ∀ w, exemplarKnown w)
    (efficacy : ∀ w, willedInNature w → produced w)
    (omitted : ¬ produced alternative)
    : (∀ w, exemplarKnown w) ∧ ¬ (∀ w, willedInNature w) ∧ ¬ (∀ w, exemplarKnown w → willedInNature w) := ⟨intellect,fun h => omitted (efficacy _ (h _)),fun h => omitted (efficacy _ (h _ (intellect _)))⟩

end Aquinas.Prima
