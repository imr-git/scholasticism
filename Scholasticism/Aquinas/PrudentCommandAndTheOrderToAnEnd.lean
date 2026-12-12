import Scholasticism.Aquinas.PriorGiftsAndTheRootOfADebt

namespace Aquinas.Prima

/-- ST I. 22.1, arg. 1 Cicero’s division of prudence. -/
theorem ciceros_classification_of_foresight_excludes_divine_providence_only_if_prudence_requires_inquiry_from_doubt
    (Kind : Type)
    (god : Kind)
    (provident prudent inquires doubts : Kind → Prop)
    (division : ∀ a, provident a → prudent a)
    (deliberation : ∀ a, prudent a → inquires a)
    (inquiry : ∀ a, inquires a → doubts a)
    (certainty : ¬ doubts god)
    : ¬ provident god := fun h => certainty (inquiry _ (deliberation _ (division _ h)))

/-- ST I. 22.1, arg. 2 Can an eternal providence concern temporal things?. -/
theorem an_eternal_plan_would_be_excluded_only_if_it_shared_the_duration_of_what_is_cared_for
    (Kind : Type)
    (creature plan : Kind)
    (governs : Kind → Kind → Prop)
    (eternal inGod : Kind → Prop)
    (care : governs plan creature)
    (temporal : ¬ eternal creature)
    (transfer : ∀ p c, governs p c → eternal p → eternal c)
    (divine : ∀ p, inGod p → eternal p)
    : ¬ inGod plan := fun h => temporal (transfer _ _ care (divine _ h))

/-- ST I. 22.1, arg. 3 The objection from two faculties. -/
theorem attributing_intention_and_understanding_to_one_plan_requires_composition_only_if_each_accounts_for_a_distinct_part
    (Kind : Type)
    (plan : Kind)
    (requiresIntellect requiresWill composite divine : Kind → Prop)
    (features : requiresIntellect plan ∧ requiresWill plan)
    (addition : ∀ p, requiresIntellect p → requiresWill p → composite p)
    (simple : ∀ p, divine p → ¬ composite p)
    : ¬ divine plan := fun h => simple _ h (addition _ features.1 features.2)

/-- ST I. 22.1, s. c. The ship and the path through the sea. -/
theorem wisdoms_voyage_supplies_a_case_of_government_by_providence_with_no_claim_about_human_technical_mastery
    (Kind : Type)
    (voyage : Kind)
    (hasSeaPath governedByProvidence : Kind → Prop)
    (sea : hasSeaPath voyage)
    (reading : ∀ x, hasSeaPath x → governedByProvidence x)
    : ∃ x, hasSeaPath x ∧ governedByProvidence x := ⟨voyage,sea,reading _ sea⟩

/-- ST I. 22.1, co. The order itself is among the goods caused. -/
theorem in_an_intellectual_cause_the_good_order_of_effects_to_their_end_has_a_preexisting_account
    (Person Kind : Type)
    (orderOfEnds : Person)
    (plan : Person → Kind)
    (good created : Person → Prop)
    (presentToMind providentialOrder : Kind → Prop)
    (goodness : good orderOfEnds)
    (creation : ∀ x, good x → created x)
    (art : ∀ x, created x → presentToMind (plan x))
    (endOrder : ∀ m, presentToMind m → m = plan orderOfEnds → providentialOrder m)
    : created orderOfEnds ∧ providentialOrder (plan orderOfEnds) := by
  have h := order_to_an_end_preexists_in_the_divine_intellect Person Kind orderOfEnds plan good created presentToMind goodness creation art
  exact ⟨h.1,endOrder _ h.2 rfl⟩

/-- ST I. 22.1, co. The steward in the household. -/
theorem the_prudent_steward_orders_a_household_to_its_end_without_ordering_the_ultimate_end_to_any_higher_one
    (Kind : Type)
    (household god : Kind)
    (directedTo : Kind → Kind → Prop)
    (ultimate : Kind → Prop)
    (service : directedTo household god)
    (last : ultimate god)
    (terminus : ∀ x y, ultimate x → ¬ directedTo x y)
    : directedTo household god ∧ ¬ (∃ y, directedTo god y) := ⟨service,fun ⟨y,h⟩ => terminus _ _ last h⟩

/-- ST I. 22.1, ad 1 Deliberation, judgment, and command. -/
theorem issuing_a_correct_command_can_realize_prudence_without_the_prior_search_needed_by_an_uncertain_agent
    (Kind : Type)
    (plan : Kind)
    (certain commands investigatesAbIgnorance prudent : Kind → Prop)
    (settled : certain plan ∧ commands plan)
    (rule : ∀ a, certain a → commands a → prudent a)
    (certainty : ∀ a, certain a → ¬ investigatesAbIgnorance a)
    : prudent plan ∧ ¬ investigatesAbIgnorance plan := ⟨rule _ settled.1 settled.2,certainty _ settled.1⟩

/-- ST I. 22.1, ad 2 The distinction between providence and government. -/
theorem a_single_unchanging_plan_can_be_executed_in_time_without_an_earlier_execution
    (Kind : Type)
    (before after : Kind)
    (plan : Kind → Kind)
    (executed : Kind → Prop)
    (stable : plan before = plan after)
    (earlier : ¬ executed before)
    (later : executed after)
    : before ≠ after ∧ ¬ (∀ t u, plan t = plan u → (executed t ↔ executed u)) := ⟨fun e => earlier (e ▸ later),fun uniform => earlier ((uniform _ _ stable).2 later)⟩

/-- ST I. 22.1, ad 3 The end intended and the means commanded. -/
theorem a_plan_can_presuppose_the_willing_of_its_end_without_adding_a_second_intrinsic_component
    (Kind : Type)
    (intellect will goal : Kind)
    (ordersMeans willsEnd : Kind → Kind → Prop)
    (identity : intellect = will)
    (order : ordersMeans intellect goal)
    (presupposition : ∀ a e, ordersMeans a e → willsEnd will e)
    : ordersMeans intellect goal ∧ willsEnd intellect goal ∧ ¬ (intellect ≠ will) := ⟨order,identity.symm ▸ (presupposition _ _ order),fun n => n identity⟩

end Aquinas.Prima
