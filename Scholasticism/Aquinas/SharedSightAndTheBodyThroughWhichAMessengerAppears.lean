import Scholasticism.Aquinas.TheBodilyInstrumentAndTheNatureOfItsUser

namespace Aquinas.Prima

/-- ST I. 51.2, arg. 1 For whose benefit is the instrument used. -/
theorem the_objection_from_superfluity_requires_every_purpose_of_assuming_a_body_to_remedy_a_need_of_the_messenger
    (Kind : Type)
    (showing : Kind)
    (chosen purposeful suppliesAgentNeed : Kind → Prop)
    (superiority : ¬ suppliesAgentNeed showing)
    (noWaste : ∀ x, chosen x → purposeful x)
    (restriction : ∀ x, purposeful x → suppliesAgentNeed x)
    : ¬ purposeful showing ∧ ¬ chosen showing := by
  have no := fun p => superiority (restriction _ p)
  exact ⟨no,fun actual => no (noWaste _ actual)⟩

/-- ST I. 51.2, arg. 2 Where the proposed division fails. -/
theorem the_distinction_between_bodies_moved_and_bodies_assumed_excludes_identification_with_motion_alone
    (Kind : Type)
    (ordinary : Kind)
    (moves takes informs : Kind → Prop)
    (caseMoved : moves ordinary)
    (excluded : ¬ takes ordinary)
    (alternatives : ∀ x, takes x → informs x ∨ (∀ y, moves y → takes y))
    (incorporeal : ∀ x, ¬ informs x)
    : ¬ (∀ y, moves y → takes y) ∧ (∀ x, ¬ takes x) := by
  have no : ¬ (∀ y, moves y → takes y) := fun all => excluded (all ordinary caseMoved)
  exact ⟨no,fun x t => (alternatives x t).elim (incorporeal x) no⟩

/-- ST I. 51.2, arg. 3 Disappearance, safe contact and visible shape. -/
theorem the_four_element_objection_excludes_a_candidate_only_when_each_proposed_material_lacks_a_required_feature
    (Kind : Type)
    (earth water fire air quick safe shaped candidate : Kind → Prop)
    (elements : ∀ x, earth x ∨ water x ∨ fire x ∨ air x)
    (terrestrial : ∀ x, earth x ∨ water x → ¬ quick x)
    (flame : ∀ x, fire x → ¬ safe x)
    (atmosphere : ∀ x, air x → ¬ shaped x)
    (required : ∀ x, candidate x → quick x ∧ safe x ∧ shaped x)
    : ¬ (∃ x, candidate x) := by
  rintro ⟨x,h⟩
  obtain ⟨q,s,v⟩ := required x h
  rcases elements x with e | w | f | ar
  · exact terrestrial x (Or.inl e) q
  · exact terrestrial x (Or.inr w) q
  · exact flame x f s
  · exact atmosphere x ar v

/-- ST I. 51.2, s. c. Why Augustine compares the two visits. -/
theorem the_singular_address_of_the_lord_at_mamre_does_not_pick_out_one_visitor_as_christ_when_lot_also_addresses_two_in_the_singular
    (Kind : Type)
    (mamre sodom : Kind)
    (singular onePersonallyChrist : Kind → Prop)
    (visitors : Kind → Nat)
    (abraham : singular mamre ∧ visitors mamre = 3)
    (lot : singular sodom ∧ visitors sodom = 2)
    (angelicPair : ¬ onePersonallyChrist sodom)
    : (visitors mamre ≠ visitors sodom ∧ singular sodom) ∧ ¬ (∀ e, singular e → onePersonallyChrist e) := by
  exact ⟨⟨by omega,lot.1⟩,fun all => angelicPair (all _ lot.1)⟩

/-- ST I. 51.2, s. c. The visible manifestation and the One recognized. -/
theorem the_lord_can_be_manifest_through_the_visitors_without_making_the_visible_shape_the_divine_essence
    (Kind : Type)
    (garment transformed god : Kind)
    (visible mutable : Kind → Prop)
    (cover : visible garment)
    (change : visible transformed)
    (sensible : ∀ x, visible x → mutable x)
    (immutable : ¬ mutable god)
    : (garment ≠ god ∧ transformed ≠ god) ∧ ¬ (∀ x, visible x → x = god) := by
  have h := Lombard.the_immutability_of_divine_essence_distinguishes_it_from_the_visible_form_in_either_angelic_hypothesis garment transformed god visible mutable cover change sensible immutable
  exact ⟨h.1,fun all => h.1.1 (all _ cover)⟩

/-- ST I. 51.2, co. What shared witness excludes. -/
theorem two_distinct_witnesses_to_one_manifestation_exclude_its_being_only_in_the_private_imagination_of_one_observer
    (Person Kind : Type)
    (first second : Person)
    (event : Kind)
    (sees privateTo : Person → Kind → Prop)
    (distinct : first ≠ second)
    (publicWitnesses : sees first event ∧ sees second event)
    (condition : ∀ owner w e, privateTo owner e → sees w e → w = owner)
    : ¬ (∃ owner, privateTo owner event) := by
  rintro ⟨owner,h⟩
  exact distinct ((condition owner first event h publicWitnesses.1).trans (condition owner second event h publicWitnesses.2).symm)

/-- ST I. 51.2, co. Which witnesses Genesis identifies. -/
theorem the_hospitality_narratives_support_a_common_event_without_requiring_an_explicit_sight_report_for_every_member_of_abrahams_household
    (Kind : Type)
    (abraham sarah : Kind)
    (attends explicitlySeen : Kind → Prop)
    (host : attends abraham ∧ explicitlySeen abraham)
    (listener : attends sarah ∧ ¬ explicitlySeen sarah)
    : (abraham ≠ sarah ∧ (∃ x, attends x ∧ explicitlySeen x)) ∧ ¬ (∀ x, attends x → explicitlySeen x) := by
  exact ⟨⟨fun e => listener.2 (e ▸ host.2),⟨abraham,host⟩⟩,fun all => listener.2 (all _ listener.1)⟩

/-- ST I. 51.2, co. The father and son at different stages. -/
theorem tobits_blindness_on_the_first_visit_and_restored_sight_before_raphaels_departure_qualify_seen_by_all
    (Person Kind : Type)
    (father son : Person)
    (arrival departure : Kind)
    (encounters sees : Person → Kind → Prop)
    (early : encounters father arrival ∧ ¬ sees father arrival)
    (youth : sees son arrival)
    (late : sees father departure ∧ sees son departure)
    : (father ≠ son ∧ arrival ≠ departure) ∧ ¬ (∀ x t, encounters x t → sees x t) := by
  exact ⟨⟨fun e => early.2 (e ▸ youth),fun e => early.2 (e ▸ late.1)⟩,fun all => early.2 (all _ _ early.1)⟩

/-- ST I. 51.2, co. The conclusion from the external medium. -/
theorem a_publicly_perceptible_body_of_an_incorporeal_messenger_must_be_assumed_under_the_exhaustive_alternatives
    (Person Kind : Type)
    (visitor : Person)
    (apparition : Kind)
    (publicSight bodily : Kind → Prop)
    (natural assumed : Person → Kind → Prop)
    (evidence : publicSight apparition)
    (vision : ∀ e, publicSight e → bodily e)
    (division : ∀ e, bodily e → natural visitor e ∨ assumed visitor e)
    (separation : ∀ e, ¬ natural visitor e)
    : assumed visitor apparition ∧ ¬ (∀ e, ¬ assumed visitor e) := by
  have actual := a_public_angelic_apparition_requires_an_assumed_body Person Kind visitor apparition publicSight bodily natural assumed evidence vision division separation
  exact ⟨actual,fun all => all _ actual⟩

/-- ST I. 51.2, ad 1 The benefit of familiar intercourse. -/
theorem an_instrument_that_makes_fellowship_intelligible_to_its_recipient_can_have_a_purpose_without_improving_the_messenger
    (Kind : Type)
    (visit : Kind)
    (teachesFellowship purposeful improvesAngel : Kind → Prop)
    (meaning : teachesFellowship visit)
    (benefit : ∀ e, teachesFellowship e → purposeful e)
    (noNeed : ¬ improvesAngel visit)
    : (purposeful visit ∧ ¬ improvesAngel visit) ∧ ¬ (∀ e, purposeful e → improvesAngel e) := by
  have p := benefit _ meaning
  exact ⟨⟨p,noNeed⟩,fun all => noNeed (all _ p)⟩

/-- ST I. 51.2, ad 1 Prefiguration and the incarnation. -/
theorem the_earlier_visible_appearance_can_prefigure_the_words_incarnation_while_the_two_forms_of_assumption_remain_distinct
    (Kind : Type)
    (earlier advent : Kind)
    (prefigures : Kind → Kind → Prop)
    (personal dismissed : Kind → Prop)
    (typeSign : prefigures earlier advent)
    (sign : dismissed earlier)
    (union : personal advent)
    (permanence : ∀ e, personal e → ¬ dismissed e)
    : (prefigures earlier advent ∧ earlier ≠ advent) ∧ ¬ personal earlier := by
  have no := fun p => permanence _ p sign
  exact ⟨⟨typeSign,fun e => no (e ▸ union)⟩,no⟩

/-- ST I. 51.2, ad 2 A sign that presents its mover. -/
theorem a_body_that_represents_its_mover_and_a_body_merely_moved_receive_different_verdicts_about_assumption
    (Kind : Type)
    (ordinary sign : Kind)
    (moved represents assumed : Kind → Prop)
    (merelyMoved : moved ordinary ∧ ¬ represents ordinary)
    (manifestation : moved sign ∧ represents sign)
    (account : ∀ x, assumed x ↔ moved x ∧ represents x)
    : (assumed sign ∧ ¬ assumed ordinary) ∧ ¬ (∀ x, moved x → assumed x) := by
  have no := fun t => merelyMoved.2 ((account _).1 t).2
  exact ⟨⟨(account _).2 manifestation,no⟩,fun all => no (all _ merelyMoved.1)⟩

/-- ST I. 51.2, ad 3 The cloud as counterexample within medieval physics. -/
theorem a_visible_shaped_cloud_refutes_the_claim_that_air_cannot_have_shape_or_colour_in_any_state
    (Kind : Type)
    (rare cloud : Kind)
    (air shaped coloured possibleMedium : Kind → Prop)
    (thin : air rare ∧ ¬ shaped rare)
    (dense : air cloud ∧ shaped cloud ∧ coloured cloud)
    (suitability : ∀ x, air x → shaped x → coloured x → possibleMedium x)
    : (rare ≠ cloud ∧ possibleMedium cloud) ∧ ¬ (∀ x, air x → ¬ shaped x) := by
  exact ⟨⟨fun e => thin.2 (e ▸ dense.2.1),suitability _ dense.1 dense.2.1 dense.2.2⟩,fun all => all _ dense.1 dense.2.1⟩

end Aquinas.Prima
