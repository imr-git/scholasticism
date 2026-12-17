import Scholasticism.Aquinas.RememberingTheRichMansGoodsAndSeeingTheSameStoneMoreClearly

namespace Aquinas.Prima

/-- ST I. 89.7, arg. 1 Augustine locates the dead. -/
theorem ignorance_of_earthly_affairs_at_a_distant_place_does_not_isolate_distance_as_its_cause
    (Event : Type)
    (told untold : Event)
    (distance : Event → Nat)
    (knows : Event → Prop)
    (same : distance told = distance untold)
    (different : knows told ∧ ¬ knows untold)
    : ¬ (∀ x y, distance x = distance y → (knows x ↔ knows y)) := by
  exact fun uniform => different.2 ((uniform _ _ same).mp different.1)

/-- ST I. 89.7, arg. 2 The demon as a rapid messenger. -/
theorem receiving_early_news_from_a_faster_messenger_can_be_explained_by_earlier_arrival
    (happening firstArrival secondArrival : Nat)
    (completed : happening ≤ firstArrival)
    (speed : firstArrival < secondArrival)
    : (happening ≤ firstArrival ∧ happening < secondArrival) ∧ ¬ (firstArrival < happening) := by omega

/-- ST I. 89.7, arg. 3 The argument from distance in time. -/
theorem a_common_description_as_distant_does_not_transfer_the_unreality_of_a_future_event_to_a_present_distant_one
    (Event : Type)
    (future far : Event)
    (distant actual : Event → Prop)
    (temporal : distant future ∧ ¬ actual future)
    (spatial : distant far ∧ actual far)
    : (∃ x, distant x ∧ actual x) ∧ (∃ x, distant x ∧ ¬ actual x) ∧ future ≠ far := by
  exact ⟨⟨_,spatial⟩,⟨_,temporal⟩,fun eq => temporal.2 (eq.symm ▸ spatial.2)⟩

/-- ST I. 89.7, s. c. Abraham seen from afar. -/
theorem the_rich_mans_seeing_abraham_from_afar_provides_a_counterexample_to_absolute_spatial_exclusion
    (Person : Type)
    (rich abraham : Person)
    (farFrom knownBy : Person → Person → Prop)
    (distance : farFrom abraham rich)
    (narrative : knownBy abraham rich)
    : (∃ a b, farFrom a b ∧ knownBy a b) ∧ ¬ (∀ a b, farFrom a b → ¬ knownBy a b) := by
  exact ⟨⟨_,_,distance,narrative⟩,fun barrier => barrier _ _ distance narrative⟩

/-- ST I. 89.7, co. The two directions of physical interaction. -/
theorem either_direction_of_a_sensory_exchange_requires_an_organ_which_the_separate_state_lacks
    (inward outward sensoryOrgan separation : Prop)
    (receives : inward → sensoryOrgan)
    (projects : outward → sensoryOrgan)
    (loss : separation → ¬ sensoryOrgan)
    (stateCase : separation)
    : ¬ (inward ∨ outward) ∧ ¬ sensoryOrgan := by
  have no := loss stateCase
  exact ⟨fun sides => sides.elim (fun h => no (receives h)) (fun h => no (projects h)),no⟩

/-- ST I. 89.7, co. The nonlocal source of a species. -/
theorem when_one_communicated_form_reaches_both_locations_proximity_is_not_a_necessary_condition_of_knowledge
    (Place Form : Type)
    (near far : Place)
    (lightAt : Place → Form)
    (accessible : Form → Prop)
    (close : Place → Prop)
    (same : lightAt near = lightAt far)
    (received : accessible (lightAt near))
    (remoteness : ¬ close far)
    : accessible (lightAt far) ∧ ¬ (∀ p, accessible (lightAt p) → close p) := by
  have transmitted := local_distance_is_irrelevant_to_the_communicated_species Place Form near far lightAt accessible same received
  exact ⟨transmitted,fun law => remoteness (law _ transmitted)⟩

/-- ST I. 89.7, ad 1 Being there and being uninformed. -/
theorem holding_location_constant_while_the_determining_relation_changes_separates_the_two_explanations
    (Case Place : Type)
    (reported unreported : Case)
    (location : Case → Place)
    (determined knows : Case → Prop)
    (same : location reported = location unreported)
    (ties : determined reported ∧ ¬ determined unreported)
    (givenRule : ∀ c, knows c ↔ determined c)
    : (knows reported ∧ ¬ knows unreported) ∧ ¬ (∀ x y, location x = location y → (knows x ↔ knows y)) := by
  have yes := (givenRule _).mpr ties.1
  have no := fun h => ties.2 ((givenRule _).mp h)
  exact ⟨⟨yes,no⟩,fun law => no ((law _ _ same).mp yes)⟩

/-- ST I. 89.7, ad 2 Augustine’s early assertion and his later alternatives. -/
theorem the_later_argument_for_punishment_in_fire_is_independent_of_whether_demons_have_air_bodies
    (Model : Type)
    (bodily incorporeal : Model)
    (hasAirBody punished : Model → Prop)
    (accounts : hasAirBody bodily ∧ ¬ hasAirBody incorporeal)
    (physical : ∀ m, hasAirBody m → punished m)
    (spiritual : ∀ m, ¬ hasAirBody m → punished m)
    : (punished bodily ∧ punished incorporeal) ∧ ¬ (∀ m, punished m → hasAirBody m) ∧ bodily ≠ incorporeal := by
  have soul := spiritual _ accounts.2
  exact ⟨⟨physical _ accounts.1,soul⟩,fun all => accounts.2 (all _ soul),fun eq => accounts.2 (eq ▸ accounts.1)⟩

/-- ST I. 89.7, ad 2 The scope of Augustine’s own reconsideration. -/
theorem observing_a_report_of_a_hidden_thought_does_not_identify_its_sensory_or_spiritual_mechanism
    (Account : Type)
    (sensory spiritual : Account)
    (accurate usesSigns : Account → Prop)
    (agreement : accurate sensory ∧ accurate spiritual)
    (alternatives : usesSigns sensory ∧ ¬ usesSigns spiritual)
    : ¬ (∀ m, accurate m → usesSigns m) ∧ ¬ (∀ m, accurate m → ¬ usesSigns m) := by
  exact ⟨fun law => alternatives.2 (law _ agreement.2),fun law => law _ agreement.1 alternatives.1⟩

/-- ST I. 89.7, ad 3 Space and time supply different obstacles. -/
theorem a_present_distant_event_can_meet_the_actuality_condition_that_the_future_event_as_such_fails
    (Event : Type)
    (remote future : Event)
    (actual knownInItself : Event → Prop)
    (present : actual remote)
    (later : ¬ actual future)
    (required : ∀ e, knownInItself e → actual e)
    : ¬ knownInItself future ∧ actual remote ∧ remote ≠ future := by
  exact ⟨fun h => later (required _ h),present,fun eq => later (eq ▸ present)⟩

end Aquinas.Prima
