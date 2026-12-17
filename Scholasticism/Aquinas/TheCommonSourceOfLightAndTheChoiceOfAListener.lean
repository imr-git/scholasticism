import Scholasticism.Aquinas.ThePlaceOfAnActAndTheReachOfItsMeaning

namespace Aquinas.Prima

/-- ST I. 107.5, arg. 1 A second reason why someone may not hear. -/
theorem equal_distance_for_two_listeners_cannot_explain_their_difference_in_hearing_but_does_not_exclude_a_selection_of_one
    (Hearer : Type)
    (chosen other : Hearer)
    (distance : Hearer → Nat)
    (hears : Hearer → Prop)
    (equidistant : distance chosen = distance other)
    (selection : hears chosen ∧ ¬ hears other)
    : (∃ a b, distance a = distance b ∧ hears a ∧ ¬ hears b) ∧ ¬ (∀ a b, distance a = distance b → (hears a ↔ hears b)) := by
  exact ⟨⟨chosen,other,equidistant,selection⟩,fun all => selection.2 ((all _ _ equidistant).mp selection.1)⟩

/-- ST I. 107.5, arg. 2 A common faculty, a particular object. -/
theorem sharing_the_power_to_understand_does_not_supply_the_same_intentionally_addressed_object_to_every_intellect
    (Angel : Type)
    (one other : Angel)
    (capable addressed understands : Angel → Prop)
    (nature : capable one ∧ capable other)
    (selection : addressed one ∧ ¬ addressed other)
    (receives : ∀ a, understands a ↔ capable a ∧ addressed a)
    : (understands one ∧ ¬ understands other) ∧ ¬ (∀ a, capable a → understands a) := by
  have n := fun h => selection.2 ((receives other).mp h).2
  exact ⟨⟨(receives one).mpr ⟨nature.1,selection.1⟩,n⟩,fun all => n (all _ nature.2)⟩

/-- ST I. 107.5, arg. 3 A universal claim about a species. -/
theorem a_rule_of_common_transmission_for_illuminations_does_not_extend_to_every_member_of_the_wider_class_of_speech
    (Act : Type)
    (lesson request : Act)
    (illumination speech common : Act → Prop)
    (givenLesson : illumination lesson)
    (species : ∀ a, illumination a → speech a)
    (broadcast : ∀ a, illumination a → common a)
    (privateCase : speech request ∧ ¬ common request)
    : (∃ a, speech a ∧ common a) ∧ ¬ illumination request ∧ ¬ (∀ a, speech a → common a) := by
  exact ⟨⟨lesson,species _ givenLesson,broadcast _ givenLesson⟩,fun i => privateCase.2 (broadcast _ i),fun all => privateCase.2 (all _ privateCase.1)⟩

/-- ST I. 107.5, s. c. The force of the argument from human speech. -/
theorem the_human_example_of_one_addressee_and_the_angelic_conclusion_depend_on_the_power_to_select_a_recipient
    (Act : Type)
    (human angelic : Act → Prop)
    (intendedOnly : Act → Prop)
    (privateSpeech : ∃ a, human a ∧ intendedOnly a)
    (transfer : ∀ a, human a → intendedOnly a → (∃ b, angelic b ∧ intendedOnly b))
    : (∃ b, angelic b ∧ intendedOnly b) ∧ ¬ (∀ b, angelic b → ¬ intendedOnly b) := by
  obtain ⟨a,h,i⟩ := privateSpeech
  obtain ⟨b,g,t⟩ := transfer a h i
  exact ⟨⟨b,g,t⟩,fun all => all _ g t⟩

/-- ST I. 107.5, co. What determines who hears?. -/
theorem the_speakers_choice_of_an_addressee_preserves_private_speech_even_if_all_possible_hearers_are_equally_near
    (Angel : Type)
    (pupil bystander : Angel)
    (addressed hears : Angel → Prop)
    (distance : Angel → Nat)
    (chosen : addressed pupil)
    (omitted : ¬ addressed bystander)
    (access : ∀ a, hears a ↔ addressed a)
    (nearby : distance pupil = distance bystander)
    : (hears pupil ∧ ¬ hears bystander) ∧ ¬ (∀ a b, distance a = distance b → (hears a ↔ hears b)) := by
  have h := voluntary_address_can_be_selective_among_angelic_hearers Angel pupil bystander addressed hears chosen omitted access
  exact ⟨h,fun all => h.2 ((all _ _ nearby).mp h.1)⟩

/-- ST I. 107.5, ad 1 The single reply to objections one and two. -/
theorem the_two_unaddressed_listener_arguments_can_fail_together_when_the_bystander_has_both_adequate_power_and_equal_proximity
    (Hearer : Type)
    (listener stranger : Hearer)
    (distance : Hearer → Nat)
    (capable hears : Hearer → Prop)
    (heard : hears listener)
    (withheld : ¬ hears stranger)
    (competence : capable stranger)
    (near : distance listener = distance stranger)
    : ¬ (∀ a, capable a → hears a) ∧ ¬ (∀ a b, distance a = distance b → hears a → hears b) := by
  exact ⟨fun all => withheld (all _ competence),fun all => withheld (all _ _ near heard)⟩

/-- ST I. 107.5, ad 3 What has a common principle?. -/
theorem a_shared_first_rule_and_an_individually_owned_will_give_different_reasons_for_the_scope_of_an_address
    (Angel Content : Type)
    (listener stranger : Angel)
    (doctrine purpose : Content)
    (receives : Angel → Content → Prop)
    (intended : Angel → Prop)
    (common : ∀ a, receives a doctrine)
    (selection : intended listener ∧ ¬ intended stranger)
    (privateAccess : ∀ a, receives a purpose ↔ intended a)
    : (receives listener doctrine ∧ receives stranger doctrine) ∧ (receives listener purpose ∧ ¬ receives stranger purpose) ∧ doctrine ≠ purpose := by
  have n := fun h => selection.2 ((privateAccess _).mp h)
  exact ⟨⟨common _,common _⟩,⟨(privateAccess _).mpr selection.1,n⟩,fun e => n (e ▸ common _)⟩

end Aquinas.Prima
