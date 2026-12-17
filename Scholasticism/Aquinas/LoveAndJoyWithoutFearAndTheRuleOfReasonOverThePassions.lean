import Scholasticism.Aquinas.CreationConfirmationAndTheGiftByWhichTheFirstHumanStood

namespace Aquinas.Prima

/-- ST I. 95.2, arg. 1 Passion and resistance. -/
theorem an_inference_from_conflict_with_reason_to_the_absence_of_every_passion_requires_all_passions_to_conflict
    (Motion : Type)
    (affection : Motion)
    (passion rational contrary : Motion → Prop)
    (ordered : passion affection ∧ rational affection)
    (contrast : ∀ m, rational m → ¬ contrary m)
    : (passion affection ∧ ¬ contrary affection) ∧ ¬ (∀ m, passion m → contrary m) := by
  have n := contrast _ ordered.2
  exact ⟨⟨ordered.1,n⟩,fun h => n (h _ ordered.1)⟩

/-- ST I. 95.2, arg. 2 Different subjects and different changes. -/
theorem the_bodys_exemption_from_damaging_change_does_not_exclude_an_ordered_affection_in_the_soul
    (State : Type)
    (innocent : State)
    (bodilyDamage affection disruptsReason : State → Prop)
    (body : ¬ bodilyDamage innocent)
    (soul : affection innocent ∧ ¬ disruptsReason innocent)
    : (¬ bodilyDamage innocent ∧ affection innocent) ∧ ¬ (∀ s, affection s → disruptsReason s) := by
  exact ⟨⟨body,soul.1⟩,fun h => soul.2 (h _ soul.1)⟩

/-- ST I. 95.2, arg. 3 Moderation of desire. -/
theorem the_temperate_persons_measured_desire_is_a_case_in_which_virtue_and_an_affective_motion_coexist
    (Person : Type)
    (temperate : Person)
    (virtuous desiresProperly hasDesire : Person → Prop)
    (caseAtHand : virtuous temperate ∧ desiresProperly temperate)
    (act : ∀ p, desiresProperly p → hasDesire p)
    : (virtuous temperate ∧ hasDesire temperate) ∧ ¬ (∀ p, virtuous p → ¬ hasDesire p) := by
  have d := act _ caseAtHand.2
  exact ⟨⟨caseAtHand.1,d⟩,fun h => h _ caseAtHand.1 d⟩

/-- ST I. 95.2, s. c. The affections in Augustine. -/
theorem the_love_and_joy_augustine_assigns_to_paradise_supply_positive_witnesses_for_affection_in_the_absence_of_fear
    (State : Type)
    (garden : State)
    (lovesGod mutualLove joy fear hasPassion : State → Prop)
    (testimony : lovesGod garden ∧ mutualLove garden ∧ joy garden ∧ ¬ fear garden)
    (affection : ∀ s, joy s → hasPassion s)
    : (lovesGod garden ∧ mutualLove garden ∧ hasPassion garden) ∧ ¬ (∀ s, hasPassion s → fear s) := by
  have p := affection _ testimony.2.2.1
  exact ⟨⟨testimony.1,testimony.2.1,p⟩,fun h => testimony.2.2.2 (h _ p)⟩

/-- ST I. 95.2, co. The object and the time at which it is due. -/
theorem the_temporal_objects_of_joy_sorrow_fear_and_hope_distinguish_affection_in_paradise_from_distressed_desire
    (State : Type)
    (garden : State)
    (presentGood presentEvil pendingEvil dueFuture joy distress fear hope : State → Prop)
    (goods : presentGood garden ∧ dueFuture garden)
    (evils : ¬ presentEvil garden ∧ ¬ pendingEvil garden)
    (joyful : ∀ s, presentGood s → joy s)
    (sorrowful : ∀ s, distress s → presentEvil s)
    (fearful : ∀ s, fear s → pendingEvil s)
    (expectant : ∀ s, dueFuture s → hope s)
    : (joy garden ∧ hope garden) ∧ (¬ distress garden ∧ ¬ fear garden) := by
  have h := innocence_allows_joy_and_excludes_distress State garden presentGood presentEvil joy distress goods.1 evils.1 joyful sorrowful
  exact ⟨⟨h.1,expectant _ goods.2⟩,h.2,fun f => evils.2 (fearful _ f)⟩

/-- ST I. 95.2, co. Which act comes first. -/
theorem the_order_of_an_affection_to_a_preceding_judgment_is_independent_of_which_good_is_its_object
    (Motion Good : Type)
    (ordered hasty : Motion)
    (good : Good)
    (object : Motion → Good)
    (follows anticipates : Motion → Prop)
    (same : object ordered = good ∧ object hasty = good)
    (order : follows ordered ∧ anticipates hasty)
    (incompatible : ∀ m, follows m → ¬ anticipates m)
    : (object ordered = object hasty ∧ ordered ≠ hasty) ∧ ¬ (∀ x y, object x = object y → (follows x ↔ follows y)) := by
  have eq := same.1.trans same.2.symm
  have n := fun h => incompatible _ h order.2
  exact ⟨⟨eq,fun e => n (e ▸ order.1)⟩,fun all => n ((all _ _ eq).mp order.1)⟩

/-- ST I. 95.2, ad 1 The limit on the Pauline claim. -/
theorem exclusion_of_the_passions_that_rebel_against_reason_is_compatible_with_an_actual_affection_that_follows_reason
    (Motion : Type)
    (desire : Motion)
    (passion present opposed : Motion → Prop)
    (witness : present desire ∧ passion desire)
    (ordered : ∀ m, present m → ¬ opposed m)
    : (∃ m, present m ∧ passion m) ∧ ¬ (∃ m, present m ∧ opposed m) ∧ ¬ (∀ m, passion m → opposed m) := by
  exact ⟨⟨desire,witness⟩,fun ⟨m,p,o⟩ => ordered m p o,fun h => ordered _ witness.1 (h _ witness.2)⟩

/-- ST I. 95.2, ad 2 The matched privations. -/
theorem the_analogy_between_immunity_of_body_and_soul_in_paradise_matches_what_each_would_lose
    (Motion : Type)
    (soundBody orderedSoul : Motion)
    (occurs bodily mental destroysIntegrity impedesReason : Motion → Prop)
    (examples : (occurs soundBody ∧ bodily soundBody) ∧ (occurs orderedSoul ∧ mental orderedSoul))
    (rules : (∀ m, occurs m → bodily m → ¬ destroysIntegrity m) ∧ (∀ m, occurs m → mental m → ¬ impedesReason m))
    : (¬ destroysIntegrity soundBody ∧ ¬ impedesReason orderedSoul) ∧ (∃ m, occurs m ∧ mental m) := by
  exact ⟨⟨rules.1 _ examples.1.1 examples.1.2,rules.2 _ examples.2.1 examples.2.2⟩,⟨orderedSoul,examples.2⟩⟩

/-- ST I. 95.2, ad 3 The measure of temperance. -/
theorem a_rule_for_the_object_and_manner_of_desiring_can_be_obeyed_in_an_actual_desire
    (Act : Type)
    (desire : Act)
    (occurs properObject properManner measured : Act → Prop)
    (actual : occurs desire ∧ properObject desire ∧ properManner desire)
    (criterion : ∀ a, measured a ↔ properObject a ∧ properManner a)
    : (occurs desire ∧ measured desire) ∧ (∀ a, ¬ properManner a → ¬ measured a) := by
  exact ⟨⟨actual.1,(criterion _).mpr actual.2⟩,fun a n h => n ((criterion _).mp h).2⟩

end Aquinas.Prima
