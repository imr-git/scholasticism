import Scholasticism.Aquinas.OriginTermsAndTheirEternalOrTemporalEnds

namespace Aquinas.Prima

/-- ST I. 43.3, arg. 1 Can only a created gift be given. -/
theorem equating_the_gift_by_which_a_recipient_is_prepared_with_everything_given_would_exclude_the_person
    (Kind : Type)
    (spirit : Kind)
    (given createdDisposition : Kind → Prop)
    (givenSpirit : given spirit)
    (uncreated : ¬ createdDisposition spirit)
    : (∃ x, given x ∧ ¬ createdDisposition x) ∧ ¬ (∀ x, given x → createdDisposition x) := by
  have h := the_genitive_in_gift_of_the_spirit_can_name_the_person_given_and_excludes_a_created_effects_only_reading Kind spirit spirit given createdDisposition rfl givenSpirit uncreated
  exact ⟨⟨spirit,h.1⟩,h.2⟩

/-- ST I. 43.3, arg. 2 Does according to reverse the cause. -/
theorem an_efficient_cause_cannot_be_explained_by_its_effect_in_the_same_asymmetric_causal_order
    (Kind : Type)
    (spirit grace : Kind)
    (produces : Kind → Kind → Prop)
    (paul : produces spirit grace)
    (asymmetry : ∀ x y, produces x y → ¬ produces y x)
    : ¬ produces grace spirit ∧ spirit ≠ grace := by
  have no := asymmetry _ _ paul
  exact ⟨no,fun e => no (e ▸ paul)⟩

/-- ST I. 43.3, arg. 3 The scope of Augustine’s perception. -/
theorem unrestricted_inference_from_a_mental_cognition_to_mission_would_include_a_non_sanctifying_gift_of_knowledge
    (Person : Type)
    (knower : Person)
    (knows sentTo sanctified : Person → Prop)
    (caseData : knows knower ∧ ¬ sanctified knower)
    (unrestricted : ∀ p, knows p → sentTo p)
    : (sentTo knower ∧ ¬ sanctified knower) ∧ ¬ (∀ p, sentTo p → sanctified p) := by
  have s := unrestricted _ caseData.1
  exact ⟨⟨s,caseData.2⟩,fun necessary => caseData.2 (necessary _ s)⟩

/-- ST I. 43.3, arg. 4 The inference from apostolic miracles. -/
theorem an_apostolic_sign_requires_an_inference_about_the_ground_of_giving_before_it_can_displace_sanctifying_grace
    (Kind : Type)
    (miracle : Kind)
    (purpose ground sanctifying : Kind → Prop)
    (witness : purpose miracle)
    (signOnly : ¬ sanctifying miracle)
    (exclusiveReading : ∀ g, purpose g → ground g)
    : (∃ x, ground x ∧ ¬ sanctifying x) ∧ ¬ (∀ x, ground x → sanctifying x) := by
  have h := exclusiveReading _ witness
  exact ⟨⟨miracle,h,signOnly⟩,fun law => signOnly (law _ h)⟩

/-- ST I. 43.3, s. c. The temporal terminus is sanctification. -/
theorem the_sanctification_of_the_temporal_recipient_requires_the_disposition_proper_to_sanctifying_grace
    (Person : Type)
    (sentTo sanctified hasGrace : Person → Prop)
    (endOfMission : ∀ p, sentTo p → sanctified p)
    (necessary : ∀ p, sanctified p → hasGrace p)
    : (∀ p, sentTo p → hasGrace p) ∧ (∀ p, ¬ hasGrace p → ¬ sentTo p) := by
  have h := fun p m => necessary _ (endOfMission p m)
  exact ⟨h,fun p absent m => absent (h _ m)⟩

/-- ST I. 43.3, co. Presence as cause and presence as known and loved. -/
theorem the_universal_presence_of_the_cause_and_the_temples_possession_of_the_spirit_have_distinct_extents
    (Person : Type)
    (creature saint : Person)
    (present hasSpirit lovesGod fatherDwells sonDwells : Person → Prop)
    (there : present creature)
    (withoutLove : ¬ lovesGod creature)
    (possession : ∀ p, hasSpirit p → lovesGod p)
    (gift : hasSpirit saint)
    (shared : ∀ p, hasSpirit p → fatherDwells p ∧ sonDwells p)
    : (∃ p, present p ∧ ¬ hasSpirit p) ∧ (∃ p, hasSpirit p ∧ fatherDwells p ∧ sonDwells p) := Lombard.the_shared_indwelling_of_the_three_remains_distinct_from_their_universal_presence creature saint present hasSpirit lovesGod fatherDwells sonDwells there withoutLove possession gift shared

/-- ST I. 43.3, co. Why being given requires more than causal presence. -/
theorem free_enjoyment_mediates_between_the_person_being_possessed_and_the_necessity_of_grace
    (Person : Type)
    (receivesPerson canEnjoy hasGrace : Person → Prop)
    (possession : ∀ p, receivesPerson p ↔ canEnjoy p)
    (requisite : ∀ p, canEnjoy p → hasGrace p)
    (perfection : ∀ p, hasGrace p → canEnjoy p)
    : (∀ p, receivesPerson p ↔ hasGrace p) ∧ (∀ p, hasGrace p → receivesPerson p ∧ canEnjoy p) := by
  constructor
  · intro p
    exact ⟨fun h => requisite _ ((possession _).1 h),fun h => (possession _).2 (perfection _ h)⟩
  · intro p h
    exact ⟨(possession _).2 (perfection _ h),perfection _ h⟩

/-- ST I. 43.3, ad 1 What one uses and whom one enjoys. -/
theorem use_of_the_created_disposition_and_enjoyment_of_the_divine_person_have_different_objects
    (Person Kind : Type)
    (soul : Person)
    (grace spirit : Kind)
    (created : Kind → Prop)
    (uses enjoys isGiven : Person → Kind → Prop)
    (disposition : uses soul grace ∧ created grace)
    (personal : enjoys soul spirit ∧ ¬ created spirit)
    (receivedForUse : ∀ p g, uses p g → isGiven p g)
    (receivedForEnjoyment : ∀ p g, enjoys p g → isGiven p g)
    : (isGiven soul grace ∧ isGiven soul spirit ∧ grace ≠ spirit) ∧ ¬ (∀ g, isGiven soul g → created g) := by
  have means := receivedForUse _ _ disposition.1
  have person := receivedForEnjoyment _ _ personal.1
  exact ⟨⟨means,person,fun e => personal.2 (e ▸ disposition.2)⟩,fun onlyMeans => personal.2 (onlyMeans _ person)⟩

/-- ST I. 43.3, ad 2 The two causal questions. -/
theorem efficient_giving_and_disposition_to_possess_have_different_termini_and_need_no_circular_cause
    (Kind : Type)
    (spirit grace possessionEvent : Kind)
    (produces disposesFor : Kind → Kind → Prop)
    (efficient : produces spirit grace)
    (recipient : disposesFor grace possessionEvent)
    (asymmetry : ∀ a b, produces a b → ¬ produces b a)
    (distinct : possessionEvent ≠ spirit)
    : (produces spirit grace ∧ disposesFor grace possessionEvent ∧ ¬ produces grace spirit) ∧ possessionEvent ≠ spirit := ⟨⟨efficient,recipient,asymmetry _ _ efficient⟩,distinct⟩

/-- ST I. 43.3, ad 3 An effect by which one knows. -/
theorem cognition_through_an_effect_can_be_present_without_the_loving_possession_required_for_indwelling
    (Person : Type)
    (learner : Person)
    (knows loves possesses : Person → Prop)
    (effect : knows learner)
    (lack : ¬ loves learner)
    (enjoyment : ∀ p, possesses p → loves p)
    : (knows learner ∧ ¬ possesses learner) ∧ ¬ (∀ p, knows p → possesses p) := by
  have no := fun h => lack (enjoyment _ h)
  exact ⟨⟨effect,no⟩,fun law => no (law _ effect)⟩

/-- ST I. 43.3, ad 4 Unqualified and qualified giving. -/
theorem the_same_miraculous_sign_can_accompany_personal_giving_or_only_a_power_from_the_spirit
    (Person : Type)
    (apostle signAlone : Person)
    (hasSign grace personallyGiven giftedPower : Person → Prop)
    (cases : (hasSign apostle ∧ grace apostle) ∧ (hasSign signAlone ∧ ¬ grace signAlone))
    (mission : ∀ p, personallyGiven p ↔ grace p)
    (charism : ∀ p, hasSign p → giftedPower p)
    : (personallyGiven apostle ∧ giftedPower apostle) ∧ (giftedPower signAlone ∧ ¬ personallyGiven signAlone) ∧ ¬ (∀ p, hasSign p → personallyGiven p) := by
  have no := fun h => cases.2.2 ((mission _).1 h)
  exact ⟨⟨(mission _).2 cases.1.2,charism _ cases.1.1⟩,⟨charism _ cases.2.1,no⟩,fun all => no (all _ cases.2.1)⟩

end Aquinas.Prima
