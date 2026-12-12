import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.EvesReplyTheReversalOfAugustinesQuotationAndTheLimitsOfAssent

namespace Aquinas.Prima

/-- ST I. 95.1, arg. 1 The first and last Adam. -/
theorem the_distinct_bodily_offices_of_the_first_and_last_adams_do_not_exhaust_the_spiritual_predicates_of_their_souls
    (Person : Type)
    (adam christ : Person)
    (animalBody gloriousBody soulInGrace : Person → Prop)
    (first : animalBody adam ∧ ¬ gloriousBody adam)
    (last : gloriousBody christ)
    (soul : soulInGrace adam)
    : adam ≠ christ ∧ ¬ (∀ x, soulInGrace x → gloriousBody x) := by
  exact ⟨fun e => first.2 (e ▸ last),fun h => first.2 (h _ soul)⟩

/-- ST I. 95.1, arg. 2 What the disputed gift comprises. -/
theorem ambrosiasters_denial_at_the_opening_of_question_123_concerns_the_gift_as_it_is_now_given_to_believers
    (Person : Type)
    (ancient : Person)
    (SpiritWith fullAdoption : Person → Prop)
    (just : SpiritWith ancient ∧ ¬ fullAdoption ancient)
    (modern : ∀ x, fullAdoption x → SpiritWith x)
    : (∃ x, SpiritWith x ∧ ¬ fullAdoption x) ∧ ¬ (∀ x, SpiritWith x ↔ fullAdoption x) ∧ (∀ x, ¬ SpiritWith x → ¬ fullAdoption x) := by
  exact ⟨⟨ancient,just⟩,fun h => just.2 ((h _).mp just.1),fun x n f => n (modern x f)⟩

/-- ST I. 95.1, arg. 3 The order of the displays. -/
theorem showing_what_a_free_will_can_do_before_confirmation_does_not_locate_every_gracious_gift_after_the_exercise_of_that_will
    (Stage : Type)
    (trial confirmed : Stage)
    (freeExercise helpGiven confirmedGift : Stage → Prop)
    (trialCase : freeExercise trial ∧ helpGiven trial ∧ ¬ confirmedGift trial)
    (later : confirmedGift confirmed)
    : (helpGiven trial ∧ trial ≠ confirmed) ∧ ¬ (∀ s, freeExercise s → ¬ helpGiven s) := by
  exact ⟨⟨trialCase.2.1,fun e => trialCase.2.2 (e ▸ later)⟩,fun h => h _ trialCase.1 trialCase.2.1⟩

/-- ST I. 95.1, arg. 4 Standing and advancing in Lombard. -/
theorem the_grace_of_creation_taken_on_its_own_supports_standing_and_resistance_in_lombards_comparison_without_the_further_principle_of_merit
    (Stage : Type)
    (original : Stage)
    (uncorrupt upright sound vigorous stands resists advances merits further : Stage → Prop)
    (gifts : uncorrupt original ∧ upright original ∧ sound original ∧ vigorous original)
    (intact : ∀ s, uncorrupt s → upright s → sound s → vigorous s → stands s)
    (alone : ¬ further original)
    (addition : ∀ s, advances s → further s)
    (merit : ∀ s, merits s → advances s)
    (resistance : ∀ s, stands s → resists s)
    : (stands original ∧ resists original) ∧ ¬ merits original ∧ ¬ (∀ s, stands s → merits s) := by
  have h := Lombard.the_integrity_of_the_original_faculties_can_supply_the_ability_to_live_without_sin_without_supplying_meritorious_advance original uncorrupt upright sound vigorous stands resists advances merits further gifts intact alone addition merit resistance
  exact ⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2.2,fun all => h.1.2.2.2 (all _ h.1.1)⟩

/-- ST I. 95.1, arg. 5 The temporal implication of consent. -/
theorem the_consent_of_an_existing_recipient_requires_existence_at_the_time_of_consent_without_requiring_an_earlier_instant_of_existence
    (existsAt consents : Nat → Prop)
    (first : existsAt 0 ∧ consents 0)
    (prerequisite : ∀ t, consents t → existsAt t)
    : (consents 0 ∧ existsAt 0) ∧ ¬ (∀ t, consents t → (∃ n, n < t ∧ existsAt n)) := by
  refine ⟨⟨first.2,prerequisite _ first.2⟩,?_⟩
  rintro h
  obtain ⟨n,hn,_⟩ := h 0 first.2
  exact Nat.not_lt_zero _ hn

/-- ST I. 95.1, arg. 6 Degree and temporal distance. -/
theorem a_greater_difference_of_grade_does_not_entail_a_greater_interval_between_nature_and_grace
    (creation glory firstDifference secondDifference : Nat)
    (later : creation < glory)
    (excess : secondDifference < firstDifference)
    : (secondDifference < firstDifference ∧ creation - creation < glory - creation) ∧ ¬ (glory - creation ≤ creation - creation) := by omega

/-- ST I. 95.1, s. c. The extension from the holy angels. -/
theorem augustines_creation_of_the_holy_angels_with_a_good_will_transfers_to_adam_only_with_an_added_principle_about_their_order_to_grace
    (Being : Type)
    (holyAngel adam : Being)
    (creation gift : Being → Nat)
    (sameOrder : Being → Being → Prop)
    (angel : gift holyAngel = creation holyAngel)
    (likeness : sameOrder holyAngel adam)
    (transfer : ∀ a b, sameOrder a b → gift a = creation a → gift b = creation b)
    : (gift holyAngel = creation holyAngel ∧ gift adam = creation adam) ∧ ¬ (creation adam < gift adam) := by
  have e := transfer _ _ likeness angel
  exact ⟨⟨angel,e⟩,fun strict => (Nat.ne_of_lt strict) e.symm⟩

/-- ST I. 95.1, co. What the loss of original rectitude shows. -/
theorem loss_of_original_subordination_while_the_natural_powers_remain_excludes_an_exclusively_natural_ground_for_that_order
    (Stage : Type)
    (first fallen : Stage)
    (naturalPowers obedience dueToNature gracious : Stage → Prop)
    (history : naturalPowers first ∧ naturalPowers fallen ∧ obedience first ∧ ¬ obedience fallen)
    (persist : dueToNature first → naturalPowers fallen → obedience fallen)
    (causes : ∀ s, obedience s → dueToNature s ∨ gracious s)
    : (¬ dueToNature first ∧ gracious first) ∧ first ≠ fallen := by
  have n := fun c => history.2.2.2 (persist c history.2.1)
  have g := original_subordination_requires_a_supernatural_gift Stage first obedience dueToNature gracious history.2.2.1 n causes
  exact ⟨⟨n,g⟩,fun e => history.2.2.2 (e ▸ history.2.2.1)⟩

/-- ST I. 95.1, co. The narrative of disobedient movement. -/
theorem the_concurrent_loss_of_grace_and_bodily_obedience_in_augustines_narrative_requires_a_causal_premise_to_explain_the_original_order
    (Stage : Type)
    (beginning fall : Stage)
    (ordered gracePresent shame : Stage → Prop)
    (observed : ordered beginning ∧ ¬ ordered fall ∧ shame fall)
    (withdrawal : ¬ gracePresent fall)
    (government : ∀ s, ordered s → gracePresent s)
    : (gracePresent beginning ∧ ¬ gracePresent fall) ∧ beginning ≠ fall ∧ shame fall := by
  have g := government _ observed.1
  exact ⟨⟨g,withdrawal⟩,fun e => withdrawal (e ▸ g),observed.2.2⟩

/-- ST I. 95.1, ad 1 The bodily scope of the Pauline sequence. -/
theorem the_origin_of_animal_bodily_life_in_adam_and_of_glorified_bodily_life_in_christ_leave_room_for_a_spiritually_living_soul_in_adam
    (Person : Type)
    (adam christ : Person)
    (beginsAnimal beginsGlory hasGrace : Person → Prop)
    (contrast : beginsAnimal adam ∧ ¬ beginsGlory adam ∧ beginsGlory christ)
    (original : hasGrace adam)
    : (beginsAnimal adam ∧ beginsGlory christ ∧ hasGrace adam) ∧ ¬ (∀ x, ¬ beginsGlory x → ¬ hasGrace x) := by
  exact ⟨⟨contrast.1,contrast.2.2,original⟩,fun h => h _ contrast.2.1 original⟩

/-- ST I. 95.1, ad 2 Simeon and immediate inheritance. -/
theorem simeons_receiving_the_spirit_for_holiness_does_not_entail_the_postpaschal_mode_whose_recipient_passes_to_heaven_at_death
    (Person : Type)
    (simeon : Person)
    (spiritWith fullMode inheritsImmediately : Person → Prop)
    (holy : spiritWith simeon)
    (ancient : ¬ inheritsImmediately simeon)
    (pledge : ∀ x, fullMode x → inheritsImmediately x)
    : (spiritWith simeon ∧ ¬ fullMode simeon) ∧ ¬ (∀ x, spiritWith x → inheritsImmediately x) := by
  exact ⟨⟨holy,fun m => ancient (pledge _ m)⟩,fun all => ancient (all _ holy)⟩

/-- ST I. 95.1, ad 3 The later gift of confirmation. -/
theorem confirmation_in_goodness_can_follow_a_trial_already_assisted_by_grace
    (Stage : Type)
    (probation settled : Stage)
    (aided confirmed canFail : Stage → Prop)
    (first : aided probation ∧ canFail probation)
    (last : confirmed settled)
    (security : ∀ s, confirmed s → ¬ canFail s)
    : (aided probation ∧ ¬ confirmed probation) ∧ probation ≠ settled ∧ ¬ (∀ s, aided s → confirmed s) := by
  have n := fun c => security _ c first.2
  exact ⟨⟨first.1,n⟩,fun e => n (e ▸ last),fun all => n (all _ first.1)⟩

/-- ST I. 95.1, ad 4 Two readings of the Master. -/
theorem a_distinction_between_sources_of_power_can_hold_when_the_gift_is_present_at_the_same_instant_as_nature
    (Stage : Type)
    (first : Stage)
    (hasNature hasGift merits : Stage → Prop)
    (initial : hasNature first ∧ hasGift first)
    (source : ∀ s, merits s → hasGift s)
    (enabled : ∀ s, hasNature s → hasGift s → merits s)
    : merits first ∧ (∀ s, hasNature s → ¬ hasGift s → ¬ merits s) ∧ ¬ (∀ s, hasNature s → ¬ hasGift s) := by
  exact ⟨enabled _ initial.1 initial.2,fun s _ n m => n (source _ m),fun all => all _ initial.1 initial.2⟩

/-- ST I. 95.1, ad 5 The first instant. -/
theorem an_instantaneous_act_of_consent_can_be_contemporaneous_with_creation_and_still_be_the_act_of_an_existing_subject
    (firstConsent creation : Nat)
    (first : creation = 0)
    (consent : firstConsent = creation)
    : firstConsent = 0 ∧ ¬ (∃ earlier : Nat, earlier < firstConsent) := by omega

/-- ST I. 95.1, ad 6 The asymmetry of merit. -/
theorem the_meritorious_path_from_grace_to_glory_cannot_be_transferred_to_natural_merit_of_first_grace
    (Good : Type)
    (grace glory : Good)
    (earnedByNature earnedByGraciousAct : Good → Prop)
    (firstGift : ¬ earnedByNature grace)
    (reward : earnedByGraciousAct glory)
    : (earnedByGraciousAct glory ∧ ¬ earnedByNature grace) ∧ ¬ (∀ x y, earnedByGraciousAct y → earnedByNature x) := by
  exact ⟨⟨reward,firstGift⟩,fun h => firstGift (h _ _ reward)⟩

/-- ST I. 95.1, co. What an early witness can date. -/
theorem a_witness_to_grace_before_the_fall_leaves_open_two_timings_until_the_argument_from_original_rectitude_is_added
    (creation later fall : Nat)
    (ordered : creation < later ∧ later < fall)
    : (creation < fall ∧ later < fall) ∧ creation ≠ later ∧ ¬ (∀ t, creation ≤ t → t < fall → t = creation) := by
  have upper := Nat.lt_trans ordered.1 ordered.2
  have different := Nat.ne_of_lt ordered.1
  exact ⟨⟨upper,ordered.2⟩,different,fun all => different (all later (Nat.le_of_lt ordered.1) ordered.2).symm⟩

end Aquinas.Prima
