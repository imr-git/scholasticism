import Scholasticism.Aquinas.SupplementIntegrityAndSuffering
import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments

namespace Aquinas.Supplement

/-- ST Suppl. 87.1, arg. 1 Two finite sources of ordinary recall. -/
theorem a_forgotten_past_deed_is_unavailable_if_present_sense_and_existing_memory_exhaust_every_source
    (Kind : Type)
    (deed : Kind)
    (past sensed retained known : Kind → Prop)
    (history : past deed ∧ ¬ retained deed)
    (senseTime : ∀ x, past x → ¬ sensed x)
    (division : ∀ x, known x → sensed x ∨ retained x)
    : ¬ known deed := fun h => (division _ h).elim (senseTime _ history.1) history.2

/-- ST Suppl. 87.1, arg. 2 The mark in a book of conscience. -/
theorem removing_guilt_blocks_reading_the_deed_only_if_it_erases_every_possible_trace_in_conscience
    (Kind : Type)
    (deed : Kind)
    (guilt stain trace readable : Kind → Prop)
    (pardoned : ¬ guilt deed ∧ ¬ stain deed)
    (traceTypes : ∀ x, trace x → guilt x ∨ stain x)
    (book : ∀ x, readable x → trace x)
    : ¬ readable deed := fun h => (traceTypes _ (book _ h)).elim pardoned.1 pardoned.2

/-- ST Suppl. 87.1, arg. 3 Charity, sorrow and the end of tears. -/
theorem the_conclusion_from_perfect_charity_to_no_memory_depends_on_sorrow_following_recall_in_every_state
    (memory charity sorrow : Prop)
    (love : charity)
    (rule : charity → memory → sorrow)
    (revelation : ¬ sorrow)
    : ¬ memory := fun h => revelation (rule love h)

/-- ST Suppl. 87.1, arg. 4 The converse argument from former good works. -/
theorem the_analogy_between_the_two_groups_needs_the_claim_that_knowledge_of_past_good_always_relaxes_pain
    (damnedKnow relief blessedRecall : Prop)
    (recollection : damnedKnow → relief)
    (noMitigation : ¬ relief)
    (parity : blessedRecall → damnedKnow)
    : ¬ damnedKnow ∧ ¬ blessedRecall := ⟨fun h => noMitigation (recollection h),fun h => noMitigation (recollection (parity h))⟩

/-- ST Suppl. 87.1, s. c. 1 The divine power in City of God XX.14. -/
theorem augustines_divine_recall_includes_a_deed_lost_to_ordinary_recollection
    (Kind : Type)
    (deed : Kind)
    (sin forgotten recalled : Kind → Prop)
    (exampleHere : sin deed ∧ forgotten deed)
    (augustine : ∀ x, sin x → recalled x)
    : ∃ x, forgotten x ∧ recalled x := ⟨deed,exampleHere.2,augustine _ exampleHere.1⟩

/-- ST Suppl. 87.1, s. c. 2 Two scriptural premises about judgment. -/
theorem universal_judgment_and_complete_testimony_require_evidence_of_good_and_bad_deeds_alike
    (Kind : Type)
    (good bad judged evidence : Kind → Prop)
    (scope : ∀ x, good x ∨ bad x → judged x)
    (proceeding : ∀ x, judged x → evidence x)
    : (∀ x, good x → evidence x) ∧ (∀ x, bad x → evidence x) := ⟨fun x h => proceeding x (scope x (Or.inl h)),fun x h => proceeding x (scope x (Or.inr h))⟩

/-- ST Suppl. 87.1, co. The subject and scope of testimony. -/
theorem conscience_must_know_each_deed_on_which_it_is_called_to_testify_at_universal_judgment
    (Person Kind : Type)
    (did tried testifies knows : Person → Kind → Prop)
    (universal : ∀ p d, did p d → tried p d)
    (romans : ∀ p d, tried p d → testifies p d)
    (evidence : ∀ p d, testifies p d → knows p d)
    : ∀ p d, did p d → knows p d := fun p d h => evidence p d (romans p d (universal p d h))

/-- ST Suppl. 87.1, co. Two interpretations of Revelation 20.12. -/
theorem the_two_readings_of_the_opened_books_distinguish_norms_individual_deeds_and_the_judges_sentence
    (Kind : Type)
    (plural singular : Kind)
    (firstDeeds secondDeeds : Kind → Prop)
    (firstReading : firstDeeds singular ∧ ¬ firstDeeds plural)
    (secondReading : secondDeeds plural ∧ ¬ secondDeeds singular)
    : (∃ b, firstDeeds b) ∧ (∃ b, secondDeeds b) ∧ ¬ (∀ b, firstDeeds b ↔ secondDeeds b) := ⟨⟨singular,firstReading.1⟩,⟨plural,secondReading.1⟩,fun h => secondReading.2 ((h _).mp firstReading.1)⟩

inductive RememberedDeedCase where
  | livingMerit | mortifiedMerit | unforgivenSin | forgivenSin

inductive EvidenceOfDeed where
  | reward | ingratitude | liability | penance

def evidenceOfDeed : RememberedDeedCase → EvidenceOfDeed
  | .livingMerit => .reward
  | .mortifiedMerit => .ingratitude
  | .unforgivenSin => .liability
  | .forgivenSin => .penance

/-- ST Suppl. 87.1, ad 1 Four ways a deed is present in an effect. -/
theorem the_four_cases_of_past_action_retain_distinguishable_kinds_of_evidence_in_the_authors_account

    : Function.Injective evidenceOfDeed ∧ evidenceOfDeed .forgivenSin ≠ evidenceOfDeed .unforgivenSin := by
  constructor
  · intro a b eq
    cases a <;> cases b <;> simp_all [evidenceOfDeed]
  · intro h
    cases h

/-- ST Suppl. 87.1, ad 2 A mark need not consist in guilt. -/
theorem forgiven_sin_has_a_trace_distinct_from_the_liability_assigned_to_unforgiven_sin

    : evidenceOfDeed .forgivenSin ≠ evidenceOfDeed .unforgivenSin := the_four_cases_of_past_action_retain_distinguishable_kinds_of_evidence_in_the_authors_account.2

/-- ST Suppl. 87.1, ad 3 Mercy as the new object of rejoicing. -/
theorem gratitude_for_pardon_can_involve_remembering_the_sin_while_glory_excludes_sorrow
    (Person : Type)
    (saint : Person)
    (celebrates recalls blessed sorrowful : Person → Prop)
    (praise : celebrates saint)
    (memory : ∀ p, celebrates p → recalls p)
    (glory : blessed saint)
    (peace : ∀ p, blessed p → ¬ sorrowful p)
    : recalls saint ∧ ¬ (∀ p, recalls p → sorrowful p) := by
  have h := Lombard.remembered_misery_can_explain_praise_without_renewing_the_affliction saint celebrates recalls blessed sorrowful praise memory glory peace
  exact ⟨h.1,fun rule => h.2 (rule saint h.1)⟩

/-- ST Suppl. 87.1, ad 4 Boethius on remembering former happiness. -/
theorem recalling_a_lost_good_can_increase_the_measure_of_grief_instead_of_reducing_it
    (standing griefAtLoss : Nat)
    (loss : 0 < griefAtLoss)
    : standing < standing + griefAtLoss := by omega

end Aquinas.Supplement
