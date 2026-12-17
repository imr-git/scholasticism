import Scholasticism.Aquinas.SupplementSitesAndFacultiesOfAnointing

namespace Aquinas.Supplement

/-- ST Suppl. 33.1. An enduring altar (objection 1). -/
theorem the_nonrepetition_of_an_altars_consecration_transfers_to_people_only_if_permanence_follows_dignity_of_the_recipient
    (E : Type)
    (altar person : E)
    (moreDignified : E → E → Prop)
    (mayRepeat : E → Prop)
    (order : moreDignified person altar)
    (standingStone : ¬ mayRepeat altar)
    (proposedTransfer : ∀ x y, moreDignified x y → ¬ mayRepeat y → ¬ mayRepeat x)
    : ¬ mayRepeat person := proposedTransfer person altar order standingStone

/-- ST Suppl. 33.1. An inference from the name (objection 2). -/
theorem the_word_final_excludes_repetition_if_it_identifies_the_actual_last_occasion
    (E : Type)
    (occasion : E)
    (namedFinal trulyLast canBeFollowed : E → Prop)
    (nameOfRite : namedFinal occasion)
    (literalEnd : ∀ x, namedFinal x → trulyLast x)
    (endRule : ∀ x, trulyLast x → ¬ canBeFollowed x)
    : ¬ canBeFollowed occasion := endRule occasion (literalEnd occasion nameOfRite)

/-- ST Suppl. 33.1. A healing that can be sought again (contrary argument 1). -/
theorem a_recurrent_need_for_treatment_supplies_the_ground_for_repetition_under_the_medical_analogy
    (E : Type)
    (rite : E)
    (followsMedicinalPattern needCanRecur repeatable : E → Prop)
    (manner : followsMedicinalPattern rite)
    (need : needCanRecur rite)
    (analogy : ∀ x, followsMedicinalPattern x → needCanRecur x → repeatable x)
    : repeatable rite := analogy rite manner need

/-- ST Suppl. 33.1. Consecration of stone and anointing of a person (reply 1). -/
theorem enduring_consecration_of_the_altar_and_the_absence_of_character_in_anointing_break_the_comparison
    (E : Type)
    (altarRite oilRite : E)
    (hasPermanentConsecration deputes confersCharacter : E → Prop)
    (altar : hasPermanentConsecration altarRite)
    (remedial : ¬ deputes oilRite)
    (characterRule : ∀ x, confersCharacter x → deputes x)
    : hasPermanentConsecration altarRite ∧ ¬ confersCharacter oilRite := ⟨altar, a_purely_remedial_rite_does_not_imprint_a_character E oilRite deputes confersCharacter remedial characterRule⟩

/-- ST Suppl. 33.1. Human estimation and actual finality (reply 2). -/
theorem a_prudent_estimate_of_near_death_can_be_true_as_an_estimate_while_the_occasion_is_not_actually_last
    (E : Type)
    (first laterOccasion : E)
    (estimatedFinal : E → Prop)
    (follows : E → E → Prop)
    (judgmentAtTime : estimatedFinal first)
    (recovery : follows laterOccasion first)
    : ¬ (∀ x, estimatedFinal x → ¬ (∃ y, follows y x)) := fun h => h first judgmentAtTime ⟨laterOccasion, recovery⟩

/-- ST Suppl. 33.2. One medicine for one disease (objection 1). -/
theorem one_illness_allows_at_most_one_anointing_only_if_disease_identity_alone_determines_the_occasion
    (E F : Type)
    (first second : E)
    (diseaseOf : E → F)
    (oneDisease : diseaseOf first = diseaseOf second)
    (oneAdministration : ∀ x y, diseaseOf x = diseaseOf y → x = y)
    : first = second := oneAdministration first second oneDisease

/-- ST Suppl. 33.2. The objection about continuous repetition (objection 2). -/
theorem permission_at_two_distinct_stages_does_not_imply_permission_at_every_moment_during_one_illness
    (eligible : Nat → Prop)
    (twoOccasions : eligible 0 ∧ eligible 2)
    (intermediate : ¬ eligible 1)
    : (∃ t u, t ≠ u ∧ eligible t ∧ eligible u) ∧ ¬ (∀ t, eligible t) := ⟨⟨0, 2, by decide, twoOccasions⟩, fun h => intermediate (h 1)⟩

/-- ST Suppl. 33.2. The return of a spiritual need (contrary argument 1). -/
theorem new_remnants_during_a_prolonged_illness_can_restore_a_reason_for_the_remedy
    (E : Type)
    (laterStage : E)
    (sameUnderlyingIllness newRemnants newReason : E → Prop)
    (prolonged : sameUnderlyingIllness laterStage)
    (recurrence : newRemnants laterStage)
    (medicinalEnd : ∀ s, newRemnants s → newReason s)
    : sameUnderlyingIllness laterStage ∧ newReason laterStage := ⟨prolonged, medicinalEnd laterStage recurrence⟩

inductive CrisisAtAnointing where
  | outsideDanger | untreatedDanger | treatedDanger
  deriving DecidableEq

inductive ChangeInCrisis where
  | entersDanger | receivesAnointing | leavesDanger
  deriving DecidableEq

def changeCrisis (state : CrisisAtAnointing) (event : ChangeInCrisis) : CrisisAtAnointing :=
  match state, event with
  | _, .leavesDanger => .outsideDanger
  | .outsideDanger, .entersDanger => .untreatedDanger
  | .untreatedDanger, .receivesAnointing => .treatedDanger
  | state, _ => state

def eligibleWithinIllness (s : CrisisAtAnointing) : Bool := s == .untreatedDanger

/-- ST Suppl. 33.2. Immediate reiteration and a recurrence separated by improvement. -/
theorem repetition_requires_an_intervening_end_to_the_treated_crisis_within_one_continuing_illness :
    (∀ event, eligibleWithinIllness (changeCrisis .treatedDanger event) = false) ∧
    eligibleWithinIllness (changeCrisis (changeCrisis .treatedDanger .leavesDanger) .entersDanger) = true ∧
    (∀ first second, eligibleWithinIllness (changeCrisis (changeCrisis .treatedDanger first) second) = true →
      first = .leavesDanger ∧ second = .entersDanger) := by
  refine ⟨?_, rfl, ?_⟩
  · intro event
    cases event <;> rfl
  · intro first second
    cases first <;> cases second <;> decide

end Aquinas.Supplement
