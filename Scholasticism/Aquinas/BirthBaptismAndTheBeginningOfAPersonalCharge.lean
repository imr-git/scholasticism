import Scholasticism.Aquinas.GuardianshipAlongTheWayAndServiceToChrist

namespace Aquinas.Prima

/-- ST I. 113.5, arg. 1 Which benefit begins at baptism?. -/
theorem applying_the_baptismal_date_to_every_ministry_requires_that_no_effect_of_the_ministry_precede_the_inheritance
    (birth baptism : Nat)
    (ministry inheritance : Nat → Prop)
    (later : birth < baptism)
    (start : ∀ t, inheritance t → baptism ≤ t)
    (earlierService : ministry birth)
    : (ministry birth ∧ ¬ inheritance birth) ∧ ¬ (∀ t, ministry t → inheritance t) := by
  have n := fun h => (Nat.not_le_of_lt later) (start _ h)
  exact ⟨⟨earlierService,n⟩,fun necessary => n (necessary _ earlierService)⟩

/-- ST I. 113.5, arg. 2 Newborns and the power of learning. -/
theorem an_inability_to_receive_teaching_excludes_guardianship_only_on_a_premise_that_every_protective_act_is_instruction
    (Act : Type)
    (aversion : Act)
    (protects teaches usesReason : Act → Prop)
    (infant : ¬ usesReason aversion)
    (instruction : ∀ e, teaches e → usesReason e)
    (defense : protects aversion)
    : (protects aversion ∧ ¬ teaches aversion) ∧ ¬ (∀ e, protects e → teaches e) := by
  have n := fun h => infant (instruction _ h)
  exact ⟨⟨defense,n⟩,fun rule => n (rule _ defense)⟩

/-- ST I. 113.5, arg. 3 The question raised by prenatal life. -/
theorem a_rational_soul_present_before_and_after_birth_does_not_by_itself_date_the_beginning_of_a_separate_charge
    (Stage : Type)
    (womb born : Stage)
    (rational separateCharge : Stage → Prop)
    (soul : rational womb ∧ rational born)
    (office : ¬ separateCharge womb ∧ separateCharge born)
    : womb ≠ born ∧ ¬ (∀ x y, rational x → rational y → (separateCharge x ↔ separateCharge y)) := by
  exact ⟨fun e => office.1 (e ▸ office.2),fun rule => office.1 ((rule _ _ soul.1 soul.2).2 office.2)⟩

/-- ST I. 113.5, s. c. From the very beginning of birth. -/
theorem jeromes_assignment_from_birth_excludes_an_initial_gap_even_where_baptism_occurs_later
    (birth baptism : Nat)
    (appointed : Nat → Prop)
    (jerome : ∀ t, birth ≤ t → appointed t)
    (interval : birth < baptism)
    : (∃ t, t < baptism ∧ appointed t) ∧ ¬ (∀ t, appointed t → baptism ≤ t) := by
  have h := jerome birth (Nat.le_refl _)
  exact ⟨⟨birth,interval,h⟩,fun rule => (Nat.not_le_of_lt interval) (rule _ h)⟩

/-- ST I. 113.5, co. Two titles to a benefit. -/
theorem a_benefit_of_rational_nature_and_a_benefit_of_baptism_can_begin_at_different_stages_for_the_same_child
    (Stage : Type)
    (birth baptism : Stage)
    (rational baptized guarded eligibleForSacrament : Stage → Prop)
    (natural : rational birth)
    (before : ¬ baptized birth)
    (commonGift : ∀ x, rational x → guarded x)
    (later : baptized baptism)
    (admission : ∀ x, eligibleForSacrament x ↔ baptized x)
    : (guarded birth ∧ ¬ eligibleForSacrament birth) ∧ eligibleForSacrament baptism ∧ birth ≠ baptism := by
  have h := a_benefit_attached_to_rational_nature_begins_with_birth Stage birth rational baptized guarded natural before commonGift
  exact ⟨⟨h.1,fun s => h.2 ((admission _).1 s)⟩,(admission _).2 later,fun eq => before (eq ▸ later)⟩

/-- ST I. 113.5, co. A further hypothesis in Origen. -/
theorem changing_from_unbelief_to_faith_in_the_ward_does_not_require_a_corresponding_change_in_the_goodness_of_the_guardian
    (Stage : Type)
    (early late : Stage)
    (believes confirmed goodGuardian : Stage → Prop)
    (ward : ¬ believes early ∧ believes late)
    (confirmation : ∀ t, confirmed t)
    (effect : ∀ t, confirmed t → goodGuardian t)
    : (goodGuardian early ∧ goodGuardian late ∧ early ≠ late) ∧ ¬ (∀ t, goodGuardian t ↔ believes t) := by
  have g := fun t => effect t (confirmation t)
  exact ⟨⟨g _,g _,fun eq => ward.1 (eq ▸ ward.2)⟩,fun rule => ward.1 ((rule _).1 (g _))⟩

/-- ST I. 113.5, ad 1 Two effects in the reading of Hebrews. -/
theorem the_saving_effect_can_be_confined_to_the_heirs_while_the_protective_effect_reaches_others
    (Person : Type)
    (other : Person)
    (inherits restrained receivesHelp : Person → Prop)
    (caseOther : ¬ inherits other ∧ restrained other)
    (lesser : ∀ p, restrained p → receivesHelp p)
    (finalEffect : ∀ p, inherits p → receivesHelp p)
    : (∀ p, inherits p → receivesHelp p) ∧ (∃ p, receivesHelp p ∧ ¬ inherits p) ∧ ¬ (∀ p, receivesHelp p → inherits p) := by
  have help := lesser _ caseOther.2
  exact ⟨finalEffect,⟨other,help,caseOther.1⟩,fun law => caseOther.1 (law _ help)⟩

/-- ST I. 113.5, ad 2 Present protection before instruction. -/
theorem preserving_an_infant_against_injury_is_a_present_exercise_of_an_office_whose_principal_teaching_effect_is_still_future
    (care lesson : Nat)
    (protects teaches exercised : Nat → Prop)
    (order : care < lesson)
    (early : protects care ∧ ¬ teaches care)
    (later : teaches lesson)
    (office : ∀ t, protects t ∨ teaches t → exercised t)
    : (exercised care ∧ exercised lesson ∧ care < lesson) ∧ ¬ (∀ t, exercised t → teaches t) := by
  have e := office _ (Or.inl early.1)
  exact ⟨⟨e,office _ (Or.inr later),order⟩,fun law => early.2 (law _ e)⟩

/-- ST I. 113.5, ad 3 The child and the fruit on its tree. -/
theorem a_child_can_be_covered_through_the_mothers_commission_before_receiving_a_personal_commission_at_birth
    (Agent Stage : Type)
    (mothersGuardian ownGuardian : Agent)
    (womb birth : Stage)
    (connected personal : Stage → Prop)
    (protects : Agent → Stage → Prop)
    (before : connected womb ∧ ¬ personal womb)
    (link : ∀ t, connected t → protects mothersGuardian t)
    (after : personal birth ∧ ¬ connected birth)
    (assignment : ∀ t, personal t → protects ownGuardian t)
    : (protects mothersGuardian womb ∧ ¬ personal womb) ∧ (protects ownGuardian birth ∧ ¬ connected birth) ∧ ¬ (∀ a t, protects a t → personal t) := by
  have old := link _ before.1
  exact ⟨⟨old,before.2⟩,⟨assignment _ after.1,after.2⟩,fun rule => before.2 (rule _ _ old)⟩

/-- ST I. 113.5, ad 3 Bonaventure on the Master’s citation. -/
theorem the_two_readings_of_birth_assign_the_same_guarded_child_different_dates_for_the_start_of_a_personal_charge
    (infusion delivery : Nat)
    (personalAccordingToBonaventure personalAccordingToThomas : Nat → Prop)
    (interval : infusion < delivery)
    (soul : ∀ t, personalAccordingToBonaventure t ↔ infusion ≤ t)
    (separation : ∀ t, personalAccordingToThomas t ↔ delivery ≤ t)
    : (personalAccordingToBonaventure infusion ∧ ¬ personalAccordingToThomas infusion) ∧ (personalAccordingToBonaventure delivery ∧ personalAccordingToThomas delivery) ∧ ¬ (∀ t, personalAccordingToBonaventure t ↔ personalAccordingToThomas t) := by
  have b := (soul infusion).2 (Nat.le_refl _)
  have t := fun h => (Nat.not_le_of_lt interval) ((separation _).1 h)
  exact ⟨⟨b,t⟩,⟨(soul _).2 (Nat.le_of_lt interval),(separation _).2 (Nat.le_refl _)⟩,fun eq => t ((eq _).1 b)⟩

end Aquinas.Prima
