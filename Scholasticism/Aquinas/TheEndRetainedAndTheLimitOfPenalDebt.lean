import Scholasticism.Aquinas.DurationSeverityAndThePrivationOfAnInfiniteGood

namespace Aquinas.TheEndRetainedAndTheLimitOfPenalDebt

/-- I-II.87.5, arg. 1. The objection transfers the shared finite character of human acts to the duration of their debts. The missing premise equates durations whenever the same measure holds. -/
theorem the_finitude_of_each_created_choice_excludes_distinct_durations_of_debt_only_if_that_finitude_exhausts_the_measure
    {A D : Type}
    (first second : A)
    (finite : A → Prop)
    (duration : A → D)
    (both : finite first ∧ finite second)
    (sameMeasure : ∀ a b, finite a → finite b → duration a = duration b) :
    duration first = duration second := sameMeasure _ _ both.1 both.2

/-- I-II.87.5, ad 1. The question of what is abandoned is independent of the shared finitude of the choice of a created good. -/
theorem two_finite_choices_can_differ_in_whether_they_abandon_the_last_end_or_only_disorder_a_subordinate_good
    {A : Type}
    (grave light : A)
    (finite averts retains : A → Prop)
    (created : finite grave ∧ finite light)
    (contrary : averts grave)
    (lesser : retains light)
    (exclusion : ∀ a, retains a → ¬ averts a) :
    (finite grave ∧ finite light ∧ averts grave ∧ ¬ averts light) ∧ grave ≠ light := by
  have n := exclusion _ lesser
  exact ⟨⟨created.1,created.2,contrary,n⟩,fun eq => n (eq ▸ contrary)⟩

/-- I-II.87.5, arg. 2. Augustine’s Enchiridion compares the inherited condition alone to cases including personal fault. A bridge from comparative gravity to duration is an added premise. -/
theorem the_argument_from_the_mildest_punishment_to_the_duration_of_every_other_debt_requires_duration_to_increase_with_gravity
    {F : Type}
    (original other : F)
    (noGraver : F → F → Prop)
    (enduring : F → Prop)
    (least : noGraver original other)
    (hardCase : enduring original)
    (inference : ∀ a b, noGraver a b → enduring a → enduring b) :
    enduring other := inference _ _ least hardCase

/-- I-II.87.5, ad 2. The historical example assumes a person without the grace by which a debt is remitted. The theorem reconstructs this conditional premise without supplying a verdict about individuals. -/
theorem the_absence_of_a_condition_for_remission_can_explain_nonremission_independently_of_the_gravity_assigned_to_an_offense
    {P : Type}
    (subject : P)
    (mild grace forgiven : P → Prop)
    (measure : mild subject)
    (caseCondition : ¬ grace subject)
    (needed : ∀ p, forgiven p → grace p) :
    (mild subject ∧ ¬ forgiven subject) ∧ ¬ (∀ p, mild p → forgiven p) := by
  have n := fun (f : forgiven subject) => caseCondition (needed _ f)
  exact ⟨⟨measure,n⟩,fun all => n (all _ measure)⟩

/-- I-II.87.5, arg. 3. The objection treats the venial fault found with grave fault in a state without remission as providing the same verdict about the lesser defect considered by itself. -/
theorem transferring_the_duration_of_an_unremitted_combination_to_a_lesser_fault_alone_requires_invariance_under_removal_of_the_other_fault
    {S : Type}
    (together alone : S)
    (sameLesser : S → S → Prop)
    (enduring : S → Prop)
    (shared : sameLesser together alone)
    (judgment : enduring together)
    (invariance : ∀ s t, sameLesser s t → enduring s → enduring t) :
    enduring alone := invariance _ _ shared judgment

/-- I-II.87.5, ad 3. The reply follows the preceding distinction with its own reason. Irremissibility fixes the continuing consequence; the amount of culpability alone cannot yield it. -/
theorem a_grade_shared_by_two_offenses_can_leave_their_duration_different_when_remissibility_differs
    {S G : Type}
    (first second : S)
    (grade : S → G)
    (remitted enduring : S → Prop)
    (common : grade first = grade second)
    (continuing : enduring first)
    (remission : remitted second)
    (rule : ∀ s, remitted s → ¬ enduring s) :
    (enduring first ∧ ¬ enduring second) ∧ ¬ (∀ a b, grade a = grade b → enduring a → enduring b) := by
  have n := rule _ remission
  exact ⟨⟨continuing,n⟩,fun all => n (all _ _ common continuing)⟩

/-- I-II.87.5, s. c.. Gregory reads Matthew 12:32 and the Pauline distinction of building materials as allowing remission of some small faults after death. -/
theorem gregorys_case_of_a_lighter_fault_remitted_after_death_excludes_the_claim_that_every_sin_has_enduring_penalty
    {F : Type}
    (fault : F)
    (lesser forgivenLater enduring : F → Prop)
    (caseOfGregory : lesser fault ∧ forgivenLater fault)
    (limit : ∀ f, forgivenLater f → ¬ enduring f) :
    (∃ f, lesser f ∧ ¬ enduring f) ∧ ¬ (∀ f, enduring f) := by
  have n := limit _ caseOfGregory.2
  exact ⟨⟨fault,caseOfGregory.1,n⟩,fun all => n (all _)⟩

/-- I-II.87.5, co.. An excess in pursuing a means can coexist with retention of the end. The remaining disorder explains a debt, and retention of the end excludes eternal debt in its own right. -/
theorem excessive_attachment_can_incur_a_temporal_debt_while_the_will_remains_unwilling_to_trade_the_last_end_for_the_created_good
    {A : Type}
    (excess : A)
    (retains averts eternal disordered temporal : A → Prop)
    (endKept : retains excess)
    (opposition : ∀ a, retains a → ¬ averts a)
    (duration : ∀ a, eternal a → averts a)
    (wrong : disordered excess)
    (kind : ∀ a, disordered a → ¬ eternal a → temporal a) :
    (temporal excess ∧ ¬ eternal excess) ∧ ¬ (∀ a, disordered a → eternal a) := by
  have n := Aquinas.MoralPenalDebt.a_disorder_preserving_the_end_has_no_eternal_debt retains averts eternal excess endKept opposition duration
  exact ⟨⟨kind _ wrong n,n⟩,fun all => n (all _ wrong)⟩

end Aquinas.TheEndRetainedAndTheLimitOfPenalDebt
