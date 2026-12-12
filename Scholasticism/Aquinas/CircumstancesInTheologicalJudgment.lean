import Scholasticism.Aquinas.CircumstancesAndTheirSubject
import Scholasticism.Aquinas.DesireAttentionAndIgnorance
import Scholasticism.Aquinas.MoralGoodness

namespace Aquinas.CircumstancesInTheologicalJudgment

/-- I–II.7.2 arg. 1 and ad 1. The same magnitude can be equal to one standard and unequal to another. Relational predication need not track an intrinsic change. -/
theorem a_relational_description_can_change_with_the_comparison_while_its_subject_remains_fixed
    (subject matching other : Nat)
    (equalSize : subject = matching)
    (differs : matching ≠ other) :
    subject = matching ∧ subject ≠ other ∧ ¬ (∀ n, subject = matching → subject = n) := by
  have unequal : subject ≠ other := fun same => differs (equalSize.symm.trans same)
  exact ⟨equalSize, unequal, fun all => unequal (all other equalSize)⟩

/-- I–II.7.2 arg. 2 and ad 2. In this example the details indexed at or below a cutoff bear on the act. No bound exhausts the irrelevant details. -/
theorem unbounded_incidental_details_are_compatible_with_a_bounded_field_of_relevant_conditions
    (limit : Nat) :
    (∃ k, k ≤ limit) ∧ (∀ n, ∃ k, n < k ∧ ¬ k ≤ limit) := by
  refine ⟨⟨limit, Nat.le_refl _⟩, ?_⟩
  intro n
  refine ⟨Nat.succ (max n limit), ?_, ?_⟩
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_max_right _ _))

/-- I–II.7.2 arg. 3 and ad 3. The moralist, rhetor, political judge and theologian can all consider the same fact under distinguishable aspects. -/
theorem persuading_and_judging_about_one_circumstance_are_different_offices {Condition : Type}
    (c : Condition)
    (mean estimation penalty : Condition → Prop)
    (moral rhetorical civic theology : Condition → Prop)
    (virtue : mean c)
    (argument : estimation c)
    (sentence : penalty c)
    (moralOffice : ∀ x, mean x → moral x)
    (speech : ∀ x, estimation x → rhetorical x)
    (judge : ∀ x, estimation x → civic x)
    (divineOffice : ∀ x, mean x → penalty x → theology x) :
    (moral c ∧ rhetorical c ∧ civic c ∧ theology c) ∧ ¬ (∀ x, rhetorical x → ¬ theology x) := by
  have r := speech c argument
  have t := divineOffice c virtue sentence
  exact ⟨⟨moralOffice c virtue, r, judge c argument, t⟩, fun exclusive => exclusive c r t⟩

/-- I–II.7.2 co. The due measure to an end and the test of integral goodness give distinct reasons to consider one circumstance. -/
theorem a_missing_due_condition_can_matter_to_the_end_and_to_the_goodness_of_one_act {Act Condition : Type}
    (a : Act)
    (c : Condition)
    (measure affectsEnd theological : Condition → Prop)
    (fitting entire : Act → Prop)
    (required observed : Act → Condition → Prop)
    (due : measure c)
    (proportion : ∀ k, measure k → affectsEnd k)
    (discipline : ∀ k, affectsEnd k → theological k)
    (objectFits : fitting a)
    (needed : required a c)
    (missing : ¬ observed a c)
    (fullness : ∀ x k, entire x → required x k → observed x k) :
    theological c ∧ fitting a ∧ ¬ entire a := by
  have relevant := Aquinas.MoralCircumstances.circumstances_relevant_to_theology measure affectsEnd theological c due proportion discipline
  have distinction := Aquinas.MoralGoodness.circumstance_can_spoil_an_objectively_fitting_act fitting entire required observed a c objectFits needed missing fullness
  exact ⟨relevant, distinction⟩

open Aquinas.DesireAttentionAndIgnorance

/-- I–II.7.2 s.c. and co. The two agents act under ignorance and would
    withdraw if informed. The excuse supplied by ignorance differs
    because one neglected a due inquiry and the other exercised it. -/
theorem the_two_agents_who_would_stop_if_informed_do_not_both_incur_an_unqualified_excuse :
    (proceeds .neglectsInquiry true = false ∧ proceeds .dulyInvestigates true = false) ∧
    involuntaryThroughIgnorance .dulyInvestigates ∧ ¬ involuntaryThroughIgnorance .neglectsInquiry := by
  have diligent := (varying_information_and_attribution_separates_four_cases_of_ignorance .dulyInvestigates).2.2
  have negligent := (varying_information_and_attribution_separates_four_cases_of_ignorance .neglectsInquiry).2.2
  exact ⟨⟨rfl, rfl⟩, diligent.mpr rfl, fun h => by cases negligent.mp h⟩

/-- I–II.7.2 s.c. and co. A culpability inquiry must track a circumstance when ignorance of it makes this deed involuntary without qualification. -/
theorem the_attribution_of_merit_or_demerit_requires_the_voluntary_condition {Act : Type}
    (a : Act)
    (involuntary voluntary merit demerit : Act → Prop)
    (excusing : involuntary a)
    (opposition : ∀ x, involuntary x → ¬ voluntary x)
    (reward : ∀ x, merit x → voluntary x)
    (blame : ∀ x, demerit x → voluntary x) :
    ¬ merit a ∧ ¬ demerit a := by
  have no := opposition a excusing
  exact ⟨fun h => no (reward a h), fun h => no (blame a h)⟩

end Aquinas.CircumstancesInTheologicalJudgment
