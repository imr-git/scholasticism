import Scholasticism.Aquinas.ThePassionsThatMeetInAnger

namespace Aquinas.WhyTheTwoObjectsOfAngerMustMatter
open MoralPassions

/-- Cicero's broader use of desire includes future goods before any
division according to difficulty. Its extension can cross the boundary
between the two sensory appetites. -/
theorem desiring_a_future_good_can_be_common_to_distinct_faculties
    (wantsFuture : Passion → Prop) (ordinary : wantsFuture .desire) (redress : wantsFuture .anger) :
    (∃ p, wantsFuture p ∧ faculty p = .concupiscible) ∧
    (∃ p, wantsFuture p ∧ faculty p = .irascible) ∧ ¬ (∀ p, wantsFuture p → faculty p = .concupiscible) := by
  have angerIn := MoralAnger.anger_belongs_to_irascible.2
  refine ⟨⟨.desire,ordinary,rfl⟩,⟨.anger,redress,angerIn⟩,?_⟩
  intro all
  have conflict : Faculty.irascible = .concupiscible := angerIn.symm.trans (all .anger redress)
  cases conflict

inductive Prospect where | negligible | readyToHand | difficultPossible | impossible
  deriving DecidableEq

/-- From the Scriptum's comparison: the answer is seen as both possible
and difficult, and the other party matters in this appraisal. These are
qualifications of the object, rather than sufficient causes of an episode. -/
def qualifies (answer : Prospect) (otherMatters : Bool) : Prop :=
  answer = .difficultPossible ∧ otherMatters = true

theorem significance_of_one_term_alone_is_insufficient_for_angers_qualified_object :
    (∀ a b, qualifies a b → a = .difficultPossible ∧ b = true) ∧
    qualifies .difficultPossible true ∧ ¬ qualifies .difficultPossible false ∧
    (¬ qualifies .readyToHand true ∧ ¬ qualifies .impossible true ∧ ¬ qualifies .negligible true) := by
  refine ⟨fun _ _ h => h,⟨rfl,rfl⟩,?_,?_,?_,?_⟩ <;> simp [qualifies]

/-- Sorrow and desire can both contribute to anger. Their faculty alone
cannot fix that of their effect. -/
theorem the_faculty_of_anger_is_not_determined_by_the_faculty_of_its_contributing_passions :
    (ThePassionsThatMeetInAnger.contributesToAnger .sorrow ∧ faculty .sorrow = .concupiscible) ∧
    (ThePassionsThatMeetInAnger.contributesToAnger .desire ∧ faculty .desire = .concupiscible) ∧
    (faculty .anger = .irascible ∧ ¬ (∀ p, ThePassionsThatMeetInAnger.contributesToAnger p → faculty p = faculty .anger)) := by
  have sorrow := ThePassionsThatMeetInAnger.opposed_valences_within_angers_causes_can_coexist_with_no_external_partner.2.1.1
  have angerIn := (irascible_iff_arduous .anger).mpr (.inr rfl)
  refine ⟨⟨sorrow,rfl⟩,⟨.inr (.inl rfl),rfl⟩,angerIn,?_⟩
  intro uniform
  have bad : Faculty.concupiscible = .irascible := (uniform .sorrow sorrow).trans angerIn
  cases bad

/-- Under Aquinas's identification of a passion's faculty, the prolonged
act that occasions hatred and the resultant act of hatred cannot be the
numerically same act. This still allows the same person to undergo both. -/
theorem an_anger_that_causes_hatred_and_its_effect_can_belong_to_the_same_person_as_distinct_occurrences
    {E P : Type} (earlier later : E) (who : E → P) (kind : E → Passion) (causes : E → E → Prop)
    (person : who earlier = who later) (change : causes earlier later)
    (from_ : kind earlier = .anger) (to_ : kind later = .hatred) :
    (who earlier = who later ∧ causes earlier later) ∧ earlier ≠ later ∧
    faculty (kind earlier) ≠ faculty (kind later) := by
  have faculties : faculty (kind earlier) ≠ faculty (kind later) := by rw [from_,to_]; decide
  exact ⟨⟨person,change⟩,fun eq => faculties (congrArg (fun e => faculty (kind e)) eq),faculties⟩

/-- In the Rule, prompt reconciliation is prescribed because persistence
can lead to hatred. Its Johannine warning applies to hatred. An angry
person who seeks immediate reconciliation supplies a counterexample
to transferring that verdict to everyone initially moved to anger. -/
theorem the_rules_johannine_warning_about_hatred_allows_an_initial_anger_that_is_reconciled :
    ∃ angryAtFirst reconciled hatesLater incursWarning : Bool → Prop,
      (∀ p, angryAtFirst p) ∧ (∀ p, hatesLater p → incursWarning p) ∧
      (reconciled true ∧ ¬ hatesLater true ∧ ¬ incursWarning true) ∧
      (hatesLater false ∧ incursWarning false) ∧ ¬ (∀ p, angryAtFirst p → incursWarning p) := by
  refine ⟨fun _ => True,fun b => b = true,fun b => b = false,fun b => b = false,
    fun _ => trivial,fun _ h => h,by decide,by decide,?_⟩
  intro all
  exact Bool.noConfusion (all true trivial)

end Aquinas.WhyTheTwoObjectsOfAngerMustMatter
