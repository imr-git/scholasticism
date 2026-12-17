import Scholasticism.Aquinas.MoralHabitSubjects
import Scholasticism.Aquinas.MoralUse
import Scholasticism.Aquinas.JusticeAsVirtue

namespace Aquinas.TheWillingDebtorAndTheActOfRepayment

/-- The first objection transfers the intellect's way of having its object to
appetite. Two debtors may have understood the same obligation while only one
is disposed to render what is owed. Representation alone cannot account for
the difference in their inclinations. -/
theorem equal_representation_of_a_debt_can_accompany_opposed_inclinations_toward_repayment :
    ∃ understands inclined : Bool → Prop, (∀ p, understands p) ∧ inclined true ∧ ¬ inclined false ∧
      ¬ (∀ a b, (understands a ↔ understands b) → (inclined a ↔ inclined b)) := by
  exact ⟨fun _ => True, fun p => p = true, fun _ => True.intro, rfl, Bool.noConfusion,
    fun h => Bool.noConfusion ((h true false Iff.rfl).mp rfl)⟩

/-- A faculty moved by an apprehended good can move the members to act.
Aquinas contrasts this twofold relation with the solely active role
assigned to the agent intellect. -/
theorem an_appetite_moved_by_an_object_can_move_something_else_without_being_purely_active
    {P : Type} (moves : P → P → Prop) (object will member : P)
    (drawn : moves object will) (orders : moves will member) :
    (∃ x, moves x will) ∧ (∃ y, moves will y) ∧ ¬ (∀ p, (∃ y, moves p y) → ¬ ∃ x, moves x p) := by
  exact ⟨⟨object,drawn⟩,⟨member,orders⟩,fun h => h will ⟨member,orders⟩ ⟨object,drawn⟩⟩

/-- A natural orientation to the good under reason leaves open particular
goods. Applying the earlier inference to that multiplicity explains why a
settled disposition has work to do at the level of a determinate action. -/
theorem the_general_good_can_be_determinate_while_the_actions_open_to_will_require_further_direction
    {P A : Type} (rational : P → Prop) (available : P → A → Prop) (good : A → Prop)
    (needs : P → Prop) (will : P) (repay assist : A)
    (orientation : ∀ a, available will a → good a) (one : available will repay)
    (two : available will assist) (distinct : repay ≠ assist) (reason : rational will)
    (openPower : ∀ p, rational p → ∃ a b, available p a ∧ available p b ∧ a ≠ b)
    (order : ∀ p, (∃ a b, available p a ∧ available p b ∧ a ≠ b) → needs p) :
    good repay ∧ good assist ∧ needs will ∧ ¬ (∀ a b, available will a → available will b → a = b) := by
  have requirement := MoralHabitSubjects.rational_will_needs_operative_disposition
    rational (fun p => ∃ a b, available p a ∧ available p b ∧ a ≠ b) needs will reason openPower order
  exact ⟨orientation repay one,orientation assist two,requirement,fun h => distinct (h repay assist one two)⟩

/-- To will what is just concerns a relation of due between persons.
II–II.58.4 distinguishes the appetite confined to sensible particulars.
With the division of the appetites one can identify the faculty in this case. -/
theorem the_appetite_which_wills_what_is_owed_cannot_be_confined_to_particular_sensible_objects
    {P O : Type} (reaches : P → O → Prop) (sensible : O → Prop) (sense will seat : P) (due : O)
    (rangeOfSense : ∀ o, reaches sense o → sensible o) (relation : ¬ sensible due)
    (aim : reaches seat due) (division : seat = sense ∨ seat = will) :
    seat = will ∧ seat ≠ sense := by
  have excluded := JusticeAsVirtue.a_relational_object_requires_the_appetite_informed_by_reason
    reaches sensible sense due rangeOfSense relation
  have diff : seat ≠ sense := fun e => excluded (e ▸ aim)
  exact ⟨division.resolve_left diff,diff⟩

/-- Being the principal user of a trained skill does not require that its habit
inhere in the power applying it. A voluntary act of writing can exercise the
writer's skill through the will's command. -/
theorem voluntary_application_of_a_skill_and_the_subject_of_that_skill_can_be_distinct
    {P A : Type} (applies : P → P → A → Prop) (executes principal : P → A → Prop)
    (bearsSkill : P → Prop) (will trained : P) (writing : A)
    (move : applies will trained writing) (perform : executes trained writing)
    (agency : ∀ p i a, applies p i a → executes i a → principal p a)
    (skill : bearsSkill trained) (different : ¬ bearsSkill will) :
    principal will writing ∧ bearsSkill trained ∧ will ≠ trained := by
  obtain ⟨_,_,user⟩ := MoralUse.use_belongs_principally_to_will applies executes principal
    will trained writing move perform agency
  exact ⟨user,skill,fun e => different (e ▸ skill)⟩

/-- The outward action called just can occur in someone who has not yet
formed the settled wish characteristic of justice. Aristotle's division
distinguishes a just action from doing it in the way a just agent does. -/
theorem an_exterior_repayment_by_itself_does_not_identify_the_debtors_settled_willingness :
    ∃ pays willing just : Bool → Prop, (∀ d, pays d) ∧ (∀ d, just d → willing d ∧ pays d) ∧
      just true ∧ ¬ willing false ∧ ¬ (∀ d, pays d → just d) := by
  exact ⟨fun _ => True, fun d => d = true, fun d => d = true, fun _ => True.intro,
    fun _ h => ⟨h,True.intro⟩,rfl,Bool.noConfusion,fun h => Bool.noConfusion (h false True.intro)⟩

/-- Cajetan reads the third reply about a natural good as a necessity for
doing well. This model holds the ability to make the repayment fixed while
varying promptness, illustrating the difference from necessity for any act. -/
theorem a_habit_can_make_the_same_possible_good_act_more_prompt_without_first_making_it_possible :
    let effort : Bool → Nat := fun trained => if trained then 1 else 3
    ∃ canRepay hasHabit : Bool → Prop,
      canRepay true ∧ canRepay false ∧ hasHabit true ∧ ¬ hasHabit false ∧
        effort true < effort false ∧ ¬ (∀ p, canRepay p → hasHabit p) := by
  exact ⟨fun _ => True, fun p => p = true, True.intro, True.intro, rfl, Bool.noConfusion,
    by decide, fun h => Bool.noConfusion (h false True.intro)⟩

/-- Where the natural inclination already suffices, Aquinas needs no
additional quality on that account. A determinate pursuit necessary for
the end can instead require a stable orientation still to be acquired. -/
theorem a_quality_needed_for_a_particular_pursuit_need_not_be_needed_for_every_natural_inclination
    {A : Type} (byNature forEnd needsQuality : A → Prop) (first particular : A)
    (alreadyDirected : byNature first) (endRequires : forEnd particular) (openCase : ¬ byNature particular)
    (natural : ∀ a, byNature a → ¬ needsQuality a)
    (supplement : ∀ a, forEnd a → ¬ byNature a → needsQuality a) :
    ¬ needsQuality first ∧ needsQuality particular ∧ first ≠ particular := by
  exact ⟨natural first alreadyDirected,supplement particular endRequires openCase,
    fun e => openCase (e ▸ alreadyDirected)⟩

end Aquinas.TheWillingDebtorAndTheActOfRepayment
