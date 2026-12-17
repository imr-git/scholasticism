import Scholasticism.Aquinas.MoralVirtueMean
import Scholasticism.Aquinas.TheTruthOfJudgmentAndTheTwoOfficesOfPrudence
import Scholasticism.Aquinas.OneDivineObjectKnownUnderTwoAspects
import Scholasticism.Aquinas.OneSubjectOfTheGospelPredicates

namespace Aquinas.TheUncreatedMeasureAndTheConfessionOfTwoNatures

/-- The goods under consideration are divine truth, omnipotent and
merciful help, and divine goodness. Aquinas supplies a theological
premise of inexhaustibility in each of the three cases. -/
theorem none_of_the_three_theological_acts_can_exceed_what_is_due_to_god
    {A : Type} (believes hopes loves short exceeds : A → Prop)
    (truth : ∀ a, believes a → short a) (aid : ∀ a, hopes a → short a)
    (goodness : ∀ a, loves a → short a) (order : ∀ a, short a → ¬ exceeds a) :
    ¬ ∃ a, (believes a ∨ hopes a ∨ loves a) ∧ exceeds a := by
  apply MoralVirtueMean.the_divine_measure_admits_no_excess_in_love
    (fun a => believes a ∨ hopes a ∨ loves a) short exceeds
  · intro a activity
    exact activity.elim (truth a) (fun other => other.elim (aid a) (goodness a))
  · exact order

/-- A greater good can lack the two-sided exposure to error that the
lesser good has. Thus comparative excellence cannot transfer that
feature from acquired virtue to theological virtue. -/
theorem superiority_in_goodness_does_not_transfer_the_possibility_of_excess
    {H : Type} (rank : H → Nat) (canExceed : H → Prop) (human divine : H)
    (higher : rank human < rank divine) (bounded : canExceed human)
    (unbounded : ¬ canExceed divine) :
    human ≠ divine ∧ ¬ (∀ x y, rank x < rank y → canExceed x → canExceed y) := by
  exact ⟨fun eq => Nat.ne_of_lt higher (congrArg rank eq),
    fun transfer => unbounded (transfer human divine higher bounded)⟩

/-- The same subject can receive a created or uncreated formal measure
under two different habits. A shared faculty does not carry the argument
for a two-sided mean across that difference. -/
theorem a_shared_faculty_does_not_make_the_created_and_uncreated_measures_interchangeable
    {H S F : Type} (species : H → S) (faculty : H → F) (above admitsExcess : H → Prop)
    (gift study : H) (common : faculty gift = faculty study)
    (higher : above gift) (created : ¬ above study)
    (criterion : ∀ x y, species x = species y → (above x ↔ above y))
    (ordinary : admitsExcess study) (theological : ¬ admitsExcess gift) :
    species gift ≠ species study ∧ ¬ (∀ x y, faculty x = faculty y → (admitsExcess x ↔ admitsExcess y)) := by
  have difference := OneDivineObjectKnownUnderTwoAspects.the_same_faculty_can_be_perfected_by_two_specifically_distinct_habits
    species faculty above gift study common higher created criterion
  exact ⟨difference.2.1,fun transfer => theological ((transfer gift study common).2 ordinary)⟩

/-- The two human errors of hope concern the scope of what a person may
expect. The predicates concern particular goods, so this test introduces
no upper bound on the divine goodness itself. -/
theorem hoping_beyond_ones_condition_and_failing_to_hope_within_it_have_different_witnesses
    {G : Type} (fitting expects : G → Prop) (undue due : G)
    (presumes : expects undue ∧ ¬ fitting undue) (despairs : fitting due ∧ ¬ expects due) :
    (∃ g, expects g ∧ ¬ fitting g) ∧ (∃ g, fitting g ∧ ¬ expects g) ∧ undue ≠ due ∧
    ¬ (∀ g, expects g ↔ fitting g) :=
  ⟨⟨undue,presumes⟩,⟨due,despairs⟩,fun eq => presumes.2 (eq ▸ despairs.1),
    fun rule => presumes.2 ((rule undue).1 presumes.1)⟩

/-- Boethius also lists the fourth logically possible combination. The
elimination requires ruling out that combination in addition to excluding
the Nestorian and Eutychian positions. Each Boolean means "two" as
opposed to "one" within the stipulated comparison. -/
theorem excluding_the_two_named_errors_alone_leaves_a_fourth_pairing_of_person_and_nature
    (twoPersons twoNatures : Bool)
    (againstNestorius : ¬ (twoPersons = true ∧ twoNatures = true))
    (againstEutyches : ¬ (twoPersons = false ∧ twoNatures = false)) :
    ((twoPersons = false ∧ twoNatures = true) ∨ (twoPersons = true ∧ twoNatures = false)) ∧
    (¬ (twoPersons = true ∧ twoNatures = false) → twoPersons = false ∧ twoNatures = true) := by
  cases twoPersons <;> cases twoNatures <;> simp_all

/-- An application of the earlier account of distinct rational hypostases
to the personal distinction at issue in the Christological illustration. Given
one person, two such distinct personal bearers are ruled out. -/
theorem confessing_one_person_excludes_a_second_distinct_rational_hypostasis
    {H P : Type} (word proposed : H) (personOf : H → P) (subjectOf : P → H)
    (rational : H → Prop) (recovers : ∀ x, rational x → subjectOf (personOf x) = x)
    (first : rational word) (second : rational proposed) (one : personOf word = personOf proposed) :
    word = proposed := by
  apply Classical.byContradiction
  intro different
  exact OneSubjectOfTheGospelPredicates.two_rational_hypostases_would_introduce_two_persons_into_the_confession
    word proposed personOf subjectOf rational recovers first second different one

/-- Each step towards the divine exemplar improves the act in the
respect Aquinas specifies. An increase along two such steps can still
leave the third act short of the entire measure. -/
theorem progress_toward_the_divine_measure_can_improve_an_act_while_leaving_it_short_of_that_measure
    {A : Type} (nearer : A → A → Prop) (worth : A → Nat) (short excessive : A → Prop)
    (first middle later : A) (one : nearer first middle) (two : nearer middle later)
    (perfection : ∀ x y, nearer x y → worth x < worth y)
    (stillShort : short later) (excludes : ∀ x, short x → ¬ excessive x) :
    worth first < worth later ∧ short later ∧ ¬ excessive later :=
  ⟨Nat.lt_trans (perfection _ _ one) (perfection _ _ two),stillShort,excludes later stillShort⟩

/-- The final reply expressly refers back to the preceding article's
account of opposed judgments. One person can understand both opinions,
and the object fixes which affirmation or denial of a given predicate
agrees with the fact. No amount of trust is inferred from this comparison. -/
theorem understanding_two_opposed_confessions_does_not_make_both_verdicts_true_about_christ
    {C : Type} (understands : C → Prop) (affirming denying : C) (both : understands affirming ∧ understands denying)
    (onePerson : Bool) (confession : onePerson = true) :
    (understands affirming ∧ understands denying) ∧ true = onePerson ∧ ¬ false = onePerson := by
  have assessment := TheTruthOfJudgmentAndTheTwoOfficesOfPrudence.jointly_understood_contraries_do_not_make_opposed_judgments_jointly_true
    understands affirming denying both onePerson
  exact ⟨assessment.1,confession.symm,fun denied => assessment.2.1 ⟨confession.symm,denied⟩⟩

end Aquinas.TheUncreatedMeasureAndTheConfessionOfTwoNatures
