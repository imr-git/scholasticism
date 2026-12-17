import Scholasticism.Aquinas.MoralCardinalVirtues
import Scholasticism.Aquinas.PrudenceInAction
import Scholasticism.Aquinas.PatienceAndSorrow

namespace Aquinas.TheChaffInTheWindAndTheWorkOfPatience

/-- Virtues counted as magnanimous because of the greatness of their
exercise can retain their respective principal matters. -/
theorem greatness_in_two_virtuous_exercises_does_not_identify_their_principal_matters
    {A M : Type} (great : A → Prop) (matter : A → M) (generous brave : A)
    (first : great generous) (second : great brave) (different : matter generous ≠ matter brave) :
    great generous ∧ great brave ∧ ¬ (∀ x y, great x → great y → matter x = matter y) :=
  ⟨first,second,fun same => different (same generous brave first second)⟩

/-- Humility's guarding function can be necessary for retaining virtuous
acts performed in two distinct matters. Their common condition for
stability does not abolish that difference in matter. -/
theorem one_condition_for_keeping_good_works_stable_can_support_two_distinct_fields_of_virtue
    {A M : Type} (retained humble : A → Prop) (matter : A → M) (first second : A)
    (guards : ∀ a, retained a → humble a) (a : retained first) (b : retained second)
    (contrast : matter first ≠ matter second) :
    (humble first ∧ humble second) ∧ ¬ (∀ x y, humble x → humble y → matter x = matter y) :=
  ⟨⟨guards first a,guards second b⟩,fun collapse => contrast (collapse first second (guards first a) (guards second b))⟩

/-- Bringing a work through trial to completion and constituting its
right order in the first place are distinct respects of priority. -/
theorem the_perfecting_work_of_patience_can_accompany_the_direct_priority_of_justice
    {V : Type} (establishes protects completes : V → Prop) (prior : V → V → Prop) (justice patience : V)
    (constitutes : establishes justice) (preserves : protects patience) (perfects : completes patience)
    (comparison : ∀ v w, establishes v → protects w → prior v w) :
    completes patience ∧ prior justice patience ∧ ¬ (∀ w, completes w → ¬ prior justice w) := by
  have order := PatienceAndSorrow.a_virtue_constituting_good_uses_a_more_direct_route_than_removing_an_obstacle
    establishes protects prior justice patience constitutes preserves comparison
  exact ⟨perfects,order,fun all => all patience perfects order⟩

/-- The broad office of good practical reasoning includes counsel and
judgment. The more determinate imperative office is still missing if the
agent stops short of applying the judgment. -/
theorem counsel_and_judgment_under_the_broad_heading_of_prudence_do_not_suffice_for_its_principal_act :
    ¬ (∀ p : PrudenceInAction.PracticalProcess, p.counselled → p.judged → PrudenceInAction.Applied p) := by
  obtain ⟨p,counsel,judgment,stopped⟩ := PrudenceInAction.sound_deliberation_and_judgment_can_stop_before_command
  exact fun all => stopped (all p counsel judgment)

/-- Courage in its special matter exemplifies the broader account of
firmness. A further ordinary hardship supplies a counterexample to
making the converse inclusion universal. -/
theorem firmness_outside_mortal_danger_keeps_the_broad_and_special_senses_of_courage_apart
    {A : Type} (danger firm difficult exampleOfFirmness : A → Prop) (trial daily : A)
    (risk : danger trial) (steadfast : firm trial) (serious : ∀ x, danger x → difficult x)
    (criterion : ∀ x, difficult x → firm x → exampleOfFirmness x)
    (ordinary : exampleOfFirmness daily ∧ ¬ danger daily) :
    (danger trial ∧ exampleOfFirmness trial) ∧ ¬ (∀ x, exampleOfFirmness x → danger x) := by
  have firmTrial := MoralCardinalVirtues.special_case_exemplifies_wider_fortitude
    danger firm difficult exampleOfFirmness trial risk steadfast serious criterion
  exact ⟨⟨risk,firmTrial⟩,fun all => ordinary.2 (all daily ordinary.1)⟩

end Aquinas.TheChaffInTheWindAndTheWorkOfPatience
