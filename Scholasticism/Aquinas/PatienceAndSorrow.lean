import Scholasticism.Aquinas.ScaleAndProportion

namespace Aquinas.PatienceAndSorrow

/-- II-II.136.1, co.. Patience bears an evil for a good which disordered sorrow would lead the agent to abandon. -/
theorem patience_preserves_a_rational_good_by_resisting_displacing_sorrow
    {A : Type}
    (bearsSorrowForGood maintainsRationalGood goodAct : A → Prop)
    (endurance : A)
    (endOfAction : bearsSorrowForGood endurance)
    (resistance : ∀ a, bearsSorrowForGood a → maintainsRationalGood a)
    (virtue : ∀ a, maintainsRationalGood a → goodAct a) :
    goodAct endurance := virtue endurance (resistance endurance endOfAction)

/-- II-II.136.2, co.. Aquinas’s comparison of patience with justice reuses the earlier contrast between preserving and producing right order. -/
theorem a_virtue_constituting_good_uses_a_more_direct_route_than_removing_an_obstacle
    {V : Type}
    (producesRightOrder protectsRightOrder : V → Prop)
    (priorInOrder : V → V → Prop)
    (justice patience : V)
    (productive : producesRightOrder justice)
    (preservative : protectsRightOrder patience)
    (principle : ∀ v w, producesRightOrder v → protectsRightOrder w → priorInOrder v w) :
    priorInOrder justice patience := Aquinas.CourageAndReason.producing_the_good_of_order_and_preserving_it_have_different_priority producesRightOrder protectsRightOrder priorInOrder justice patience productive preservative principle

/-- II-II.136.3, co.. Aquinas combines the theological claim concerning preference for the good of grace with Romans 5 on the gift of charity. -/
theorem patience_ordered_to_grace_depends_on_charity_in_the_articles_argument
    {P : Type}
    (prefersGraceThroughLoss hasCharity aidedByGrace : P → Prop)
    (person : P)
    (preference : prefersGraceThroughLoss person)
    (love : ∀ p, prefersGraceThroughLoss p → hasCharity p)
    (gift : ∀ p, hasCharity p → aidedByGrace p) :
    aidedByGrace person := gift person (love person preference)

/-- II-II.136.4, co.. Patience can be exercised in lesser adversity as well as in fortitude’s proper matter of mortal danger. -/
theorem patience_extends_beyond_the_proper_subject_of_fortitude
    {A : Type}
    (requiresPatience mortalDanger : A → Prop)
    (hardship : A)
    (difficulty : requiresPatience hardship)
    (lesser : ¬ mortalDanger hardship) :
    ¬ (∀ a, requiresPatience a → mortalDanger a) := Aquinas.PartsOfFortitude.patience_can_extend_to_hardships_outside_mortal_danger requiresPatience mortalDanger hardship difficulty lesser

/-- II-II.136.5, co.. Longanimity concerns hope for a distant good, while patience has a further relation to it through sorrow at the delay. -/
theorem delay_of_a_hoped_for_good_can_generate_a_sorrow_to_be_borne
    {A : Type}
    (delaysDesiredGood givesRiseToSorrow callsForPatience : A → Prop)
    (waiting : A)
    (distance : delaysDesiredGood waiting)
    (sorrow : ∀ a, delaysDesiredGood a → givesRiseToSorrow a)
    (bearing : ∀ a, givesRiseToSorrow a → callsForPatience a) :
    callsForPatience waiting := bearing waiting (sorrow waiting distance)

end Aquinas.PatienceAndSorrow
