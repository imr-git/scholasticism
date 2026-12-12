import Scholasticism.Aquinas.MoralPassions
import Scholasticism.Aquinas.RationalChoice
import Scholasticism.Aquinas.VitalPowers

namespace Aquinas.TheArduousAndTheSimplyDesirable

/-- I–II.23.1 arg. 1 and ad 1 with I.81.2. The irascible power removes an obstacle for the sake of a concupiscible end. Joy or sorrow at the end does not settle the faculty of the preceding struggle. -/
theorem overcoming_an_obstacle_can_issue_in_joy_without_making_the_struggle_an_act_of_the_same_power {Episode Power Thing : Type}
    (obstacle food : Thing)
    (irascible concupiscible : Power)
    (struggle repose : Episode)
    (blocks : Thing → Thing → Prop)
    (seeks removes : Power → Thing → Prop)
    (defends : Power → Power → Prop)
    (follows : Episode → Episode → Prop)
    (faculty : Episode → Power)
    (hindrance : blocks obstacle food)
    (inclination : seeks concupiscible food)
    (combat : removes irascible obstacle)
    (service : ∀ x y p q, blocks x y → seeks p y → removes q x → defends q p)
    (result : follows repose struggle)
    (initial : faculty struggle = irascible)
    (finalAct : faculty repose = concupiscible)
    (different : irascible ≠ concupiscible) :
    defends irascible concupiscible ∧ ¬ (∀ e f, follows f e → faculty e = faculty f) := by
  have protective := Aquinas.Prima.removing_an_obstacle_serves_the_concupiscible_end Thing Power obstacle food irascible concupiscible blocks seeks removes defends hindrance inclination combat service
  exact ⟨protective, fun rule => different (initial.symm.trans ((rule _ _ result).trans finalAct))⟩

/-- I–II.23.1 arg. 2 and ad 2. The gloss on the leaven distributes three activities. The attribution concerning vice can name the irascible struggle against what is hated while leaving hatred proper in concupiscible appetite. -/
theorem hatred_of_a_vice_can_motivate_opposition_to_it_without_becoming_that_act_of_opposition {Episode Object : Type}
    (hatred opposition : Episode)
    (vice : Object)
    (hates fights : Episode → Object → Prop)
    (concupiscible irascible : Episode → Prop)
    (motivates : Episode → Episode → Prop)
    (aversion : hates hatred vice)
    (combat : fights opposition vice)
    (link : motivates hatred opposition)
    (properHatred : ∀ e x, hates e x → concupiscible e)
    (properCombat : ∀ e x, fights e x → irascible e)
    (division : ∀ e, concupiscible e → ¬ irascible e) :
    concupiscible hatred ∧ irascible opposition ∧ hatred ≠ opposition ∧ ¬ (∀ a b, motivates a b → irascible b → irascible a) := by
  have first := properHatred _ _ aversion
  have second := properCombat _ _ combat
  exact ⟨first, second, fun eq => division _ first (eq ▸ second), fun claim => division _ first (claim _ _ link second)⟩

/-- I–II.23.1 arg. 3, co. and ad 3 with I.77.3. A good as pleasant and the same good as difficult to obtain are one thing under different formal objects. The analogy with sight and hearing tests the criterion. -/
theorem two_powers_can_refer_to_the_same_good_under_aspects_that_distinguish_their_acts {Aspect Power Thing : Type}
    (simple arduous : Power)
    (pleasant difficult : Aspect)
    (food : Thing)
    (formalObject : Power → Aspect)
    (concerns : Power → Thing → Prop)
    (first : formalObject simple = pleasant)
    (second : formalObject arduous = difficult)
    (aspects : pleasant ≠ difficult)
    (oneGood : concerns simple food ∧ concerns arduous food) :
    simple ≠ arduous ∧ (∃ g, concerns simple g ∧ concerns arduous g) ∧ ¬ (∀ x y g, concerns x g → concerns y g → x = y) := by
  have distinct := Aquinas.Prima.formal_objects_distinguish_sight_and_hearing Power Aspect simple arduous pleasant difficult formalObject first second aspects
  exact ⟨distinct, ⟨_, oneGood⟩, fun rule => distinct (rule _ _ _ oneGood.1 oneGood.2)⟩

/-- I–II.23.1 s.c. and co. Genera of acts follow distinct powers. Further differences within a common formal object can divide species inside one power, so the converse implication fails. -/
theorem a_difference_of_power_divides_genera_while_acts_of_the_same_power_can_still_differ_in_species {Episode Genus Power Species : Type}
    (love desire hope : Episode)
    (faculty : Episode → Power)
    (species : Episode → Species)
    (genus : Species → Genus)
    (order : Power → Genus)
    (division : ∀ a, genus (species a) = order (faculty a))
    (separation : ∀ p q, order p = order q → p = q)
    (one : faculty love = faculty desire)
    (two : faculty desire ≠ faculty hope)
    (specified : species love ≠ species desire) :
    genus (species love) = genus (species desire) ∧ genus (species desire) ≠ genus (species hope) ∧ species desire ≠ species hope ∧ ¬ (∀ x y, faculty x = faculty y → species x = species y) := by
  have shared := (division love).trans ((congrArg order one).trans (division desire).symm)
  have different : genus (species desire) ≠ genus (species hope) := fun same => two (separation _ _ ((division desire).symm.trans (same.trans (division hope))))
  exact ⟨shared, different, fun same => different (congrArg genus same), fun rule => specified (rule _ _ one)⟩

/-- I–II.23.1 arg. 2 read with Jerome on Matthew 13:33. The three measures support more than one proposed application in the commentary. The moral reading may supply an instance for disputation without establishing by itself a unique referent of the three measures. -/
theorem a_threefold_parable_can_admit_a_moral_reading_without_uniquely_fixing_a_division_of_powers {Reading Sign : Type}
    (moral trinitarian : Reading)
    (measures : Sign)
    (applies : Reading → Sign → Prop)
    (concernsPowers : Reading → Prop)
    (moralReading : applies moral measures)
    (otherReading : applies trinitarian measures)
    (faculties : concernsPowers moral)
    (otherSubject : ¬ concernsPowers trinitarian) :
    (∃ r, applies r measures ∧ concernsPowers r) ∧ moral ≠ trinitarian ∧ ¬ (∀ r, applies r measures → concernsPowers r) ∧ ¬ (∀ r, applies r measures → r = moral) := by
  have different : moral ≠ trinitarian := fun eq => otherSubject (eq ▸ faculties)
  exact ⟨⟨moral, moralReading, faculties⟩, different, fun every => otherSubject (every _ otherReading), fun unique => different (unique _ otherReading).symm⟩

end Aquinas.TheArduousAndTheSimplyDesirable
