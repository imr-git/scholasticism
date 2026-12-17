import Batteries.Data.List.Basic
import Scholasticism.Aquinas.MoralAnger
import Scholasticism.Aquinas.TwoGroundsOfOpposition

namespace Aquinas.AngerReposeAndDifferenceOfSpecies

/-- I–II.23.3 arg. 1 and s.c. To say a faculty contains an opposed pair does not distribute the possession of a contrary to every passion in that faculty. -/
theorem a_faculty_can_have_opposed_movements_even_though_one_passion_of_that_faculty_has_no_contrary {Passion : Type}
    (fear daring anger : Passion)
    (within : Passion → Prop)
    (opposed : Passion → Passion → Prop)
    (fearIn : within fear)
    (daringIn : within daring)
    (angerIn : within anger)
    (pair : opposed fear daring)
    (noAngerOpposite : ∀ p, ¬ opposed anger p) :
    (∃ a, ∃ b, within a ∧ within b ∧ opposed a b) ∧ ¬ (∀ a, within a → ∃ b, opposed a b) := by
  exact ⟨⟨_, _, fearIn, daringIn, pair⟩, fun rule => (rule _ angerIn).elim (fun b hb => noAngerOpposite b hb)⟩

/-- I–II.23.3 arg. 2, arg. 3 and co. The two conceivable candidates fail by different requirements. The injury cannot be prevented by flight once present; an already attained good has ceased to be arduous to attain. -/
theorem neither_flight_from_a_past_injury_nor_struggle_for_an_already_possessed_good_supplies_a_contrary_to_anger {Episode Thing : Type}
    (injury good : Thing)
    (settled obtained preventable stillArduous : Thing → Prop)
    (oppositeByFlight oppositeByGood : Episode → Prop)
    (already : settled injury)
    (attained : obtained good)
    (past : ∀ x, settled x → ¬ preventable x)
    (rest : ∀ x, obtained x → ¬ stillArduous x)
    (flight : ∀ e, oppositeByFlight e → preventable injury)
    (counterpart : ∀ e, oppositeByGood e → stillArduous good) :
    ¬ (∃ e, oppositeByFlight e ∨ oppositeByGood e) := by
  rintro ⟨e, h | h⟩
  · exact past _ already (flight _ h)
  · exact rest _ attained (counterpart _ h)

/-- I–II.23.3 co. with I–II.46.1. The mere persistence of bad feeling does not give an irascible attack. Without an expectation of redress the injured person can remain in sorrow. -/
theorem sorrow_at_an_injury_can_persist_without_the_advance_against_it_characteristic_of_anger {Person : Type}
    (victim : Person)
    (injured sorrowful angry expectsRedress attacks : Person → Prop)
    (wrong : injured victim)
    (weighs : ∀ x, injured x → sorrowful x)
    (hope : ∀ x, angry x → expectsRedress x)
    (impossible : ¬ expectsRedress victim)
    (inAnger : ∀ x, attacks x → angry x) :
    sorrowful victim ∧ ¬ attacks victim ∧ ¬ (∀ x, injured x → angry x) := by
  have caseOfSorrow := Aquinas.MoralAnger.anger_requires_grief_and_prospective_redress injured sorrowful angry expectsRedress victim wrong weighs hope impossible
  exact ⟨caseOfSorrow.1, fun h => caseOfSorrow.2 (inAnger _ h), fun rule => caseOfSorrow.2 (rule _ wrong)⟩

/-- I–II.23.3 co. with Aristotle’s Rhetoric II.3. Distinguish absence after presence from the occurrence of a second positive passion. A sequence with no positive contrary is a countermodel to their identification. -/
theorem calming_down_can_be_a_cessation_of_anger_without_the_arrival_of_a_contrary_passion {Passion Stage : Type}
    (before after : Stage)
    (anger : Passion)
    (present : Stage → Passion → Prop)
    (contrary : Passion → Passion → Prop)
    (onset : present before anger)
    (quiet : ¬ present after anger)
    (noSecond : ∀ q, contrary anger q → ¬ present after q) :
    before ≠ after ∧ ¬ (∃ q, contrary anger q ∧ present after q) ∧ ¬ ((present before anger ∧ ¬ present after anger) → ∃ q, contrary anger q ∧ present after q) := by
  have absent : ¬ ∃ q, contrary anger q ∧ present after q := fun ⟨q, opp, occurs⟩ => noSecond _ opp occurs
  exact ⟨fun eq => quiet (eq ▸ onset), absent, fun rule => absent (rule ⟨onset, quiet⟩)⟩

/-- I–II.23.4 arg. 1, s.c. and co. The inclinational, moving and resting roles differentiate acts of a single faculty. Love can cause joy at attainment without itself becoming joy or an opponent of joy. -/
theorem one_good_can_be_loved_desired_and_enjoyed_in_three_different_relations {Object Passion Relation : Type}
    (love desire joy : Passion)
    (good : Object)
    (objectOf : Passion → Object)
    (role : Passion → Relation)
    (inclination motion repose : Relation)
    (leadsTo contrary : Passion → Passion → Prop)
    (common : objectOf love = good ∧ objectOf desire = good ∧ objectOf joy = good)
    (acts : role love = inclination ∧ role desire = motion ∧ role joy = repose)
    (stages : inclination ≠ motion ∧ motion ≠ repose ∧ inclination ≠ repose)
    (cause : leadsTo love joy)
    (compatible : ∀ x y, leadsTo x y → ¬ contrary x y) :
    (objectOf love = objectOf joy ∧ love ≠ joy ∧ ¬ contrary love joy) ∧ (love ≠ desire ∧ desire ≠ joy) := by
  have differentRole : ∀ a b, role a ≠ role b → a ≠ b := fun a b different eq => different (congrArg role eq)
  refine ⟨⟨common.1.trans common.2.2.symm, differentRole _ _ ?_, compatible _ _ cause⟩, differentRole _ _ ?_, differentRole _ _ ?_⟩
  · simpa only [acts.1, acts.2.2] using stages.2.2
  · simpa only [acts.1, acts.2.1] using stages.1
  · simpa only [acts.2.1, acts.2.2] using stages.2.1

/-- I–II.23.4 arg. 2–3. The objectors overlook the different way in which one agent moves or disposes its patient. Changing degree within one movement is distinct from acquiring a different relation to its end. -/
theorem equal_intensities_can_leave_inclination_motion_and_repose_formally_distinct {Object Passion : Type}
    (desire joy : Passion)
    (good : Object)
    (objectOf : Passion → Object)
    (degree : Passion → Nat)
    (moves rests : Passion → Prop)
    (sameObject : objectOf desire = good ∧ objectOf joy = good)
    (sameIntensity : degree desire = degree joy)
    (going : moves desire)
    (arrived : rests joy)
    (distinction : ∀ p, rests p → ¬ moves p) :
    desire ≠ joy ∧ ¬ (∀ p q, objectOf p = objectOf q → degree p = degree q → p = q) := by
  have distinct : desire ≠ joy := fun eq => distinction _ arrived (eq ▸ going)
  exact ⟨distinct, fun rule => distinct (rule _ _ (sameObject.1.trans sameObject.2.symm) sameIntensity)⟩

open Aquinas.MoralPassions

/-- I-II.23.4 co. The two lists are disjoint and exhaustive. Verifying that each list counts distinct elements rules out inflating the counts by duplication. -/
theorem the_six_and_five_lists_count_distinct_kinds_and_place_each_passion_on_one_side :
    concupiscibleKinds.Nodup ∧ irascibleKinds.Nodup ∧
    concupiscibleKinds.length + irascibleKinds.length = 11 ∧
    (∀ p : Passion, p ∈ concupiscibleKinds ↔ p ∉ irascibleKinds) := by
  obtain ⟨six, five, disjoint, _⟩ := Aquinas.MoralPassions.eleven_kinds
  exact ⟨by decide, by decide, by rw [six, five], disjoint⟩

end Aquinas.AngerReposeAndDifferenceOfSpecies
