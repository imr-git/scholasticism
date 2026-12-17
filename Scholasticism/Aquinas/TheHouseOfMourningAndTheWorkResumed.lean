import Scholasticism.Aquinas.MoralSorrowValue
import Scholasticism.Aquinas.TheBurdenAndTheHopeOfForgiveness
import Scholasticism.Aquinas.TheUnwelcomeTaskAndTheWorkOfRelief

namespace Aquinas.TheHouseOfMourningAndTheWorkResumed

/-- Aversion to an evil already present cannot annul its presence at
that instant. It can motivate action that changes what comes next. -/
theorem repelling_an_evil_later_is_consistent_with_its_presence_when_grief_arises
    {T : Type} (now later : T) (present repelled : T → Prop)
    (already : present now) (succeeded : repelled later) (removed : ∀ t, repelled t → ¬ present t) :
    (present now ∧ ¬ repelled now) ∧ (repelled later ∧ ¬ present later) ∧ now ≠ later := by
  have ended := removed later succeeded
  exact ⟨⟨already,fun h => removed now h already⟩,⟨succeeded,ended⟩,fun e => ended (e ▸ already)⟩

/-- Paul rejoices in the penitential effect for the Corinthians.
Another kind of sorrow may lack this fruit; sorrow alone is
insufficient to account for the apostle's joy. -/
theorem the_apostles_reason_for_rejoicing_selects_the_sorrow_that_leads_to_repentance
    {T : Type} (penitent other : T) (grieves grievesAtSin rejects directed groundsJoy : T → Prop)
    (first : grieves penitent ∧ grievesAtSin penitent) (second : grieves other ∧ ¬ directed other)
    (turns : ∀ t, grievesAtSin t → rejects t) (amends : ∀ t, rejects t → directed t)
    (reason : ∀ t, groundsJoy t ↔ directed t) :
    (grieves penitent ∧ groundsJoy penitent) ∧ ¬ (∀ t, grieves t → groundsJoy t) := by
  have fruit := MoralSorrowValue.sorrow_works_toward_repentance grievesAtSin rejects directed penitent first.2 turns amends
  exact ⟨⟨first.1,(reason penitent).2 fruit⟩,fun all => second.2 ((reason other).1 (all other second.1))⟩

/-- A visit to a house of mourning recalls the common end. The
occasion of harm is the person's attachment to created goods,
not an intrinsic badness in the temporal good one relinquishes. -/
theorem the_house_of_mourning_can_loosen_attachment_to_a_temporal_good_that_remains_good
    {T : Type} (visit : T) (reminds considers loosens : T → Prop)
    (occasion : reminds visit) (learns : ∀ t, reminds t → considers t)
    (corrects : ∀ t, considers t → loosens t) (intrinsicallyBad : Prop) (good : ¬ intrinsicallyBad) :
    (considers visit ∧ loosens visit) ∧ ¬ (loosens visit → intrinsicallyBad) := by
  have reflects := learns visit occasion
  have change := corrects visit reflects
  exact ⟨⟨reflects,change⟩,fun all => good (all change)⟩

/-- Sirach's restriction to overwhelming grief is Aquinas's exegesis.
Under the conditions of I-II.37.2 two equally burdened agents can differ
on the further movement of flight from the evil. -/
theorem an_overwhelming_grief_that_prevents_flight_and_a_grief_that_spurs_it_are_consistent
    {T : Type} (able overcome : T) (burdened hopes overwhelmed seeks : T → Prop)
    (first : burdened able ∧ hopes able) (second : burdened overcome ∧ overwhelmed overcome)
    (motive : ∀ t, burdened t → hopes t → seeks t)
    (extinguishes : ∀ t, overwhelmed t → ¬ hopes t) (needs : ∀ t, seeks t → hopes t) :
    (seeks able ∧ ¬ seeks overcome) ∧ ¬ (∀ t, burdened t → ¬ seeks t) := by
  have split := TheBurdenAndTheHopeOfForgiveness.the_availability_of_hope_distinguishes_two_responses_to_a_present_burden
    able overcome burdened hopes overwhelmed seeks first second motive extinguishes needs
  exact ⟨⟨split.1.2,split.2.2⟩,fun all => all able first.1 split.1.2⟩

/-- The comparison holds the undertaking fixed. A positive added
burden counts against choosing it and in favor of avoiding it.
The two reasons for flight remain distinguishable. -/
theorem an_added_reason_to_avoid_an_evil_also_makes_the_same_course_less_eligible
    (worth evil sorrow : Nat) (harm : 0 < evil) (burden : 0 < sorrow) (withinWorth : sorrow ≤ worth) :
    (worth - sorrow < worth ∧ evil < evil + sorrow) ∧
      (0 < evil ∧ 0 < sorrow) := by omega

/-- At one sitting the person grieves at doing the work, at another
at having stopped. The latter can make the same worker apply himself
more eagerly to the work on resuming it. -/
theorem grief_at_ceasing_work_can_strengthen_the_distinct_act_of_resuming_it
    {T : Type} (unwelcome resumed : T) (grievesAtDoing grievesAtStopping : T → Prop)
    (effort ordinary : T → Nat) (performance : Nat → Nat)
    (dislikes : grievesAtDoing unwelcome) (misses : grievesAtStopping resumed)
    (reluctance : ∀ t, grievesAtDoing t → effort t < ordinary t)
    (renewed : ∀ t, grievesAtStopping t → ordinary t < effort t)
    (execution : ∀ m n, m < n → performance m < performance n) :
    performance (effort unwelcome) < performance (ordinary unwelcome) ∧
    performance (ordinary resumed) < performance (effort resumed) ∧ unwelcome ≠ resumed := by
  have first := TheUnwelcomeTaskAndTheWorkOfRelief.grief_at_the_work_itself_can_reduce_its_performance_through_the_will
    unwelcome grievesAtDoing effort ordinary performance dislikes reluctance execution
  have second := renewed resumed misses
  exact ⟨first.2,execution _ _ second,fun e => Nat.lt_asymm (e ▸ first.1) second⟩

end Aquinas.TheHouseOfMourningAndTheWorkResumed
