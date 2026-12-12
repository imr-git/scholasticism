import Scholasticism.Lombard.BaptismalFormAndReceptionArguments
import Scholasticism.Aquinas.TertiaBaptismalReception

namespace Aquinas.TheFruitOfTheEarlierBaptism

/-- III.69.10 s.c., Augustine De baptismo I.12.18 and Lombard IV.4 c.2. One held baptism whose effect was originally impeded comes to bear fruit at conversion. The failure and later efficacy distinguish the two times and exclude repeating the rite as the source of that change. -/
theorem augustines_original_baptism_can_begin_to_profit_the_recipient_at_a_distinct_time {Rite Stage : Type}
    (first later : Stage)
    (baptism : Rite)
    (held fruit : Stage → Rite → Prop)
    (insincere sincere repeated : Stage → Prop)
    (received : held first baptism)
    (retained : held later baptism)
    (feigning : insincere first)
    (barrier : ∀ t, insincere t → ¬ fruit t baptism)
    (conversion : sincere later)
    (goodFaith : ∀ t, held t baptism → sincere t → fruit t baptism)
    (oneRite : ∀ t, held t baptism → ¬ repeated t) :
    (first ≠ later ∧ ¬ repeated later) ∧ ¬ (∀ t, held t baptism → fruit t baptism) ∧ fruit later baptism := by
  have result := Lombard.when_sincerity_removes_the_impediment_the_same_baptism_can_bear_its_fruit_without_repetition first later baptism held insincere sincere fruit repeated received retained feigning barrier conversion goodFaith oneRite
  exact ⟨⟨result.2.2,result.2.1.2.2⟩,fun rule => result.1.2 (rule _ result.1.1),result.2.1.2.1⟩

/-- III.69.10 arg. 1 and ad 1. Aquinas locates the sacrament among the works of God, whereas an unmeritorious work of the recipient is a human act. The argument from a dead work requires substituting one work for the other. -/
theorem absence_of_charity_in_a_recipient_does_not_make_the_sacrament_a_dead_human_work {Work : Type}
    (rite humanChoice : Work)
    (divineWork deadHumanWork : Work → Prop)
    (divine : divineWork rite)
    (disordered : deadHumanWork humanChoice)
    (distinction : ∀ w, divineWork w → ¬ deadHumanWork w) :
    ¬ deadHumanWork rite ∧ rite ≠ humanChoice := by
  have living := distinction _ divine
  exact ⟨living,fun h => living (h.symm ▸ disordered)⟩

/-- III.69.10 arg. 2, co. and ad 2. Aquinas compares the blocked motion of a heavy body whose form remains. The two times exhibit a retained character and distinct effects. Penance has a causal role by removing what prevented baptism from having its own effect. -/
theorem repentance_can_remove_the_impediment_to_an_already_retained_baptismal_character {Stage : Type}
    (first later : Stage)
    (mark impediment effect : Stage → Prop)
    (initialMark : mark first)
    (barrier : impediment first)
    (blocked : ∀ s, impediment s → ¬ effect s)
    (retained : mark later)
    (penance : ¬ impediment later)
    (causal : ∀ s, mark s → ¬ impediment s → effect s) :
    (mark first ∧ ¬ effect first) ∧ (mark later ∧ effect later) ∧ first ≠ later := by
  have no := blocked _ barrier
  have yes := Aquinas.Tertia.a_persistent_character_allows_the_effect_to_follow_when_an_obstacle_ceases Stage later mark impediment effect retained penance causal
  exact ⟨⟨initialMark,no⟩,⟨retained,yes⟩,fun h => no (h.symm ▸ yes)⟩

/-- III.69.10 ad 2. The hour and the instant *in* baptism are included in Augustine’s reckoning. An inclusive cutoff covers that instant and all earlier instants. It admits no fault committed even one instant later. The natural numbers express only this temporal order. -/
theorem the_baptismal_cutoff_in_augustines_list_includes_the_instant_of_reception (reception : Nat) :
    (∀ t, t < reception → t ≤ reception) ∧ reception ≤ reception ∧
      ¬ reception + 1 ≤ reception := by
  exact ⟨fun _ h => Nat.le_of_lt h, Nat.le_refl _, Nat.not_succ_le_self _⟩

/-- III.69.10 arg. 3 and ad 3. The objection moves from a later sin to failure of the total effect of baptism. Aquinas places such a sin outside what that baptism remits, and distinguishes remission by penance from removal of the whole temporal debt in baptism. -/
theorem a_later_fault_can_be_remitted_by_penance_outside_the_scope_of_the_prior_baptism {Fault : Type}
    (laterFault : Fault)
    (subsequent remittedByPenance remittedByBaptism : Fault → Prop)
    (late : subsequent laterFault)
    (restored : remittedByPenance laterFault)
    (cutoff : ∀ f, subsequent f → ¬ remittedByBaptism f) :
    remittedByPenance laterFault ∧ ¬ remittedByBaptism laterFault ∧ ¬ (∀ f, remittedByPenance f → remittedByBaptism f) := by
  have outside := cutoff _ late
  exact ⟨restored,outside,fun rule => outside (rule _ restored)⟩

end Aquinas.TheFruitOfTheEarlierBaptism
