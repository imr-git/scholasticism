import Scholasticism.Aquinas.MoralVirtueConnection

namespace Aquinas.TwoOrdersOfEndsAndTheNeedForCharity

/-- I-II.65.2, arg. 1, co. and ad 1. A disposition shared with a person
who lacks charity cannot by itself be sufficient for goodness without qualification. -/
theorem a_shared_acquired_disposition_need_not_make_its_bearer_good_without_qualification
    {P : Type} (acquired charity good : P → Prop) (person : P)
    (training : acquired person) (absence : ¬ charity person)
    (love : ∀ p, good p → charity p) :
    acquired person ∧ ¬ good person ∧ ¬ (∀ p, acquired p → good p) := by
  have limit : ¬ good person := fun h => absence (love person h)
  exact ⟨training, limit, fun h => limit (h person training)⟩

/-- I-II.65.2, arg. 2, co. and ad 2. The human acts from which a lower
habit can be acquired cannot confer the habit measured by the higher end. -/
theorem a_habit_acquired_for_a_particular_end_and_a_habit_ordered_beyond_human_power_are_distinct
    {H : Type} (acquired natural higher : H → Prop) (civic infused : H)
    (training : acquired civic) (given : higher infused) (beyond : ¬ natural infused)
    (limit : ∀ h, acquired h → natural h) :
    acquired civic ∧ higher infused ∧ ¬ acquired infused ∧ civic ≠ infused := by
  obtain ⟨endOfHabit,notAcquired⟩ := MoralVirtueOrigins.practice_cannot_exceed_the_measure_of_its_principle
    acquired natural higher infused given beyond limit
  exact ⟨training,endOfHabit,notAcquired,fun eq => notAcquired (eq ▸ training)⟩

/-- I-II.65.2, arg. 3, co. and ad 3. The necessary dependence extends from
infused virtue through prudence to charity. The converse would be a different argument. -/
theorem the_dependence_of_infused_prudence_on_charity_reaches_every_virtue_requiring_it
    {P V : Type} (virtue : P → V → Prop) (prudent rightUltimate charity : P → Prop)
    (person : P) (field : V) (choice : ∀ p v, virtue p v → prudent p)
    (principle : ∀ p, prudent p → rightUltimate p) (endInLove : ∀ p, rightUltimate p → charity p) :
    (virtue person field → charity person) ∧ (¬ charity person → ∀ v, ¬ virtue person v) := by
  have needed : ∀ v, virtue person v → charity person := fun v given =>
    MoralVirtueConnection.the_completely_virtuous_end_requires_charity (fun p => virtue p v)
      prudent rightUltimate charity person given (fun p => choice p v) principle endInLove
  exact ⟨needed field,fun absent v given => absent (needed v given)⟩

/-- I-II.65.2 s.c. John's saying excludes spiritual life in the absence of
love. Augustine's account of virtue as that by which one lives well must
be taken in the relevant order for this inference. -/
theorem virtue_which_perfects_spiritual_life_requires_the_love_by_which_one_passes_from_death
    (perfect spirituallyAlive loves : Prop) (augustine : perfect → spirituallyAlive)
    (john : ¬ loves → ¬ spirituallyAlive) : ¬ loves → ¬ perfect :=
  fun missing held => john missing (augustine held)

/-- I-II.65.2 co. The comparison with noncontradiction concerns dependence
on a first principle. Mastery of a restricted field need not yield the corresponding
orientation to the unqualified end. -/
theorem an_order_to_a_particular_end_does_not_settle_the_order_to_the_last_end :
    ∃ (inAnOrder wellDirected : Bool → Prop), (∀ e, inAnOrder e → wellDirected e) ∧
      (∃ e, inAnOrder e ∧ wellDirected e) ∧ ¬ (∀ e, wellDirected e) := by
  exact ⟨(· = true),(· = true),fun _ h => h,⟨true,rfl,rfl⟩,fun all => Bool.noConfusion (all false)⟩

/-- I-II.65.2 s.c., Leonine apparatus. Direction by charity suffices for
the usual conclusion when the directing charity belongs to the agent. -/
theorem the_reading_about_direction_by_charity_requires_its_internal_principle
    {S : Type} (perfect directed loves : S → Prop)
    (spiritualEnd : ∀ s, perfect s → directed s)
    (internalPrinciple : ∀ s, directed s → loves s) :
    (∀ s, perfect s → loves s) ∧ (∀ s, ¬ loves s → ¬ perfect s) := by
  have needed : ∀ s, perfect s → loves s := fun s h => internalPrinciple s (spiritualEnd s h)
  exact ⟨needed,fun s missing h => missing (needed s h)⟩

end Aquinas.TwoOrdersOfEndsAndTheNeedForCharity
