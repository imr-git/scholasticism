import Scholasticism.Aquinas.TheHeartTheBonesAndTheMotionOfLife
import Scholasticism.Aquinas.MoralSorrowRemedies
import Scholasticism.Aquinas.TheFluteAndTheContraryRest

namespace Aquinas.AfterTheBathAndAfterSleep

/-- Aquinas's first route concerns a bodily motion opposed to grief.
It requires a restoration that actually counters the obstruction.
The qualification permits a treatment which did not restore on this occasion. -/
theorem restoring_vital_motion_opposes_the_bodily_obstruction_in_the_account_of_sorrow
    {T R : Type} (loss : T) (remedy : R)
    (grieves withdraws obstructs affected harms : T → Prop)
    (restores : R → Prop) (counters eases : R → T → Prop)
    (grief : grieves loss) (retreat : ∀ t, grieves t → withdraws t)
    (contraction : ∀ t, withdraws t → obstructs t) (opposition : ∀ t, obstructs t → harms t)
    (embodied : ∀ t, harms t → affected t) (restoration : restores remedy)
    (repair : ∀ r t, restores r → obstructs t → counters r t)
    (effect : ∀ r t, counters r t → eases r t) :
    (harms loss ∧ affected loss) ∧ (counters remedy loss ∧ eases remedy loss) := by
  have account := TheHeartTheBonesAndTheMotionOfLife.sorrow_harms_the_organism_on_the_hypothesis_that_withdrawal_obstructs_its_vital_motion
    loss grieves withdraws obstructs affected harms grief retreat contraction opposition embodied
  have counteracts := repair remedy loss restoration account.1.2
  exact ⟨account.2,counteracts,effect remedy loss counteracts⟩

/-- The second route passes through the felt good of a suitable bodily
disposition. The disposition and its apprehension are separate premises. -/
theorem bodily_restoration_can_supply_a_good_perceived_by_the_mourner
    {T : Type} (m : MoralSorrowRemedies.Account T) (after : T) (restores perceived : T → Prop)
    (restored : restores after) (known : perceived after)
    (fitting : ∀ t, restores t → perceived t → m.pleasant t) :
    m.pleasant after ∧ m.relievesSorrow after :=
  ⟨fitting after restored known,
    MoralSorrowRemedies.restoration_and_pleasure m restores perceived restored known fitting⟩

/-- A single mourner reports unequal outcomes. The strict comparison
is ordinal. The account of the bath's name imposes no premise about
the intensity of the grief after bathing. -/
theorem the_bath_left_augustine_as_grieved_as_before_while_sleep_brought_partial_relief
    {T : Type} (before bath waking : T) (grief : T → Nat)
    (unchanged : grief bath = grief before) (eased : grief waking < grief bath)
    (remaining : 0 < grief waking) :
    (grief bath = grief before ∧ 0 < grief waking ∧ grief waking < grief before) ∧
      ¬ (∀ t, t = bath ∨ t = waking → grief t < grief before) := by
  refine ⟨⟨unchanged,remaining,by omega⟩,?_⟩
  intro uniform
  have failed := uniform bath (Or.inl rfl)
  omega

/-- The earlier attention argument explains the incompatibility of sleep
with an act of contemplation at that time. Each can ease grief on its occasion. -/
theorem remedies_that_preclude_one_another_at_a_time_can_share_an_effect
    {T : Type} (night meditation : T) (sleeps rests attentive contemplates relieves : T → Prop)
    (asleep : sleeps night) (sleepRest : ∀ t, sleeps t → rests t)
    (unavailable : ∀ t, rests t → ¬ attentive t) (needs : ∀ t, contemplates t → attentive t)
    (awake : contemplates meditation) (sleepHelps : ∀ t, sleeps t → relieves t)
    (truthHelps : ∀ t, contemplates t → relieves t) :
    (¬ contemplates night ∧ ¬ sleeps meditation) ∧
      (relieves night ∧ relieves meditation) ∧ night ≠ meditation := by
  have conflict := TheFluteAndTheContraryRest.a_welcome_competing_activity_can_exclude_the_attention_needed_for_an_argument
    night sleeps rests attentive contemplates asleep sleepRest unavailable needs
  exact ⟨⟨conflict.2.1,fun h => unavailable meditation (sleepRest meditation h) (needs meditation awake)⟩,
    ⟨sleepHelps night asleep,truthHelps meditation awake⟩,fun e => conflict.2.1 (e ▸ awake)⟩

/-- A good disposition in a member can return to the principle of
motion. Being applied externally by itself supplies no such conclusion. -/
theorem an_outward_treatment_reaches_the_heart_through_the_good_disposition_it_produces
    {T : Type} (effective ineffective : T) (outward disposes reachesHeart : T → Prop)
    (first : outward effective ∧ disposes effective) (second : outward ineffective ∧ ¬ reachesHeart ineffective)
    (returns : ∀ t, disposes t → reachesHeart t) :
    (outward effective ∧ reachesHeart effective) ∧
      ¬ (∀ t, outward t → reachesHeart t) ∧ ¬ disposes ineffective := by
  exact ⟨⟨first.1,returns effective first.2⟩,fun all => second.2 (all ineffective second.1),
    fun h => second.2 (returns ineffective h)⟩

end Aquinas.AfterTheBathAndAfterSleep
