import Scholasticism.Aquinas.MoralSorrowEffects
import Scholasticism.Aquinas.MoralDelightEffects
import Scholasticism.Aquinas.TheBurdenAndTheHopeOfForgiveness

namespace Aquinas.TheUnwelcomeTaskAndTheWorkOfRelief

/-- Relative to the same voluntary task, grieving over doing it can
diminish the willing application through which it is carried out.
The comparison is with doing that task without the sorrow. -/
theorem grief_at_the_work_itself_can_reduce_its_performance_through_the_will
    {A : Type} (task : A) (disliked : A → Prop) (application ordinary : A → Nat)
    (performance : Nat → Nat) (sorrow : disliked task)
    (will : ∀ a, disliked a → application a < ordinary a)
    (execution : ∀ m n, m < n → performance m < performance n) :
    application task < ordinary task ∧ performance (application task) < performance (ordinary task) := by
  have reluctance := will task sorrow
  exact ⟨reluctance,execution _ _ reluctance⟩

/-- Aristotle's positive comparison. Enjoyment of the work can
lead to careful execution. Its connection with the proper pleasure
of the work supplies the premise behind the contrary argument. -/
theorem enjoying_the_work_can_sustain_the_care_that_its_performance_requires
    {P A : Type} (p : P) (act : A) (enjoys attends doesWell interrupted : P → A → Prop)
    (pleasure : enjoys p act) (care : ∀ x a, enjoys x a → attends x a)
    (work : ∀ x a, attends x a → doesWell x a) (inhibition : ∀ x a, interrupted x a → ¬ doesWell x a) :
    (attends p act ∧ doesWell p act) ∧ ¬ interrupted p act := by
  have performance := MoralDelightEffects.delight_indirectly_perfects_operation enjoys attends doesWell p act pleasure care work
  exact ⟨⟨care p act pleasure,performance⟩,fun h => inhibition p act h performance⟩

/-- The operation one sorrows over and the work one undertakes to
relieve that sorrow bear different relations to the passion. The
hypothesis about one cannot be quantified over all remedial actions. -/
theorem one_sorrow_can_impede_its_object_and_strengthen_a_distinct_remedial_act
    {A : Type} (task remedy : A) (unwelcome aims hopes weakened stronger : A → Prop)
    (sorrow : unwelcome task) (remedial : aims remedy) (hope : hopes remedy)
    (resists : ∀ a, unwelcome a → weakened a) (response : ∀ a, aims a → hopes a → stronger a)
    (directions : ∀ a, stronger a → ¬ weakened a) :
    (weakened task ∧ stronger remedy) ∧ task ≠ remedy ∧ ¬ (∀ a, weakened a) := by
  have both := MoralSorrowEffects.sorrow_can_spur_a_remedial_action unwelcome aims hopes weakened stronger
    task remedy sorrow remedial hope resists response
  have positive := directions remedy both.2
  exact ⟨both,fun eq => positive (eq ▸ both.1),fun all => positive (all remedy)⟩

/-- The two Pauline premises concern different stages. Sorrow
together with the hope of forgiveness may produce earnestness.
A worker who takes the corresponding care can perform the work
well. The injunction addressed to Timothy identifies a duty. -/
theorem the_penitents_care_can_supply_the_diligence_enjoined_on_the_worker
    {P : Type} (p : P) (regrets lacks hopes cares raised burdened doesWell : P → Prop)
    (fault : regrets p ∧ lacks p) (hope : hopes p) (repentance : ∀ x, regrets x → hopes x → cares x)
    (activity : ∀ x, cares x → raised x) (weight : ∀ x, regrets x → lacks x → burdened x)
    (execution : ∀ x, cares x → doesWell x) :
    (burdened p ∧ doesWell p) ∧ ¬ (∀ x, burdened x → ¬ doesWell x) := by
  have penitent := TheBurdenAndTheHopeOfForgiveness.hope_of_remission_can_explain_earnest_action_while_a_penitent_is_burdened
    p regrets lacks hopes cares raised burdened fault hope repentance activity weight
  have success := execution p penitent.1.2.2
  exact ⟨⟨penitent.1.1,success⟩,fun all => all p penitent.1.1 success⟩

/-- The second objection describes a desire for relief intensified
by pain. The conditional on hope in the respondeo delimits its
inference from a greater sorrow to greater remedial effort. -/
theorem increasing_sorrow_can_increase_effort_so_long_as_relief_still_appears_possible
    {T : Type} (mild sharp hopeless : T) (pain desire effort : T → Nat) (hopes pursues : T → Prop)
    (increase : pain mild < pain sharp) (prospect : hopes sharp)
    (appetite : ∀ x y, pain x < pain y → hopes y → desire x < desire y)
    (application : ∀ x y, desire x < desire y → hopes y → effort x < effort y)
    (last : pain sharp < pain hopeless ∧ ¬ hopes hopeless) (condition : ∀ t, pursues t → hopes t) :
    (desire mild < desire sharp ∧ effort mild < effort sharp) ∧
      ¬ (∀ x y, pain x < pain y → pursues y) := by
  have want := appetite mild sharp increase prospect
  exact ⟨⟨want,application mild sharp want prospect⟩,fun all => last.2 (condition hopeless (all sharp hopeless last.1))⟩

/-- Lamenting can be an expression of grief. The loss one laments can
remain unwelcome even when expressing it is a fitting activity. -/
theorem a_lament_can_be_fitting_without_making_the_loss_it_expresses_welcome
    {A : Type} (loss lament : A) (grievedOver done fits : A → Prop) (expresses : A → A → Prop)
    (unwelcome : grievedOver loss ∧ ¬ fits loss) (utterance : done lament ∧ expresses lament loss)
    (expression : ∀ a b, expresses a b → grievedOver b → fits a) :
    (grievedOver loss ∧ done lament ∧ fits lament) ∧ ¬ (∀ a b, expresses a b → fits a → fits b) := by
  have appropriate := expression lament loss utterance.2 unwelcome.1
  exact ⟨⟨unwelcome.1,utterance.1,appropriate⟩,fun all => unwelcome.2 (all lament loss utterance.2 appropriate)⟩

end Aquinas.TheUnwelcomeTaskAndTheWorkOfRelief
