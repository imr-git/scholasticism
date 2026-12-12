import Scholasticism.Aquinas.MoralFearEffects
import Scholasticism.Aquinas.MoralHope

namespace Aquinas.WantingCounselAndFindingIt

/-- The objector's two outcomes can both occur in the same agent.
The quality of a judgment and the desire to consult have different conditions. -/
theorem severe_fear_can_prompt_a_search_for_counsel_which_the_agent_cannot_complete
    {P : Type} (p : P) (fear grave seeks magnifies sound finds : P → Prop)
    (afraid : fear p) (size : ∀ x, fear x → grave x) (consult : ∀ x, grave x → seeks x)
    (bias : magnifies p) (distortion : ∀ x, magnifies x → ¬ sound x)
    (success : ∀ x, finds x → sound x) :
    (seeks p ∧ ¬ finds p) ∧ ¬ (∀ x, seeks x → finds x) := by
  have split := MoralFearEffects.seeking_counsel_and_judging_well fear grave seeks magnifies sound
    p afraid size consult bias distortion
  have fails := fun h : finds p => split.2 (success p h)
  exact ⟨⟨split.1,fails⟩,fun all => fails (all p split.1)⟩

/-- Cicero lists the scattering of thoughts and the displacement of the mind
under different names. Aquinas needs an instance of impediment from either. -/
theorem two_disturbances_can_each_impede_deliberation_without_being_coextensive :
    ∃ scatters displaces hinders : Bool → Prop,
      (∀ x, scatters x → hinders x) ∧ (∀ x, displaces x → hinders x) ∧
      (∃ x, scatters x ∧ ¬ displaces x) ∧ (∃ x, displaces x ∧ ¬ scatters x) := by
  exact ⟨fun b => b = true,fun b => b = false,fun _ => True,
    fun _ _ => trivial,fun _ _ => trivial,
    ⟨true,rfl,by decide⟩,⟨false,rfl,by decide⟩⟩

/-- The numerical example assigns illustrative estimates to two options.
A slight fear can distort a first estimate and still prompt the search
for a better one. Corrective evidence is an additional condition. -/
theorem care_arising_from_fear_can_reverse_the_bad_ranking_due_to_an_exaggerated_estimate
    (safer other exaggeration : Nat) (choice : safer < other) (bias : other < safer + exaggeration) :
    let estimate := fun advised : Bool => if advised then safer else safer + exaggeration
    other < estimate false ∧ estimate true < other ∧ estimate true < estimate false := by
  exact ⟨bias,choice,Nat.lt_trans choice bias⟩

/-- Despair removes the route to a still possible end. Uncertainty about
a hopeful end can instead admit deliberation, and an urgent threat can
also prompt it through the greater difficulty of resistance. -/
theorem hope_and_fear_can_both_prompt_consultation_while_a_despaired_of_end_is_excluded
    {E : Type} (good danger lost : E) (hoped difficult possible attends persists seeks urgent : E → Prop)
    (hope : hoped good) (object : ∀ x, hoped x → difficult x ∧ possible x)
    (attention : ∀ x, difficult x → attends x) (persevere : ∀ x, possible x → persists x)
    (doubt : ∀ x, attends x → persists x → seeks x) (alarm : urgent danger)
    (pressure : ∀ x, urgent x → seeks x) (despair : ¬ possible lost)
    (openMeans : ∀ x, seeks x → possible x) :
    (seeks good ∧ possible good) ∧ (seeks danger ∧ possible danger) ∧ ¬ seeks lost := by
  have care := MoralHope.hope_supports_attentive_effort hoped difficult possible attends persists
    good object attention persevere hope
  have first := doubt good care.1 care.2
  have second := pressure danger alarm
  exact ⟨⟨first,openMeans good first⟩,⟨second,openMeans danger second⟩,fun h => despair (openMeans lost h)⟩

/-- A fresh search for counsel after the first course fails can coexist with
sorrow. The Psalm exposition allows a new course without promising it succeeds. -/
theorem the_need_for_fresh_counsel_after_failure_leaves_the_success_of_a_new_course_open :
    ∃ chosen effective : Bool → Bool → Prop,
      (∀ history, chosen history false ∧ ¬ effective history false ∧ chosen history true) ∧
      effective true true ∧ ¬ effective false true := by
  exact ⟨fun _ _ => True,fun history plan => history = true ∧ plan = true,
    fun _ => ⟨trivial,fun h => Bool.noConfusion h.2,trivial⟩,
    ⟨rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩

end Aquinas.WantingCounselAndFindingIt
