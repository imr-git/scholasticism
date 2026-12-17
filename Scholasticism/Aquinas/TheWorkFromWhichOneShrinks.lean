import Scholasticism.Aquinas.WantingCounselAndFindingIt

namespace Aquinas.TheWorkFromWhichOneShrinks

/-- External action has both a principal mover and bodily instruments.
An adverse tendency in the latter is consistent with help from the
former in moderate fear, and with a second hindrance in extreme fear. -/
theorem an_instrumental_hindrance_can_coexist_with_help_or_hindrance_in_deliberate_action
    {P : Type} (a b : P) (moderate severe careful confused aided impeded bodily : P → Prop)
    (mild : moderate a) (strong : severe b)
    (care : ∀ x, moderate x → careful x) (benefit : ∀ x, careful x → aided x)
    (disorder : ∀ x, severe x → confused x) (cost : ∀ x, confused x → impeded x)
    (instruments : bodily a ∧ bodily b) :
    (bodily a ∧ aided a) ∧ (bodily b ∧ impeded b) := by
  have both := MoralFearEffects.moderate_and_overwhelming_fear moderate severe careful confused aided impeded
    a b mild strong care benefit disorder cost
  exact ⟨⟨instruments.1,both.1⟩,⟨instruments.2,both.2⟩⟩

/-- The urge to consult may survive even after disturbance blocks the
discovery of a plan and thus the execution of an action needing that plan. -/
theorem the_breakdown_of_deliberation_can_impede_an_execution_while_leaving_the_wish_to_consult
    {P : Type} (p : P) (fear grave seeks magnifies sound finds executes : P → Prop)
    (fright : fear p) (size : ∀ x, fear x → grave x) (consult : ∀ x, grave x → seeks x)
    (bias : magnifies p) (distortion : ∀ x, magnifies x → ¬ sound x)
    (success : ∀ x, finds x → sound x) (plan : ∀ x, executes x → finds x) :
    seeks p ∧ ¬ executes p := by
  have earlier := WantingCounselAndFindingIt.severe_fear_can_prompt_a_search_for_counsel_which_the_agent_cannot_complete
    p fear grave seeks magnifies sound finds fright size consult bias distortion success
  exact ⟨earlier.1.1,fun h => earlier.1.2 (plan p h)⟩

/-- The same beam at two heights. An apprehended fall can account for a
difference in proneness to falling without making every crossing end in a fall. -/
theorem greater_difficulty_crossing_the_same_beam_need_not_make_a_fall_inevitable :
    ∃ beam : Bool → Unit, ∃ unsettled : Bool → Prop, ∃ falls : Bool → Bool → Prop,
      beam true = beam false ∧ unsettled true ∧ ¬ unsettled false ∧
      (∃ h, falls true h) ∧ (∃ h, ¬ falls true h) ∧ (∀ h, ¬ falls false h) := by
  exact ⟨fun _ => (),fun high => high = true,fun high h => high = true ∧ h = true,
    rfl,rfl,by decide,⟨true,rfl,rfl⟩,⟨false,fun h => Bool.noConfusion h.2⟩,
    fun _ h => Bool.noConfusion h.1⟩

/-- The labor of taking a precaution and the loss prevented by taking
it are different possible objects of fear. The same action can therefore
be avoided in one case and sought in the other. -/
theorem fear_of_work_and_fear_of_a_loss_can_move_the_will_in_opposite_directions_toward_the_same_work
    {P G : Type} (averse prudent : P) (task loss : G) (fears avoids seeks : P → G → Prop)
    (hard : fears averse task) (danger : fears prudent loss)
    (flight : ∀ p g, fears p g → avoids p g) (remedy : avoids prudent loss → seeks prudent task)
    (opposed : ∀ p g, avoids p g → ¬ seeks p g) :
    (avoids averse task ∧ ¬ seeks averse task) ∧ (avoids prudent loss ∧ seeks prudent task) ∧ task ≠ loss := by
  have aversion := flight averse task hard
  have escape := flight prudent loss danger
  have acts := remedy escape
  exact ⟨⟨aversion,opposed averse task aversion⟩,⟨escape,acts⟩,fun eq => opposed prudent loss escape (eq ▸ acts)⟩

/-- In the Philippians comparison the divine operation and the person's
willing and doing are jointly affirmed. Self-sufficiency is a further
claim which does not follow from willing action. The premise of divine
operation here concerns the willing and doing specified in verse 13. -/
theorem an_act_performed_with_reverent_fear_can_be_voluntary_and_depend_on_divine_assistance
    {P : Type} (p : P) (reverent operativeHere wills does sufficient : P → Prop)
    (reverence : reverent p) (grace : operativeHere p)
    (movement : ∀ x, operativeHere x → wills x ∧ does x) (dependence : ∀ x, operativeHere x → ¬ sufficient x) :
    (reverent p ∧ wills p ∧ does p ∧ ¬ sufficient p) ∧ ¬ (∀ x, reverent x → ¬ does x) ∧
    ¬ (∀ x, wills x → does x → sufficient x) := by
  have action := movement p grace
  have need := dependence p grace
  exact ⟨⟨reverence,action.1,action.2,need⟩,fun all => all p reverence action.2,
    fun all => need (all p action.1 action.2)⟩

end Aquinas.TheWorkFromWhichOneShrinks
