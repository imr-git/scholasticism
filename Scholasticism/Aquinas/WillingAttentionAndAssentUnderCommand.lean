import Scholasticism.Aquinas.MoralCommand
import Scholasticism.Aquinas.MoralMovers

namespace Aquinas.WillingAttentionAndAssentUnderCommand

/-- I-II.17.5 arg.1 and ad 1. Augustine describes the mind directing itself to will and failing. The failure excludes a complete command on Aquinas’s reading, without eliminating a divided attempt. -/
theorem a_divided_self_directive_can_fail_while_a_complete_directive_to_will_is_fulfilled {Occasion : Type}
    (divided settled : Occasion)
    (directs complete wills : Occasion → Prop)
    (conflict : directs divided ∧ ¬ wills divided)
    (settledCase : directs settled ∧ complete settled)
    (whole : ∀ t, directs t → complete t → wills t) :
    ¬ complete divided ∧ wills settled ∧ ¬ (∀ t, directs t → wills t) := by
  exact ⟨fun yes => conflict.2 (whole _ conflict.1 yes),whole _ settledCase.1 settledCase.2,fun all => conflict.2 (all _ conflict.1)⟩

/-- I-II.17.5 arg.2, ad 2. The eye sees for the whole body. Likewise it is one person who understands and wills, without making willing an act of understanding or requiring intellect in the will itself. -/
theorem one_agent_can_understand_a_directive_and_will_under_it_through_distinct_powers {Person Power : Type}
    (mind will : Power)
    (person : Person)
    (owner : Power → Person)
    (understands desires : Power → Prop)
    (intellect : understands mind)
    (appetite : desires will ∧ ¬ understands will)
    (unity : owner mind = person ∧ owner will = person) :
    (owner mind = owner will ∧ mind ≠ will) ∧ (∃ p, owner p = person ∧ understands p) ∧ (∃ p, owner p = person ∧ desires p) := by
  exact ⟨⟨unity.1.trans unity.2.symm,fun eq => appetite.2 (eq ▸ intellect)⟩,⟨mind,unity.1,intellect⟩,⟨will,unity.2,appetite.1⟩⟩

/-- I-II.17.5 arg.3, s.c., co., ad 3. Reason can judge it good to will and make that willing the object of a directive. Applying this to some acts does not make an earlier rational directive necessary for the first willing. -/
theorem a_first_willing_can_be_uncommanded_while_a_later_willing_falls_under_a_directive {Act : Type}
    (first later : Act)
    (wills judged ordered commandable : Act → Prop)
    (initial : wills first ∧ ¬ commandable first)
    (voluntary : wills later)
    (good : judged later)
    (order : ∀ x, wills x → judged x → ordered x)
    (scope : ∀ x, ordered x → commandable x) :
    (∃ x, wills x ∧ commandable x) ∧ ¬ (∀ x, wills x → commandable x) := by
  have someAct := Aquinas.MoralCommand.an_act_of_willing_can_be_commanded wills judged ordered commandable later voluntary good order scope
  exact ⟨someAct,fun all => initial.2 (all _ initial.1)⟩

/-- I-II.17.5 ad 3 refers to a natural inclination or higher cause of the first willing. The I-II.9.4 argument locates the first act outside the regress of deliberative self-motion. Its conclusion here concerns the proposed prior command. -/
theorem the_first_volition_cannot_require_a_prior_directive_of_the_same_deliberating_agent {Act : Type}
    (first : Act)
    (prior : Act → Act → Prop)
    (selfMoved otherMoved byDirective : Act → Prop)
    (origin : ∀ x, ¬ prior x first)
    (mediated : ∀ x, selfMoved x → ∃ y, prior y x)
    (source : selfMoved first ∨ otherMoved first)
    (order : ∀ x, byDirective x → ∃ y, prior y x) :
    otherMoved first ∧ ¬ byDirective first := by
  have external := Aquinas.MoralMovers.first_volition_needs_an_exterior_mover prior selfMoved otherMoved first origin mediated source
  refine ⟨external,?_⟩
  intro command
  obtain ⟨y,h⟩ := order first command
  exact origin _ h

/-- I-II.17.6 arg.1, ad 1. Reason can reflect on its own acts as will can move itself from one act toward another. The same faculty is the agent of the directive and of the inquiry, but the acts are distinguishable. -/
theorem one_reason_can_order_another_of_its_acts_without_making_an_act_prior_to_itself {Act Power : Type}
    (directive inquiry : Act)
    (power : Act → Power)
    (orders : Act → Act → Prop)
    (selfDirection : orders directive inquiry)
    (oneFaculty : power directive = power inquiry)
    (noCycle : ∀ a, ¬ orders a a) :
    directive ≠ inquiry ∧ ¬ (∀ x y, orders x y → power x ≠ power y) := by
  exact ⟨fun eq => noCycle inquiry (eq ▸ selfDirection),fun separate => separate _ _ selfDirection oneFaculty⟩

/-- I-II.17.6 arg.2, ad 2. The objection treats participation as necessarily involving a second power. Different objects within one reason suffice when knowledge of the conclusion participates in that of the principles. -/
theorem a_conclusion_can_receive_its_force_from_principles_known_by_the_same_intellect {Object Person : Type}
    (principle conclusion : Object)
    (knower : Object → Person)
    (depends : Object → Object → Prop)
    (reason : knower principle = knower conclusion)
    (inference : depends conclusion principle)
    (strict : ∀ x, ¬ depends x x) :
    principle ≠ conclusion ∧ ¬ (∀ x y, depends x y → knower x ≠ knower y) := by
  exact ⟨fun same => strict conclusion (same ▸ inference),fun exchange => exchange _ _ inference reason.symm⟩

/-- I-II.17.6 arg.3, co. A direction to attend concerns exercise. The object can necessitate assent to an immediately grasped first principle, while evidence not necessitating assent may allow at least suspension for a reason. -/
theorem being_able_to_attend_is_compatible_with_being_unable_to_suspend_assent_to_a_first_principle {Act : Type}
    (attention principle doubtful : Act)
    (directs maySuspend necessary : Act → Prop)
    (exercise : directs attention)
    (immediate : necessary principle)
    (necessity : ∀ a, necessary a → ¬ maySuspend a)
    (openCase : maySuspend doubtful) :
    (directs attention ∧ ¬ maySuspend principle) ∧ (maySuspend doubtful ∧ principle ≠ doubtful) := by
  have limit := Aquinas.MoralCommand.attention_and_necessary_assent directs maySuspend necessary attention principle exercise immediate necessity
  exact ⟨limit,openCase,fun same => limit.2 (same ▸ openCase)⟩

/-- I-II.17.6 s.c., co. Damascene’s list concerns actions exercised by free choice. Fix an inquiry for which the required light or disclosure is lacking. Exercising inquiry is not by itself apprehending its truth. -/
theorem a_direction_to_search_can_be_obeyed_without_the_truth_yet_being_apprehended {Inquiry : Type}
    (caseAtHand : Inquiry)
    (attends hasLight grasps : Inquiry → Prop)
    (search : attends caseAtHand)
    (needed : ∀ x, grasps x → hasLight x)
    (lack : ¬ hasLight caseAtHand) :
    ¬ grasps caseAtHand ∧ ¬ (∀ x, attends x → grasps x) := by
  have unproved := fun h => lack (needed _ h)
  exact ⟨unproved,fun all => unproved (all _ search)⟩

end Aquinas.WillingAttentionAndAssentUnderCommand
