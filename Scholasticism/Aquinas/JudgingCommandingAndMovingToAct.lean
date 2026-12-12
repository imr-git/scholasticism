import Scholasticism.Aquinas.MoralCommand

namespace Aquinas.JudgingCommandingAndMovingToAct

/-- I-II.17.1 arg.1, co., ad 1. Avicenna’s classes place commanding among movers. Compare a bare motive impulse with a directive. Moving does not suffice to distinguish what is proper to the rational intimation, whose exercise still presupposes willing. -/
theorem the_motive_force_of_a_rational_command_can_come_from_the_will {Act : Type}
    (directive impulse : Act)
    (command orders moves rational priorWill : Act → Prop)
    (character : ∀ x, command x → orders x ∧ moves x)
    (reason : ∀ x, orders x → rational x)
    (exercise : ∀ x, moves x → priorWill x)
    (actual : command directive)
    (mere : moves impulse ∧ ¬ orders impulse) :
    (rational directive ∧ priorWill directive) ∧ ¬ (∀ x, moves x → command x) := by
  have nature := Aquinas.MoralCommand.command_as_rational_motion command orders moves rational priorWill directive character reason exercise actual
  exact ⟨nature,fun rule => mere.2 (character _ (rule _ mere.1)).1⟩

/-- I-II.17.1 arg.2, ad 2. Aquinas calls the will the subject of freedom and reason its cause insofar as it can conceive distinct goods. The two aspects allow alternative choices to be open to one appetitive power. -/
theorem the_power_that_bears_free_choice_and_the_cause_of_its_openness_can_differ {Good Power : Type}
    (will reason : Power)
    (first second : Good)
    (conceives openTo : Power → Good → Prop)
    (subject : will ≠ reason)
    (variety : first ≠ second ∧ conceives reason first ∧ conceives reason second)
    (ground : ∀ g, conceives reason g → openTo will g) :
    (openTo will first ∧ openTo will second ∧ first ≠ second) ∧ ¬ (∀ p q g, conceives p g → openTo q g → q = p) := by
  exact ⟨⟨ground _ variety.2.1,ground _ variety.2.2,variety.1⟩,fun identity => subject (identity reason will first variety.2.1 (ground _ variety.2.1))⟩

/-- I-II.17.1 arg.3, co., ad 3. This ought to be done and Do this can concern one deed. A judgment alone can occur without a move to exercise. A command adds the intimation that moves. -/
theorem the_same_deed_may_be_announced_as_to_be_done_without_yet_being_commanded {Speech Work : Type}
    (report order : Speech)
    (announces : Speech → Work)
    (mobilizes reasonAct command : Speech → Prop)
    (content : announces report = announces order)
    (reason : reasonAct report ∧ reasonAct order)
    (motion : ¬ mobilizes report ∧ mobilizes order)
    (imperative : ∀ s, command s ↔ reasonAct s ∧ mobilizes s) :
    (command order ∧ ¬ command report) ∧ ¬ (∀ s t, announces s = announces t → (command s ↔ command t)) := by
  have active := (imperative _).mpr ⟨reason.2,motion.2⟩
  have passive := fun c => motion.1 ((imperative _).mp c).2
  exact ⟨⟨active,passive⟩,fun same => passive ((same report order content).mpr active)⟩

/-- I-II.17.1 s.c. Aquinas cites the obedience of appetite to reason. The counter-authority concerns a directive followed as such. The following appetite can remain the power in which willing and movement occur. -/
theorem the_power_to_which_appetite_hearkens_has_the_directing_role {Power : Type}
    (appetite reason : Power)
    (obeys directs : Power → Power → Prop)
    (appetitive : Power → Prop)
    (witness : obeys appetite reason)
    (order : ∀ p q, obeys p q → directs q p)
    (will : appetitive appetite)
    (faculty : ¬ appetitive reason) :
    directs reason appetite ∧ appetite ≠ reason := by
  exact ⟨order _ _ witness,fun same => faculty (same ▸ will)⟩

/-- I-II.17.2 arg.1–2, s.c., co., ad 1–2. Appetite, nerves and muscles supply motive and executive power in an animal. Aristotle’s master-servant analogy on the bodily side does not add rational ordering on the moving side. -/
theorem a_body_moved_by_appetite_can_be_obedient_in_a_wide_sense_without_a_rational_command {Agent : Type}
    (animal : Agent)
    (beast movesBodily commands orders rational : Agent → Prop)
    (brute : beast animal)
    (capacity : movesBodily animal)
    (limit : ∀ a, beast a → ¬ rational a)
    (ordering : ∀ a, commands a → orders a)
    (intellect : ∀ a, orders a → rational a) :
    (movesBodily animal ∧ ¬ commands animal) ∧ ¬ (∀ a, movesBodily a → commands a) := by
  have noOrder := Aquinas.MoralCommand.a_brute_cannot_command beast commands orders rational animal brute limit ordering intellect
  exact ⟨⟨capacity,noOrder⟩,fun all => noOrder (all _ capacity)⟩

/-- I-II.17.2 arg.3, ad 3. Damascene’s impetus applies to animal movement toward what is perceived as fitting or flight from harm. Regulated human impulse can have a different principle. The impulse itself establishes neither self-ordering nor command. -/
theorem impulse_to_action_can_follow_natural_instinct_or_a_rational_order {Agent : Type}
    (animal person : Agent)
    (impulse natural selfOrders commands : Agent → Prop)
    (instinct : natural animal ∧ impulse animal ∧ ¬ selfOrders animal)
    (human : impulse person ∧ selfOrders person ∧ commands person)
    (proper : ∀ a, commands a → selfOrders a) :
    (impulse animal ∧ ¬ commands animal ∧ commands person) ∧ ¬ (∀ a, impulse a → selfOrders a) := by
  exact ⟨⟨instinct.2.1,fun c => instinct.2.2 (proper _ c),human.2.2⟩,fun rule => instinct.2.2 (rule _ instinct.2.1)⟩

/-- I-II.17.3 arg.1, s.c., co., ad 1. Choice comes after the judgment in deliberation and before the directive. The act of using a staff in execution accompanies operating with it. The order is explanatory and need not entail a delay in clock time. -/
theorem the_command_can_follow_one_act_of_will_and_precede_the_will_using_the_instrument {Act : Type}
    (choice command operating useAct : Act)
    (prior : Act → Act → Prop)
    (decision : prior choice command)
    (order : prior command operating)
    (same : operating = useAct)
    (strict : ∀ x, ¬ prior x x)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z) :
    (prior choice command ∧ prior command useAct ∧ command ≠ useAct) ∧ ¬ prior useAct command := by
  have executive := Aquinas.MoralCommand.command_precedes_executive_use prior command operating useAct order same strict
  exact ⟨⟨decision,executive⟩,fun reverse => strict command (transitive _ _ _ executive.1 reverse)⟩

/-- I-II.17.3 arg.2, ad 2. Use concerns a means. Treating a command as an object to be used gives, by the priority of an object to the act directed to it, an argument in the opposite direction to the objection. -/
theorem being_a_means_can_make_the_command_an_object_prior_to_the_act_of_using_it {Stage : Type}
    (command useAct : Stage)
    (objectOf before : Stage → Stage → Prop)
    (means : objectOf command useAct)
    (objective : ∀ x y, objectOf x y → before x y)
    (asymmetry : ∀ x y, before x y → ¬ before y x) :
    before command useAct ∧ ¬ before useAct command := by
  have ordered := objective _ _ means
  exact ⟨ordered,asymmetry _ _ ordered⟩

/-- I-II.17.3 arg.3 and ad 3. Aquinas permits the will to use reason to command and reason to direct such use. A command can precede another use and the use of reason can precede another command. These two orders need not be a cycle between the same acts. -/
theorem ordering_a_use_of_reason_and_using_reason_to_issue_a_command_can_both_have_priority {Act : Type}
    (firstCommand useReason nextCommand : Act)
    (prior : Act → Act → Prop)
    (directive : prior firstCommand useReason)
    (application : prior useReason nextCommand)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    (strict : ∀ x, ¬ prior x x) :
    firstCommand ≠ nextCommand ∧ ¬ prior nextCommand firstCommand := by
  have chain := transitive _ _ _ directive application
  exact ⟨fun same => strict nextCommand (same ▸ chain),fun reverse => strict firstCommand (transitive _ _ _ chain reverse)⟩

end Aquinas.JudgingCommandingAndMovingToAct
