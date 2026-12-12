import Scholasticism.Aquinas.MoralUse

namespace Aquinas.UsingInstrumentsAndFaculties

/-- I–II.16.1 arg. 1 and ad 1. Augustine describes using as referring one thing to another. Reason apprehends and directs the reference; the will pursues the means with that reference. The objection treats the act of ordering as sufficient to make reason the sole principal user. -/
theorem the_reason_that_orders_a_means_and_the_will_that_tends_to_it_can_do_different_work {Object Power : Type}
    (reason will : Power)
    (stick task : Object)
    (directs pursuesAsMeans : Power → Object → Object → Prop)
    (direction : directs reason stick task)
    (tends : pursuesAsMeans will stick task)
    (intellectual : ¬ pursuesAsMeans reason stick task) :
    (directs reason stick task ∧ pursuesAsMeans will stick task) ∧ ¬ (∀ p a b, directs p a b → pursuesAsMeans p a b) := by
  exact ⟨⟨direction,tends⟩,fun collapse => intellectual (collapse _ _ _ direction)⟩

/-- I–II.16.1 s.c. and co. Augustine assigns use to the power of the will. In the builder’s example the instrument executes, yet the act of building is principally attributed to the one who puts it to work. The principal can direct an already useful object or a bodily member. -/
theorem the_builder_can_be_principal_user_while_the_instrument_executes_the_work {Agent Work : Type}
    (builder tool : Agent)
    (building : Work)
    (applies : Agent → Agent → Work → Prop)
    (executes isPrincipal : Agent → Work → Prop)
    (setsToWork : applies builder tool building)
    (operation : executes tool building)
    (agency : ∀ p i x, applies p i x → executes i x → isPrincipal p x)
    (instrument : ¬ isPrincipal tool building) :
    (∃ i, executes i building ∧ isPrincipal builder building) ∧ ¬ (∀ x, executes x building → isPrincipal x building) := by
  have h := Aquinas.MoralUse.use_belongs_principally_to_will applies executes isPrincipal builder tool building setsToWork operation agency
  exact ⟨h,fun all => instrument (all _ operation)⟩

/-- I–II.16.1 co. Riding is the use of a horse and striking the use of a staff. The will applies bodily organs or powers of the soul and through them exterior things. To posit an external application without any internal principle denies the mediation premise. -/
theorem an_external_instrument_is_set_to_work_through_an_intrinsic_power {Instrument Work : Type}
    (horse eye : Instrument)
    (ride see : Work)
    (sets : Instrument → Work → Prop)
    (external internal : Instrument → Prop)
    (mediates : Instrument → Instrument → Work → Prop)
    (ridden : external horse ∧ sets horse ride)
    (sight : internal eye ∧ sets eye see)
    (ruleOfUse : ∀ t w, external t → sets t w → ∃ m, internal m ∧ mediates m t w) :
    (∃ m, internal m ∧ mediates m horse ride) ∧ (internal eye ∧ sets eye see) := by
  exact ⟨ruleOfUse _ _ ridden.1 ridden.2,sight⟩

/-- I–II.16.1 arg. 2 and ad 2. Damascene places use after the impulse to act. That sequence is consistent with a prior motion of will when use denotes the actual execution. Identifying the executive operation with the motion that applies the power would destroy a strict order. -/
theorem damascenes_sequence_assigns_the_later_use_to_the_executive_power {Event : Type}
    (motion impulse operation : Event)
    (earlier : Event → Event → Prop)
    (prompt : earlier impulse operation)
    (application : earlier motion operation)
    (strict : ∀ a, ¬ earlier a a) :
    earlier impulse operation ∧ motion ≠ operation := by
  exact ⟨prompt,fun e => strict _ (e ▸ application)⟩

/-- I–II.16.1 arg. 3 and ad 3. Augustine writes of reason making use of created things in judgment. The will can set speculative reason to judging while the truth judged remains the intellect’s object. The mover of the exercise need not determine what makes the judgment true. -/
theorem voluntary_application_to_study_is_compatible_with_speculative_judgment {Act Power : Type}
    (will intellect : Power)
    (study : Act)
    (moves : Power → Power → Act → Prop)
    (judges : Power → Act → Prop)
    (decidesTruth : Power → Act → Prop)
    (application : moves will intellect study)
    (intellectual : judges intellect study)
    (objectivity : ¬ decidesTruth will study) :
    (moves will intellect study ∧ judges intellect study) ∧ ¬ (∀ p q a, moves p q a → decidesTruth p a) := by
  exact ⟨⟨application,intellectual⟩,fun all => objectivity (all _ _ _ application)⟩

/-- I–II.16.2 arg. 2, s.c., co. and ad 2. Natural instinct moves the feet for walking and the horns for striking. The argument for proper use adds control and an apprehension of the relation of the member to its work. Aquinas restricts that latter capacity to rational agents. -/
theorem an_animal_can_act_with_its_feet_and_horns_without_rationally_applying_them {Animal : Type}
    (beast : Animal)
    (uses controls understands rational walks strikes : Animal → Prop)
    (walk : walks beast)
    (horns : strikes beast)
    (instinct : ¬ rational beast)
    (mastery : ∀ x, uses x → controls x)
    (direction : ∀ x, controls x → understands x)
    (reason : ∀ x, understands x → rational x) :
    (walks beast ∧ strikes beast ∧ ¬ uses beast) ∧ ¬ (∀ x, walks x → uses x) := by
  have no : ¬ uses beast := fun h => instinct (Aquinas.MoralUse.use_requires_rational_reference uses controls understands rational beast mastery direction reason h)
  exact ⟨⟨walk,horns,no⟩,fun all => no (all _ walk)⟩

/-- I–II.16.2 arg. 1 and ad 1. Aquinas ranks fruition above use by the object attained, but ranks use higher by the apprehensive power required. Simply apprehending the desirable is compatible with sense; ordering a means to a further end calls for reason. The rankings run in opposite directions. -/
theorem the_better_object_of_fruition_does_not_entail_a_higher_apprehensive_requirement {Act : Type}
    (use fruit : Act)
    (objectRank cognitiveNeed : Act → Nat)
    (endBetter : objectRank use < objectRank fruit)
    (ordering : cognitiveNeed fruit < cognitiveNeed use) :
    ¬ (∀ a b, objectRank a < objectRank b → cognitiveNeed a ≤ cognitiveNeed b) := by
  intro monotone
  exact Nat.not_le_of_gt ordering (monotone _ _ endBetter)

end Aquinas.UsingInstrumentsAndFaculties
