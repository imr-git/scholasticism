import Scholasticism.Aquinas.MoralUse

namespace Aquinas.MoralCommand

/-- I-II.17.1. An imperative both orders by intimating and moves to exercise through a prior willing. -/
theorem command_as_rational_motion
    {A : Type}
    (command orders moves rational presupposesWill : A → Prop)
    (a : A)
    (intimation : ∀ x, command x → orders x ∧ moves x)
    (reason : ∀ x, orders x → rational x)
    (exercise : ∀ x, moves x → presupposesWill x)
    (h : command a) :
    rational a ∧ presupposesWill a := ⟨reason a (intimation a h).1, exercise a (intimation a h).2⟩

/-- I-II.17.2. Command orders an agent to a deed and therefore presupposes reason. -/
theorem a_brute_cannot_command
    {P : Type}
    (beast commands orders rational : P → Prop)
    (b : P)
    (brute : beast b)
    (nature : ∀ x, beast x → ¬ rational x)
    (ordering : ∀ x, commands x → orders x)
    (intellect : ∀ x, orders x → rational x) :
    ¬ commands b := fun h => nature b brute (intellect b (ordering b h))

/-- I-II.17.3. Executive use occurs with the instrument’s operation, which presupposes the command. -/
theorem command_precedes_executive_use
    {A : Type}
    (before : A → A → Prop)
    (command operation useAct : A)
    (priority : before command operation)
    (concurrence : operation = useAct)
    (strict : ∀ x, ¬ before x x) :
    before command useAct ∧ command ≠ useAct := by
  have h := concurrence ▸ priority
  exact ⟨h, fun eq => strict useAct (eq ▸ h)⟩

/-- I-II.17.4. The commanding and executing acts belong as distinct components to one whole human deed. -/
theorem command_and_execution_one_human_deed
    {Part Whole : Type}
    (belongs : Part → Whole)
    (formal material : Part → Prop)
    (command execution : Part)
    (deed : Whole)
    (direction : formal command)
    (performance : material execution)
    (distinctRoles : ∀ p, formal p → ¬ material p)
    (formOf : belongs command = deed)
    (matterOf : belongs execution = deed) :
    belongs command = belongs execution ∧ command ≠ execution := ⟨formOf.trans matterOf.symm, fun eq => distinctRoles command direction (eq ▸ performance)⟩

/-- I-II.17.5. Reason can recognize willing as good and order the willing it so judges. -/
theorem an_act_of_willing_can_be_commanded
    {A : Type}
    (willing judgedGood ordered commandable : A → Prop)
    (a : A)
    (act : willing a)
    (considered : judgedGood a)
    (directive : ∀ x, willing x → judgedGood x → ordered x)
    (command : ∀ x, ordered x → commandable x) :
    ∃ x, willing x ∧ commandable x := ⟨a, act, command a (directive a act considered)⟩

/-- I-II.17.6. The exercise of reason is directable although necessary assent to a first principle cannot be suspended. -/
theorem attention_and_necessary_assent
    {A : Type}
    (directs maySuspend necessaryAssent : A → Prop)
    (attention assent : A)
    (exercise : directs attention)
    (principle : necessaryAssent assent)
    (necessity : ∀ x, necessaryAssent x → ¬ maySuspend x) :
    directs attention ∧ ¬ maySuspend assent := ⟨exercise, necessity assent principle⟩

/-- I-II.17.7. Reason can regulate the imaginative presentation while the organic disposition remains beyond its direct command. -/
theorem sensitive_appetite_partially_governable
    {G : Type}
    (governed bodilyDisposition : G → Prop)
    (image body : G)
    (apprehension : governed image)
    (organism : bodilyDisposition body)
    (limit : ∀ x, bodilyDisposition x → ¬ governed x) :
    governed image ∧ ¬ governed body ∧ image ≠ body := by
  have h := limit body organism
  exact ⟨apprehension, h, fun eq => h (eq ▸ apprehension)⟩

/-- I-II.17.8. Nutrition and generation issue from a natural appetite independent of apprehension. -/
theorem vegetative_action_outside_command
    {A : Type}
    (vegetative followsApprehension commandable : A → Prop)
    (a : A)
    (natural : ∀ x, vegetative x → ¬ followsApprehension x)
    (reason : ∀ x, commandable x → followsApprehension x)
    (growth : vegetative a) :
    ¬ commandable a := fun h => natural a growth (reason a h)

/-- I-II.17.9. A bodily motion is subject to command insofar as the power it serves is subject to command. -/
theorem limb_obedience_tracks_its_power
    {Power Motion : Type}
    (faculty : Motion → Power)
    (controllable : Power → Prop)
    (commandable : Motion → Prop)
    (sensitive natural : Power)
    (gesture pulse : Motion)
    (organ : ∀ m, commandable m ↔ controllable (faculty m))
    (sensory : faculty gesture = sensitive)
    (vegetative : faculty pulse = natural)
    (voluntary : controllable sensitive)
    (autonomic : ¬ controllable natural) :
    commandable gesture ∧ ¬ commandable pulse := by
  have hg : controllable (faculty gesture) := sensory ▸ voluntary
  have hp : ¬ controllable (faculty pulse) := vegetative ▸ autonomic
  exact ⟨(organ gesture).mpr hg, fun h => hp ((organ pulse).mp h)⟩

end Aquinas.MoralCommand
