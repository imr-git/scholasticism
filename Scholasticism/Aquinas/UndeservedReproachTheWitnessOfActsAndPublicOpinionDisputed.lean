import Scholasticism.Aquinas.ThePassionOfShameAndTheHabitThatPreventsItsOccasionDisputed

namespace Aquinas.UndeservedReproachTheWitnessOfActsAndPublicOpinionDisputed

/-- II-II.144.2, arg. 1. The objection juxtaposes Aristotle on dishonor with the psalmist subjected to reproach for God’s sake. A faithful act occasioning public blame without deserving it defeats any universal inference from receiving blame to fault. -/
theorem the_psalmists_undeserved_reproach_refutes_an_inference_from_public_disgrace_to_a_voluntary_fault
    {A : Type}
    (blamed faithful culpable : A → Prop)
    (act : A)
    (psalm : faithful act ∧ blamed act)
    (innocence : ∀ a, faithful a → ¬ culpable a) :
    ¬ (∀ a, blamed a → culpable a) := fun h => innocence act psalm.1 (h act psalm.2)

/-- II-II.144.2, arg. 2. The objection gives service work as an instance of felt shame about something which is no sin. An occurrence of shame therefore cannot certify a wrong in the work itself. -/
theorem a_persons_embarrassment_over_service_work_can_occur_without_any_fault_in_performing_it
    {A : Type}
    (service feelsShame sinful : A → Prop)
    (work : A)
    (workOfService : service work)
    (experience : feelsShame work)
    (blameless : ¬ sinful work) :
    ∃ a, service a ∧ feelsShame a ∧ ¬ sinful a := ⟨work,workOfService,experience,blameless⟩

/-- II-II.144.2, arg. 3. The objection reads Luke 9 as allowing a person to be ashamed of professing Christ and his words. The act can be a good act even though its public appearance is the occasion of the passion. -/
theorem lukes_warning_about_being_ashamed_of_christ_distinguishes_the_object_of_felt_shame_from_a_morally_shameful_object
    {A : Type}
    (good feelsShame morallyShameful : A → Prop)
    (profession : A)
    (luke : feelsShame profession)
    (worthy : good profession)
    (contrary : ∀ a, good a → ¬ morallyShameful a) :
    ¬ (∀ a, feelsShame a → morallyShameful a) := fun h => contrary profession worthy (h profession luke)

/-- II-II.144.2, arg. 4. The objector appeals to the psalm on boasting about wrongdoing. A graver wrong which gives its agent less shame than another supplies a counterexample to monotonicity between gravity and felt shame. -/
theorem boasting_of_a_serious_fault_challenges_the_identification_of_felt_shame_with_gravity
    {A : Type}
    (gravity shame : A → Nat)
    (boasted lesserWrong : A)
    (graver : gravity lesserWrong < gravity boasted)
    (lesserShame : shame boasted < shame lesserWrong) :
    ¬ (∀ x y, gravity x < gravity y → shame x ≤ shame y) := fun h => Nat.not_le_of_lt lesserShame (h lesserWrong boasted graver)

/-- II-II.144.2, s. c.. The contrary names Damascene and the authority Aquinas identifies as Gregory of Nyssa on fear of a shameful deed. In one of Aquinas’s two cases, the anticipated social judgment can move an agent to avoid doing it. -/
theorem anticipating_reproach_for_a_deed_can_prevent_the_deed_that_would_have_reasonably_called_it_forth
    {A : Type}
    (anticipatesBlame hardToControl avoidsAct : A → Prop)
    (deed : A)
    (anticipation : anticipatesBlame deed)
    (otherPersons : hardToControl deed)
    (deterrence : ∀ a, anticipatesBlame a → hardToControl a → avoidsAct a) :
    avoidsAct deed := Aquinas.ShameAndReproach.fear_of_reproach_can_inhibit_an_act_otherwise_within_the_will anticipatesBlame avoidsAct hardToControl deed anticipation otherPersons deterrence

/-- II-II.144.2, ad 1. The reply reads Acts 5 with Isaiah’s admonition. The apostles are publicly dishonored for Christ and rejoice in suffering for this reason. The source supplies an instance that distinguishes the two evaluations. -/
theorem the_apostles_rejoicing_in_acts_five_supplies_an_instance_of_public_disgrace_without_the_shame_of_an_admitted_fault
    {A : Type}
    (sufferedReproach rejoiced deservedReproach : A → Prop)
    (apostolicWitness : A)
    (acts : sufferedReproach apostolicWitness ∧ rejoiced apostolicWitness)
    (innocence : ¬ deservedReproach apostolicWitness) :
    ∃ a, sufferedReproach a ∧ rejoiced a ∧ ¬ deservedReproach a := ⟨apostolicWitness,acts.1,acts.2,innocence⟩

/-- II-II.144.2, ad 2. Aquinas parallels honor and blame. Honor ideally responds to excellence in virtue while opinion can attach it to other advantages. A mistaken judgment about service or poverty can occasion reproach although there is no voluntary moral fault. -/
theorem a_socially_attributed_defect_can_explain_actual_reproach_without_making_it_deserved
    {A : Type}
    (consideredDefect judgedByOthers culpable deservesBlame : A → Prop)
    (circumstance : A)
    (social : consideredDefect circumstance)
    (opinion : ∀ a, consideredDefect a → judgedByOthers a)
    (innocence : ¬ culpable circumstance)
    (due : ∀ a, deservesBlame a → culpable a) :
    judgedByOthers circumstance ∧ ¬ deservesBlame circumstance := ⟨opinion circumstance social,fun h => innocence (due circumstance h)⟩

/-- II-II.144.2, ad 3. The reply describes two accidental associations, a spectator who takes the deed itself for a vice and one who suspects presumption or pretense. Both can cause shame through an interpretation of an action whose actual moral kind is unchanged. -/
theorem fear_of_a_misreading_can_attach_to_a_virtuous_action_through_what_a_spectator_may_take_it_to_show
    {A : Type}
    (virtuous takenAsVice suspectedPretense exposedToShame : A → Prop)
    (deed : A)
    (good : virtuous deed)
    (suspicion : takenAsVice deed ∨ suspectedPretense deed)
    (misreading : ∀ a, takenAsVice a → exposedToShame a)
    (motive : ∀ a, suspectedPretense a → exposedToShame a) :
    virtuous deed ∧ exposedToShame deed := ⟨good,suspicion.elim (misreading deed) (motive deed)⟩

theorem difference_in_gravity_and_difference_in_observed_disgrace_need_not_coincide : ∃ (guilt infamy : Bool → Nat), guilt false < guilt true ∧ infamy true < infamy false :=
  Aquinas.VoluntarinessOfParticularChoicesAndTheDistinctionFromPublicReproachDisputed.gregory_can_ascribe_greater_infamy_and_lesser_guilt_to_the_same_fault_when_the_two_judgments_answer_different_questions

end Aquinas.UndeservedReproachTheWitnessOfActsAndPublicOpinionDisputed
