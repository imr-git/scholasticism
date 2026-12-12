import Scholasticism.Aquinas.OneSourceOfFirstPrinciplesAndManyPowersOfAbstraction

namespace Aquinas.Prima

inductive StateOfLearning79 where
  | beforeLearning | habitual | considering
  deriving DecidableEq

def hasIntelligibleForm79 : StateOfLearning79 → Prop
  | .beforeLearning => False
  | .habitual | .considering => True

def isConsidering79 : StateOfLearning79 → Prop
  | .considering => True
  | .beforeLearning | .habitual => False

def isAbleToResume79 : StateOfLearning79 → Prop
  | .beforeLearning => False
  | .habitual | .considering => True

/-- ST I. 79.6, arg. 1 Which memory do animals share. -/
theorem the_memories_humans_share_with_animals_can_be_excluded_from_the_higher_part_without_settling_every_case_of_retention
    (Kind : Type)
    (encounter retainedTeaching : Kind)
    (shared higher retention : Kind → Prop)
    (animal : retention encounter ∧ shared encounter)
    (rule : ∀ x, shared x → ¬ higher x)
    (teaching : retention retainedTeaching ∧ higher retainedTeaching)
    : (¬ higher encounter ∧ ¬ shared retainedTeaching) ∧ ¬ (∀ x, retention x → shared x) := by
  have n : ¬ shared retainedTeaching := fun h => rule _ h teaching.2
  exact ⟨⟨rule _ animal.2,n⟩,fun all => n (all _ teaching.1)⟩

/-- ST I. 79.6, arg. 2 The past as past. -/
theorem a_past_sensible_as_such_has_a_determinate_time_and_so_falls_under_particular_apprehension
    (Kind : Type)
    (event : Kind)
    (pastAsSuch dated particular sensory : Kind → Prop)
    (objectOfMemory : pastAsSuch event)
    (time : ∀ x, pastAsSuch x → dated x)
    (singular : ∀ x, dated x → particular x)
    (allocation : ∀ x, particular x → sensory x)
    : (dated event ∧ particular event ∧ sensory event) ∧ (∀ x, pastAsSuch x → sensory x) := by
  have h := time _ objectOfMemory
  have p := singular _ h
  exact ⟨⟨h,p,allocation _ p⟩,fun x k => allocation _ (singular _ (time _ k))⟩

/-- ST I. 79.6, arg. 3 The objector’s two actualities. -/
theorem equating_every_present_intelligible_species_with_an_act_of_thought_rules_out_unconsidered_retention
    (Kind : Type)
    (present actualized thinking : Kind → Prop)
    (form : ∀ x, present x → actualized x)
    (exercise : ∀ x, actualized x → thinking x)
    : ¬ (∃ x, present x ∧ ¬ thinking x) := by
  rintro ⟨x,h,n⟩
  exact n (exercise _ (form _ h))

/-- ST I. 79.6, s. c. Memory in Augustine’s single mind. -/
theorem augustines_three_names_in_one_mind_include_memory_under_the_same_mental_bearer
    (Person Kind : Type)
    (memory understanding will : Kind)
    (mind : Person)
    (bearer : Kind → Person)
    (inMind : Kind → Person → Prop)
    (unity : bearer memory = mind ∧ bearer understanding = mind ∧ bearer will = mind)
    (belongs : ∀ k, inMind k (bearer k))
    : (inMind memory mind ∧ inMind understanding mind ∧ inMind will mind) ∧ (∃ x, inMind memory x ∧ inMind understanding x) := by
  have m := unity.1 ▸ belongs memory
  have i := unity.2.1 ▸ belongs understanding
  exact ⟨⟨m,i,unity.2.2 ▸ belongs will⟩,⟨mind,m,i⟩⟩

/-- ST I. 79.6, co. Why Avicenna invokes a fresh reception. -/
theorem avicenna_distinguishes_a_sensory_store_from_a_readiness_to_receive_an_intelligible_form_again
    (Kind : Type)
    (form : Kind)
    (present thought practised ready : Kind → Prop)
    (principle : ∀ x, present x → thought x)
    (turnsAway : ¬ thought form)
    (learner : practised form)
    (disposition : ∀ x, practised x → ready x)
    : (ready form ∧ ¬ present form) ∧ ¬ (∀ x, ready x → present x) := by
  have r := disposition _ learner
  have n : ¬ present form := fun h => turnsAway (principle _ h)
  exact ⟨⟨r,n⟩,fun all => n (all _ r)⟩

/-- ST I. 79.6, co. The healed eye in Avicenna’s own account. -/
theorem avicenna_distinguishes_the_initial_acquisition_of_readiness_from_its_exercise_in_a_later_act
    (Kind : Type)
    (untrained trained : Kind)
    (lacksSkill ready canReturn mustRelearn : Kind → Prop)
    (before : lacksSkill untrained)
    (acquisition : ∀ x, lacksSkill x → ¬ ready x)
    (after : ready trained)
    (returns : ∀ x, ready x → canReturn x)
    (noRepeat : ∀ x, canReturn x → ¬ mustRelearn x)
    : (untrained ≠ trained ∧ canReturn trained ∧ ¬ mustRelearn trained) ∧ ¬ (∀ x, canReturn x → mustRelearn x) := by
  have c := returns _ after
  have n := noRepeat _ c
  exact ⟨⟨fun e => acquisition _ before (e ▸ after),c,n⟩,fun all => n (all _ c)⟩

/-- ST I. 79.6, co. Aristotle’s qualified potentiality after learning. -/
theorem an_acquired_disposition_can_enable_self_initiated_thought_while_the_learner_is_currently_inactive
    (Kind : Type)
    (theoremKnown : Kind)
    (learned retained attends : Kind → Prop)
    (memory : Prop)
    (knowledge : learned theoremKnown)
    (quiet : ¬ attends theoremKnown)
    (reading : ∀ x, learned x → retained x)
    (meaning : (∃ x, retained x ∧ ¬ attends x) → memory)
    : (retained theoremKnown ∧ ¬ attends theoremKnown ∧ memory) ∧ ¬ (∀ x, retained x → attends x) := by
  have r := reading _ knowledge
  have m := intellectual_memory_as_retaining_an_unconsidered_species Kind theoremKnown learned retained attends memory knowledge quiet reading meaning
  exact ⟨⟨r,quiet,m⟩,fun all => quiet (all _ r)⟩

/-- ST I. 79.6, co. The argument from the stability of the recipient. -/
theorem the_stability_argument_needs_retention_to_follow_the_mode_of_the_receiver_under_both_proposed_origins_of_the_species
    (Person Kind : Type)
    (matter intellect : Person)
    (fromSense fromAbove received : Kind → Prop)
    (holdsAfter : Person → Kind → Prop)
    (atLeastAsStable : Person → Person → Prop)
    (comparison : atLeastAsStable intellect matter)
    (available : ∀ f, fromSense f ∨ fromAbove f → received f)
    (bodily : ∀ f, received f → holdsAfter matter f)
    (transfer : ∀ a b f, atLeastAsStable a b → holdsAfter b f → holdsAfter a f)
    : (∀ f, fromSense f → holdsAfter intellect f) ∧ (∀ f, fromAbove f → holdsAfter intellect f) := by
  exact ⟨fun f h => transfer _ _ _ comparison (bodily _ (available _ (Or.inl h))),fun f h => transfer _ _ _ comparison (bodily _ (available _ (Or.inr h)))⟩

/-- ST I. 79.6, co. Two definitions of memory. -/
theorem retention_of_a_species_and_recognition_of_a_sensible_as_dated_have_different_extensions
    (Kind : Type)
    (universalForm sensible : Kind)
    (retained dated intellectual : Kind → Prop)
    (first : retained universalForm ∧ intellectual universalForm ∧ ¬ dated universalForm)
    (second : retained sensible ∧ dated sensible)
    : (∃ x, retained x ∧ intellectual x ∧ ¬ dated x) ∧ (∃ x, retained x ∧ dated x) ∧ universalForm ≠ sensible := by
  exact ⟨⟨_,first⟩,⟨_,second⟩,fun e => first.2.2 (e ▸ second.2)⟩

/-- ST I. 79.6, ad 1 What the shared name leaves open. -/
theorem bodily_retention_in_the_animal_and_intellectual_retention_by_the_soul_itself_do_not_have_the_same_subject
    (Person Kind : Type)
    (composite mind : Person)
    (sensory intelligible : Kind)
    (bearer : Kind → Person)
    (usesOrgan : Kind → Prop)
    (sensoryMemory : bearer sensory = composite ∧ usesOrgan sensory)
    (intellectualMemory : bearer intelligible = mind ∧ ¬ usesOrgan intelligible)
    (distinction : composite ≠ mind)
    : (bearer sensory ≠ bearer intelligible ∧ sensory ≠ intelligible) ∧ ¬ (∀ k, bearer k = mind → usesOrgan k) := by
  have d : bearer sensory ≠ bearer intelligible := fun e => distinction (sensoryMemory.1.symm.trans (e.trans intellectualMemory.1))
  exact ⟨⟨d,fun e => d (congrArg bearer e)⟩,fun all => intellectualMemory.2 (all _ intellectualMemory.1)⟩

/-- ST I. 79.6, ad 2 The time of an act and the nature it reaches. -/
theorem remembering_ones_earlier_act_of_understanding_does_not_make_the_nature_understood_essentially_past
    (Person Kind : Type)
    (yesterday today : Person)
    (oneNature : Kind)
    (timeOf : Person → Nat)
    (objectOf : Person → Kind)
    (reflectsOn : Person → Person → Prop)
    (essentiallyAt : Kind → Nat → Prop)
    (earlier : timeOf yesterday < timeOf today)
    (common : objectOf yesterday = oneNature ∧ objectOf today = oneNature)
    (reflection : reflectsOn today yesterday)
    (formal : ∀ k n, essentiallyAt k n → (∀ a, objectOf a = k → timeOf a = n))
    : (reflectsOn today yesterday ∧ objectOf yesterday = objectOf today ∧ yesterday ≠ today) ∧ ¬ essentiallyAt oneNature (timeOf yesterday) := by
  have d : timeOf yesterday ≠ timeOf today := Nat.ne_of_lt earlier
  exact ⟨⟨reflection,common.1.trans common.2.symm,fun e => d (congrArg timeOf e)⟩,fun h => d (formal _ _ h today common.2).symm⟩

/-- ST I. 79.6, ad 3 A three-state test of the objection. -/
theorem the_acquired_middle_state_retains_the_form_and_can_resume_consideration_without_itself_being_current_consideration

    : (hasIntelligibleForm79 .habitual ∧ isAbleToResume79 .habitual ∧ ¬ isConsidering79 .habitual) ∧ ¬ isAbleToResume79 .beforeLearning ∧ isConsidering79 .considering ∧ ¬ (∀ s, hasIntelligibleForm79 s → isConsidering79 s) := by
  exact ⟨⟨True.intro,True.intro,id⟩,id,True.intro,fun all => all .habitual True.intro⟩

end Aquinas.Prima
