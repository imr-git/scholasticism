import Scholasticism.Aquinas.VitalPowers

namespace Aquinas.Prima

/-- ST I.79.1. Intellect as an operative power. -/
theorem the_created_intellectual_power_differs_from_essence
    (E F : Type)
    (intellect essence : E)
    (thinking existing : F)
    (actualizes : E → F)
    (faculty : actualizes intellect = thinking)
    (substantial : actualizes essence = existing)
    (creature : thinking ≠ existing)
    : intellect ≠ essence := fun h => creature (faculty.symm.trans ((congrArg actualizes h).trans substantial))

/-- ST I.79.2. Receptivity without loss. -/
theorem learning_instantiates_reception_in_the_broad_sense
    (E F : Type)
    (learner : E)
    (truth : F)
    (initiallyPotential laterActual receives : E → F → Prop)
    (receptive : E → Prop)
    (before : initiallyPotential learner truth)
    (afterward : laterActual learner truth)
    (acquisition : ∀ x f, initiallyPotential x f → laterActual x f → receives x f)
    (classification : ∀ x f, receives x f → receptive x)
    : receptive learner := classification learner truth (acquisition learner truth before afterward)

/-- ST I.79.3. The agent intellect and abstraction. -/
theorem an_actual_intelligible_requires_an_actualizing_principle
    (E F : Type)
    (sensed : F)
    (potentiallyIntelligible understood : F → Prop)
    (abstracts : E → F → Prop)
    (agentPower : E → Prop)
    (matter : potentiallyIntelligible sensed)
    (knowledge : understood sensed)
    (reduction : ∀ f, potentiallyIntelligible f → understood f → ∃ x, abstracts x f)
    (operation : ∀ x f, abstracts x f → agentPower x)
    : ∃ x, agentPower x ∧ abstracts x sensed := by
  obtain ⟨x, act⟩ := reduction sensed matter knowledge
  exact ⟨x, operation x sensed act, act⟩

/-- ST I.79.4. The human soul’s own agent power. -/
theorem participated_intellectual_light_is_intrinsic_to_the_soul
    (E F : Type)
    (human divine : E)
    (abstraction : F)
    (personallyPerforms : E → F → Prop)
    (intrinsicPower : E → F → Prop)
    (participates : E → E → Prop)
    (experience : personallyPerforms human abstraction)
    (intrinsic : ∀ x obj, personallyPerforms x obj → intrinsicPower x obj)
    (receivedLight : participates human divine)
    : intrinsicPower human abstraction ∧ participates human divine := ⟨intrinsic human abstraction experience, receivedLight⟩

/-- ST I.79.5. Many souls and many agent intellects. -/
theorem agent_intellects_are_individuated_by_their_bearers
    (E F : Type)
    (firstSoul secondSoul : E)
    (agentOf : E → F)
    (bearer : F → E)
    (different : firstSoul ≠ secondSoul)
    (inherence : ∀ x, bearer (agentOf x) = x)
    : agentOf firstSoul ≠ agentOf secondSoul := fun h => different ((inherence firstSoul).symm.trans ((congrArg bearer h).trans (inherence secondSoul)))

/-- ST I.79.6. Intellectual memory in a broad sense. -/
theorem intellectual_memory_as_retaining_an_unconsidered_species
    (E : Type)
    (species : E)
    (learned retained considered : E → Prop)
    (memoryInBroadSense : Prop)
    (science : learned species)
    (quiet : ¬ considered species)
    (persistence : ∀ x, learned x → retained x)
    (memory : (∃ x, retained x ∧ ¬ considered x) → memoryInBroadSense)
    : memoryInBroadSense := memory ⟨species, persistence species science, quiet⟩

/-- ST I.79.7. Intellectual retention and reception. -/
theorem retention_and_reception_belong_to_one_possible_intellect
    (E F : Type)
    (memory reception : E)
    (intelligible : F)
    (formalObject : E → F)
    (mode : E → F)
    (receptiveMode : F)
    (sameObject : formalObject memory = intelligible ∧ formalObject reception = intelligible)
    (sameMode : mode memory = receptiveMode ∧ mode reception = receptiveMode)
    (specification : ∀ x y, formalObject x = formalObject y → mode x = mode y → x = y)
    : memory = reception := specification memory reception (sameObject.1.trans sameObject.2.symm) (sameMode.1.trans sameMode.2.symm)

/-- ST I.79.8. Reason and intellect. -/
theorem reasoning_starts_and_ends_in_the_power_of_understanding
    (E F : Type)
    (reason understanding : E)
    (initialPrinciple conclusion : F)
    (powerAt : F → E)
    (start : powerAt initialPrinciple = understanding)
    (endAct : powerAt conclusion = reason)
    (oneMovement : powerAt initialPrinciple = powerAt conclusion)
    : reason = understanding := endAct.symm.trans (oneMovement.symm.trans start)

/-- ST I.79.9. Eternal standards and temporal affairs. -/
theorem higher_and_lower_reason_share_a_faculty_across_distinct_offices
    (E F : Type)
    (eternal temporal : E)
    (wisdom science : F)
    (powerAt habitAt : E → F)
    (ascent : powerAt temporal = powerAt eternal)
    (higher : habitAt eternal = wisdom)
    (lower : habitAt temporal = science)
    (difference : wisdom ≠ science)
    : powerAt temporal = powerAt eternal ∧ habitAt temporal ≠ habitAt eternal := ⟨ascent, fun h => difference (higher.symm.trans (h.symm.trans lower))⟩

/-- ST I.79.10. Potentiality, habit and actual consideration. -/
theorem one_possible_intellect_is_named_at_several_stages
    (E F : Type)
    (capacity science contemplation : E)
    (faculty : E → F)
    (bearer : F)
    (secondAct : E → Prop)
    (possible : faculty capacity = bearer)
    (habituated : faculty science = bearer)
    (exercised : faculty contemplation = bearer)
    (inAct : secondAct contemplation)
    (mereCapacity : ¬ secondAct capacity)
    : faculty capacity = faculty science ∧ faculty science = faculty contemplation ∧ capacity ≠ contemplation := ⟨possible.trans habituated.symm, habituated.trans exercised.symm, fun h => mereCapacity (h.symm ▸ inAct)⟩

/-- ST I.79.11. Practical and speculative intellect. -/
theorem practical_and_speculative_thought_share_a_formal_object
    (E F : Type)
    (practical speculative : E)
    (truth : F)
    (objectOf : E → F)
    (facultyFor : F → E)
    (exercisedPower : E → E)
    (objectP : objectOf practical = truth)
    (objectS : objectOf speculative = truth)
    (specification : ∀ a, exercisedPower a = facultyFor (objectOf a))
    : exercisedPower practical = exercisedPower speculative := by
  rw [specification practical, specification speculative, objectP, objectS]

/-- ST I.79.12. First practical principles and synderesis. -/
theorem synderesis_is_the_habit_of_practical_first_principles
    (E : Type)
    (synderesis firstPractical : E)
    (graspedBy : E → E)
    (naturalHabit power : E → Prop)
    (principles : graspedBy firstPractical = synderesis)
    (natural : naturalHabit (graspedBy firstPractical))
    (distinction : ∀ h, naturalHabit h → ¬ power h)
    : naturalHabit synderesis ∧ ¬ power synderesis := by
  have habit : naturalHabit synderesis := principles ▸ natural
  exact ⟨habit, distinction synderesis habit⟩

/-- ST I.79.13. Conscience as an act. -/
theorem conscience_applies_knowledge_to_an_individual_deed
    (E F : Type)
    (conscience : E)
    (act : F)
    (applies : E → F → Prop)
    (operation faculty : E → Prop)
    (particular : applies conscience act)
    (exercise : ∀ x d, applies x d → operation x)
    (distinction : ∀ x, operation x → ¬ faculty x)
    : operation conscience ∧ ¬ faculty conscience := ⟨exercise conscience act particular, distinction conscience (exercise conscience act particular)⟩

end Aquinas.Prima
