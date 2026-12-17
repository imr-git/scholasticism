import Scholasticism.Aquinas.HumanSoul

namespace Aquinas.Prima

/-- ST I.77.1. First actuality and the capacity for a second act. -/
theorem a_living_subject_can_lack_a_second_actuality
    (E F : Type)
    (soul sight : E)
    (sleeper : F)
    (presentIn : E → F → Prop)
    (seeing : F → Prop)
    (alive : presentIn soul sleeper)
    (asleep : ¬ seeing sleeper)
    (identification : soul = sight → ∀ x, presentIn soul x → seeing x)
    : soul ≠ sight := fun h => asleep (identification h sleeper alive)

/-- ST I.77.2. Several powers in a single human soul. -/
theorem diverse_formal_operations_require_more_than_one_power
    (E F : Type)
    (sensitive intellectual : F)
    (formalKind : F → F)
    (facultyOf : F → E)
    (determinesKind : E → F)
    (different : formalKind sensitive ≠ formalKind intellectual)
    (principle : ∀ f, formalKind f = determinesKind (facultyOf f))
    : facultyOf sensitive ≠ facultyOf intellectual := fun h => different ((principle sensitive).trans ((congrArg determinesKind h).trans (principle intellectual).symm))

/-- ST I.77.3. Formal objects and incidental differences. -/
theorem formal_objects_distinguish_sight_and_hearing
    (E F : Type)
    (sight hearing : E)
    (color sound : F)
    (formalObject : E → F)
    (visual : formalObject sight = color)
    (auditory : formalObject hearing = sound)
    (diverse : color ≠ sound)
    : sight ≠ hearing := fun h => diverse (visual.symm.trans ((congrArg formalObject h).trans auditory))

/-- ST I.77.4. Priority by perfection and by generation. -/
theorem generation_and_perfection_reverse_the_order_of_faculties
    (E : Type)
    (intellect sense : E)
    (directs prepares earlierInNature earlierInGeneration : E → E → Prop)
    (direction : directs intellect sense)
    (preparation : prepares sense intellect)
    (perfection : ∀ x y, directs x y → earlierInNature x y)
    (development : ∀ x y, prepares x y → earlierInGeneration x y)
    : earlierInNature intellect sense ∧ earlierInGeneration sense intellect := ⟨perfection intellect sense direction, development sense intellect preparation⟩

/-- ST I.77.5. The subject in which a power inheres. -/
theorem the_subject_of_a_power_follows_the_subject_of_its_operation
    (E F G : Type)
    (sight intellect : E)
    (seeing thinking : F)
    (compound soul : G)
    (actOf : E → F)
    (subjectOfAct : F → G)
    (subjectOfPower : E → G)
    (relation : ∀ p, subjectOfPower p = subjectOfAct (actOf p))
    (sAct : actOf sight = seeing)
    (iAct : actOf intellect = thinking)
    (senseSubject : subjectOfAct seeing = compound)
    (intellectSubject : subjectOfAct thinking = soul)
    : subjectOfPower sight = compound ∧ subjectOfPower intellect = soul := by
  constructor
  · simpa only [sAct, senseSubject] using relation sight
  · simpa only [iAct, intellectSubject] using relation intellect

/-- ST I.77.6. Powers proceed from the actuality of their subject. -/
theorem the_essence_of_the_soul_is_the_root_of_both_kinds_of_power
    (E F : Type)
    (soul bodySoul : E)
    (bearer : F → E)
    (rootedIn : F → E → Prop)
    (actualThrough : E → E → Prop)
    (subjects : ∀ p, bearer p = soul ∨ bearer p = bodySoul)
    (own : actualThrough soul soul)
    (composite : actualThrough bodySoul soul)
    (emanation : ∀ p x, actualThrough (bearer p) x → rootedIn p x)
    : ∀ p, rootedIn p soul := by
  intro p
  apply emanation
  rcases subjects p with h | h
  · simpa only [h] using own
  · simpa only [h] using composite

/-- ST I.77.7. One power mediating another. -/
theorem a_higher_power_can_be_an_end_and_a_lower_one_a_preparation
    (E : Type)
    (intellect sense : E)
    (forSakeOf prepares finalPrinciple receptivePrinciple : E → E → Prop)
    (endRelation : forSakeOf sense intellect)
    (developmental : prepares sense intellect)
    (endRule : ∀ x y, forSakeOf x y → finalPrinciple y x)
    (receptiveRule : ∀ x y, prepares x y → receptivePrinciple x y)
    : finalPrinciple intellect sense ∧ receptivePrinciple sense intellect := ⟨endRule sense intellect endRelation, receptiveRule sense intellect developmental⟩

/-- ST I.77.8. Powers after the destruction of their bodily subject. -/
theorem a_sensory_power_remains_in_its_root_after_separation
    (E F : Type)
    (vision : E)
    (compound soul : F)
    (subjectOf rootOf : E → F)
    (survives : F → Prop)
    (actualPower virtualPower : E → Prop)
    (subject : subjectOf vision = compound)
    (root : rootOf vision = soul)
    (lost : ¬ survives compound)
    (retained : survives soul)
    (inherence : ∀ p, actualPower p → survives (subjectOf p))
    (radical : ∀ p, survives (rootOf p) → virtualPower p)
    : ¬ actualPower vision ∧ virtualPower vision := by
  constructor
  · intro h
    exact lost (subject ▸ inherence vision h)
  · apply radical
    simpa only [root] using retained

/-- ST I.78.1. Why five kinds of power yield different counts of life. -/
theorem appetite_adds_a_faculty_without_an_extra_grade_of_sensitive_life
    (E : Type)
    (sensitive appetite localMotion : E → Prop)
    (shellfish : E)
    (animal : sensitive shellfish)
    (desire : ∀ x, sensitive x → appetite x)
    (fixed : ¬ localMotion shellfish)
    : (∀ x, sensitive x → sensitive x ∧ appetite x) ∧ (∃ x, sensitive x ∧ ¬ localMotion x) := ⟨fun x s => ⟨s, desire x s⟩, ⟨shellfish, animal, fixed⟩⟩

/-- ST I.78.2. Nutrition, growth and reproduction. -/
theorem generation_reaches_another_individual
    (E : Type)
    (parent offspring : E)
    (generatedBy nourishedBy : E → E → Prop)
    (reproduction : generatedBy offspring parent)
    (selfCause : ∀ x, ¬ generatedBy x x)
    (nutrition : nourishedBy parent parent)
    : offspring ≠ parent ∧ nourishedBy parent parent := ⟨fun h => selfCause parent (h ▸ reproduction), nutrition⟩

/-- ST I.78.3. Natural and intentional reception in sense. -/
theorem incidental_heating_does_not_amount_to_sensing_heat
    (E : Type)
    (stone : E)
    (warmed receivesIntentionally sensesHeat : E → Prop)
    (heating : warmed stone)
    (inanimate : ¬ receivesIntentionally stone)
    (sensation : ∀ x, sensesHeat x → receivesIntentionally x)
    : warmed stone ∧ ¬ sensesHeat stone := ⟨heating, fun h => inanimate (sensation stone h)⟩

/-- ST I.78.4. Apprehending absent objects. -/
theorem pursuing_an_absent_object_requires_more_than_current_sensation
    (E F : Type)
    (animal : E)
    (food : F)
    (pursues present represented : E → F → Prop)
    (retains : E → F → Prop)
    (search : pursues animal food)
    (absence : ¬ present animal food)
    (guidance : ∀ x obj, pursues x obj → represented x obj)
    (absentImage : ∀ x obj, represented x obj → ¬ present x obj → retains x obj)
    : retains animal food := absentImage animal food (guidance animal food search) absence

end Aquinas.Prima
