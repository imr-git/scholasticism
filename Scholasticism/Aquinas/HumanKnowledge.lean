import Scholasticism.Aquinas.RationalChoice

namespace Aquinas.Prima

/-- ST I.84.1. Knowing material things immaterially. -/
theorem the_mode_of_a_known_form_follows_its_recipient
    (E F : Type)
    (body intellect : E)
    (form : F)
    (bodily immaterial : E → Prop)
    (received : E → F → Prop)
    (immaterialReception : E → F → Prop)
    (external : bodily body)
    (inMind : received intellect form)
    (intellectual : immaterial intellect)
    (reception : ∀ r f, immaterial r → received r f → immaterialReception r f)
    : bodily body ∧ immaterialReception intellect form := ⟨external, reception intellect form intellectual inMind⟩

/-- ST I.84.2. Knowing all bodies through one’s own essence. -/
theorem knowledge_of_all_through_essence_is_unique_to_the_first_cause
    (E : Type)
    (god soul : E)
    (knowsAllByEssence containsAllImmaterially : E → Prop)
    (range : ∀ x, knowsAllByEssence x → containsAllImmaterially x)
    (causality : ∀ x, containsAllImmaterially x → x = god)
    (creature : soul ≠ god)
    : ¬ knowsAllByEssence soul := fun h => creature (causality soul (range soul h))

/-- ST I.84.3. The test case of a missing sense. -/
theorem the_missing_sense_tests_the_innate_species_account
    (E F : Type)
    (learner : E)
    (color : F)
    (hasInnate canKnow : E → F → Prop)
    (universalStore : Prop)
    (stock : universalStore → ∀ x f, hasInnate x f)
    (availability : ∀ x f, hasInnate x f → canKnow x f)
    (missing : ¬ canKnow learner color)
    : ¬ universalStore := fun h => missing (availability learner color (stock h learner color))

/-- ST I.84.4. Species received from a separate intellect. -/
theorem a_separate_source_alone_cannot_explain_sense_specific_dependence
    (E F : Type)
    (learner : E)
    (color : F)
    (turnsToSource receives : E → F → Prop)
    (otherSenseCalls : E → Prop)
    (directInflux : Prop)
    (prompt : otherSenseCalls learner)
    (accessByOther : ∀ x f, directInflux → otherSenseCalls x → turnsToSource x f)
    (transmission : ∀ x f, turnsToSource x f → receives x f)
    (absent : ¬ receives learner color)
    : ¬ directInflux := fun h => absent (transmission learner color (accessByOther learner color h prompt))

/-- ST I.84.5. Knowing in eternal reasons. -/
theorem a_participated_light_can_ground_knowledge_without_vision_of_its_source
    (E F : Type)
    (mind divineLight : E)
    (nature : F)
    (participates sees : E → E → Prop)
    (perceives learnsUnder : E → F → Prop)
    (participation : participates mind divineLight)
    (experience : perceives mind nature)
    (cognition : ∀ x l f, participates x l → perceives x f → learnsUnder x f)
    (ordinary : ¬ sees mind divineLight)
    : learnsUnder mind nature ∧ ¬ sees mind divineLight := ⟨cognition mind divineLight nature participation experience, ordinary⟩

/-- ST I.84.6. The contribution of sensible cognition. -/
theorem sensory_origin_and_intellectual_actualization_both_contribute
    (E F : Type)
    (image : E)
    (nature : F)
    (sensible : E → Prop)
    (represents : E → F → Prop)
    (abstracted actual : F → Prop)
    (sufficientAlone : E → Prop)
    (sense : sensible image)
    (content : represents image nature)
    (abstraction : ∀ i f, sensible i → represents i f → abstracted f)
    (light : ∀ f, abstracted f → actual f)
    (limit : ∀ i f, represents i f → abstracted f → ¬ sufficientAlone i)
    : actual nature ∧ ¬ sufficientAlone image := by
  have h := abstraction image nature sense content
  exact ⟨light nature h, limit image nature content h⟩

/-- ST I.84.7. Turning to sensory images. -/
theorem embodied_understanding_requires_a_return_to_phantasms
    (E F : Type)
    (mind : E)
    (nature : F)
    (understands considersInParticular turnsToImage : E → F → Prop)
    (act : understands mind nature)
    (embodiedObject : ∀ x f, understands x f → considersInParticular x f)
    (access : ∀ x f, considersInParticular x f → turnsToImage x f)
    : turnsToImage mind nature := access mind nature (embodiedObject mind nature act)

/-- ST I.84.8. Judgment when sensory access is bound. -/
theorem suspension_of_sense_limits_complete_judgment
    (E : Type)
    (dreamer : E)
    (perfectJudgment comparesToThings sensoryAccess : E → Prop)
    (standard : ∀ x, perfectJudgment x → comparesToThings x)
    (empirical : ∀ x, comparesToThings x → sensoryAccess x)
    (suspension : ¬ sensoryAccess dreamer)
    : ¬ perfectJudgment dreamer := fun h => suspension (empirical dreamer (standard dreamer h))

/-- ST I.85.1. Abstraction from individuating matter. -/
theorem abstraction_leaves_individuating_matter_out_of_consideration
    (E F : Type)
    (image : E)
    (nature : F)
    (presents : E → F → Prop)
    (individuallyConditioned : E → Prop)
    (understoodApart abstractedFrom : F → E → Prop)
    (content : presents image nature)
    (material : individuallyConditioned image)
    (act : understoodApart nature image)
    (abstraction : ∀ i f, presents i f → individuallyConditioned i → understoodApart f i → abstractedFrom f i)
    : abstractedFrom nature image := abstraction image nature content material act

/-- ST I.85.2. The intelligible species as that by which we understand. -/
theorem external_subject_matter_excludes_science_of_images_alone
    (E : Type)
    (stone : E)
    (scientificObject understood internalSpecies : E → Prop)
    (science : scientificObject stone)
    (intellectual : ∀ x, scientificObject x → understood x)
    (external : ¬ internalSpecies stone)
    : ¬ (∀ x, understood x → internalSpecies x) := fun internal => external (internal stone (intellectual stone science))

/-- ST I.85.3. Sense priority and intellectual priority. -/
theorem indistinct_grasp_of_a_kind_precedes_distinct_understanding
    (E : Type)
    (living animal human : E)
    (isBroader earlier : E → E → Prop)
    (generic : isBroader living animal)
    (specific : isBroader animal human)
    (discovery : ∀ x y, isBroader x y → earlier x y)
    (ordered : ∀ x y z, earlier x y → earlier y z → earlier x z)
    : earlier living human := ordered living animal human (discovery living animal generic) (discovery animal human specific)

/-- ST I.85.4. Many things understood as one. -/
theorem distinct_simultaneous_intelligibles_require_a_common_form
    (E F : Type)
    (aThing bThing : E)
    (moment : F)
    (independentlyAttended : E → F → Prop)
    (speciesAt : F → E)
    (speciesOf : E → E)
    (distinct : speciesOf aThing ≠ speciesOf bThing)
    (single : ∀ x t, independentlyAttended x t → speciesOf x = speciesAt t)
    : ¬ (independentlyAttended aThing moment ∧ independentlyAttended bThing moment) := fun ⟨a, b⟩ => distinct ((single aThing moment a).trans (single bThing moment b).symm)

/-- ST I.85.5. Composition and division. -/
theorem successive_apprehension_requires_judgment_to_join_what_is_learned
    (E F : Type)
    (subject property : E)
    (first later : F)
    (grasps : F → E → Prop)
    (judgesTogether : E → E → Prop)
    (completesKnowledge : E → E → Prop)
    (initial : grasps first subject)
    (discovery : grasps later property)
    (connection : ∀ x y, grasps first x → grasps later y → completesKnowledge x y → judgesTogether x y)
    (completion : completesKnowledge subject property)
    : judgesTogether subject property := connection subject property initial discovery completion

/-- ST I.85.6. How error enters an account of essence. -/
theorem a_false_definition_can_arise_by_assigning_it_to_another_kind
    (E : Type)
    (circle triangle : E)
    (definitionOf : E → E)
    (applies : E → E → Prop)
    (distinct : circle ≠ triangle)
    (proper : ∀ x y, applies (definitionOf x) y → x = y)
    : ¬ applies (definitionOf circle) triangle := fun h => distinct (proper circle triangle h)

/-- ST I.85.7. Degrees of understanding the same object. -/
theorem one_truth_can_be_understood_with_different_degrees_of_clarity
    (E F G : Type)
    (first second : E)
    (speciesOf : E → F)
    (clarity : E → G)
    (shared : F)
    (sameA : speciesOf first = shared)
    (sameB : speciesOf second = shared)
    (grade : clarity first ≠ clarity second)
    : speciesOf first = speciesOf second ∧ first ≠ second := ⟨sameA.trans sameB.symm, fun h => grade (congrArg clarity h)⟩

/-- ST I.85.8. Three senses of indivisibility. -/
theorem a_privative_definition_presupposes_knowledge_of_its_positive_term
    (E : Type)
    (point part : E)
    (privativelyDefinedThrough priorInKnowledge : E → E → Prop)
    (usesInAccount : E → E → Prop)
    (definition : privativelyDefinedThrough point part)
    (analysisRule : ∀ x y, privativelyDefinedThrough x y → usesInAccount x y)
    (order : ∀ x y, usesInAccount x y → priorInKnowledge y x)
    : priorInKnowledge part point := order point part (analysisRule point part definition)

/-- ST I.86.1. Knowing the individual materially. -/
theorem indirect_singular_knowledge_through_a_return_to_the_image
    (E F : Type)
    (socrates : E)
    (image : F)
    (depicts : F → E → Prop)
    (consulted : F → Prop)
    (indirectlyKnown directlyUniversal : E → Prop)
    (singular : E → Prop)
    (picture : depicts image socrates)
    (reflection : consulted image)
    (route : ∀ i x, consulted i → depicts i x → indirectlyKnown x)
    (individual : singular socrates)
    (abstraction : ∀ x, singular x → ¬ directlyUniversal x)
    : indirectlyKnown socrates ∧ ¬ directlyUniversal socrates := ⟨route image socrates reflection picture, abstraction socrates individual⟩

/-- ST I.86.2. An infinite succession and its stages. -/
theorem potentially_unbounded_enumeration_has_no_last_stage
    (E : Type)
    (beyond : E → E → Prop)
    (stageExhausts : E → Prop)
    (extension : ∀ n, ∃ m, beyond m n)
    (exhaustive : ∀ n, stageExhausts n → ∀ m, ¬ beyond m n)
    : ¬ (∃ n, stageExhausts n) := fun ⟨n, done⟩ => (extension n).elim (fun m further => exhaustive n done m further)

/-- ST I.86.3. The necessary aspect of a contingent event. -/
theorem a_contingent_run_can_have_a_necessary_consequence
    (E : Type)
    (running moving : E → Prop)
    (now thenState : E)
    (inMotion : running now)
    (atRestFromRunning : ¬ running thenState)
    (nature : ∀ s, running s → moving s)
    : moving now ∧ ¬ (∀ s, running s) := ⟨nature now inMotion, fun h => atRestFromRunning (h thenState)⟩

/-- ST I.86.4. Future events known through their causes. -/
theorem knowledge_from_a_necessary_cause_differs_from_conjecture
    (E : Type)
    (eclipse storm : E)
    (necessaryCause usualCause certain forecast : E → Prop)
    (astronomy : necessaryCause eclipse)
    (weather : usualCause storm)
    (demonstration : ∀ x, necessaryCause x → certain x)
    (tendency : ∀ x, usualCause x → forecast x)
    : certain eclipse ∧ forecast storm := ⟨demonstration eclipse astronomy, tendency storm weather⟩

end Aquinas.Prima
