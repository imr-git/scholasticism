import Scholasticism.Aquinas.AngelicNature

namespace Aquinas.Prima

/-- ST I.54.1. Substance and operation in an angel. -/
theorem a_created_intellect_is_not_subsistent_intellection
    (E F : Type)
    (angel god : E)
    (substance operation : E → F)
    (subsistentIntellect : E → Prop)
    (created : angel ≠ god)
    (identity : ∀ x, substance x = operation x → subsistentIntellect x)
    (unique : ∀ x, subsistentIntellect x → x = god)
    : substance angel ≠ operation angel := fun same => created (unique angel (identity angel same))

/-- ST I.54.2. Operation and act of existence. -/
theorem bounded_created_existence_and_intentional_scope
    (E F : Type)
    (angel : E)
    (being understanding : E → F)
    (openInScope : F → Prop)
    (intentional : openInScope (understanding angel))
    (specific : ¬ openInScope (being angel))
    : understanding angel ≠ being angel := fun id => specific (id ▸ intentional)

/-- ST I.54.3. Operative power and essence. -/
theorem distinct_acts_distinguish_essence_and_power
    (E F : Type)
    (essence capacity : E)
    (being intellection : F)
    (actualization : E → F)
    (substantial : actualization essence = being)
    (operative : actualization capacity = intellection)
    (distinct : being ≠ intellection)
    : essence ≠ capacity := fun same => distinct (substantial.symm.trans ((congrArg actualization same).trans operative))

/-- ST I.54.4. Which intellectual distinctions apply. -/
theorem the_human_distinction_of_agent_and_possible_intellect
    (E : Type)
    (angel : E)
    (needsAbstraction needsReception objectsMerelyPotential naturallyLacksSpecies : E → Prop)
    (agent : ∀ x, needsAbstraction x → objectsMerelyPotential x)
    (possible : ∀ x, needsReception x → naturallyLacksSpecies x)
    (given : ¬ objectsMerelyPotential angel ∧ ¬ naturallyLacksSpecies angel)
    : ¬ needsAbstraction angel ∧ ¬ needsReception angel := ⟨fun h => given.1 (agent angel h), fun h => given.2 (possible angel h)⟩

/-- ST I.54.5. Powers of an immaterial subject. -/
theorem no_angelic_sensory_power_operating_through_an_organ
    (E F : Type)
    (angel : E)
    (sensory : F → Prop)
    (belongsTo organIn : F → E → Prop)
    (organ : ∀ f x, sensory f → belongsTo f x → organIn f x)
    (separate : ∀ f, ¬ organIn f angel)
    : ∀ f, sensory f → ¬ belongsTo f angel := fun f sense h => separate f (organ f angel sense h)

/-- ST I.55.1. An angel requires intelligible species. -/
theorem one_finite_essence_cannot_represent_every_object
    (E F : Type)
    (essence : F)
    (known : E → Prop)
    (adequate : F → E → Prop)
    (knownThrough : E → F → Prop)
    (range : ∃ x, known x ∧ ¬ adequate essence x)
    (medium : ∀ x f, knownThrough x f → adequate f x)
    (forms : ∀ x, known x → ∃ f, knownThrough x f)
    : ∃ x f, knownThrough x f ∧ f ≠ essence := by
  obtain ⟨x, knownObject, limited⟩ := range
  obtain ⟨f, form⟩ := forms x knownObject
  exact ⟨x, f, form, fun id => limited (id ▸ medium x f form)⟩

/-- ST I.55.2. The origin of natural angelic species. -/
theorem connatural_species_without_sensory_abstraction
    (E F : Type)
    (angel : E)
    (naturalForm abstracted connatural : F → E → Prop)
    (needsSense : E → Prop)
    (sources : ∀ f, naturalForm f angel → abstracted f angel ∨ connatural f angel)
    (abstraction : ∀ f, abstracted f angel → needsSense angel)
    (incorporeal : ¬ needsSense angel)
    : ∀ f, naturalForm f angel → connatural f angel := by
  intro f h
  rcases sources f h with acquired | given
  · exact (incorporeal (abstraction f acquired)).elim
  · exact given

/-- ST I.55.3. Greater universality of an intelligible species. -/
theorem a_more_universal_species_can_cover_multiple_objects
    (E F : Type)
    (a b : E)
    (broad narrowA narrowB : F)
    (represents : F → E → Prop)
    (narrower : F → F → Prop)
    (included : narrower narrowA broad ∧ narrower narrowB broad)
    (known : represents narrowA a ∧ represents narrowB b)
    (comprehension : ∀ n u x, narrower n u → represents n x → represents u x)
    : represents broad a ∧ represents broad b := ⟨comprehension narrowA broad a included.1 known.1, comprehension narrowB broad b included.2 known.2⟩

/-- ST I.56.1. Self-knowledge through an angel's own form. -/
theorem an_immaterial_subsistent_form_knows_itself
    (E F : Type)
    (angel : E)
    (ownForm : E → F)
    (actuallyIntelligible presentIn knowsThrough : F → E → Prop)
    (immaterial : actuallyIntelligible (ownForm angel) angel)
    (subsistence : presentIn (ownForm angel) angel)
    (vision : ∀ f x, actuallyIntelligible f x → presentIn f x → knowsThrough f x)
    : knowsThrough (ownForm angel) angel := vision (ownForm angel) angel immaterial subsistence

/-- ST I.56.2. Knowledge of another angel. -/
theorem one_angel_knows_another_through_an_impressed_species
    (E F : Type)
    (a b : E)
    (angel : E → Prop)
    (speciesOf : E → F)
    (impressedIn represents : F → E → Prop)
    (knows : E → E → Prop)
    (gifts : ∀ x y, angel x → angel y → impressedIn (speciesOf y) x)
    (likeness : ∀ x, angel x → represents (speciesOf x) x)
    (act : ∀ f x y, impressedIn f x → represents f y → knows x y)
    : angel a → angel b → knows a b := fun ha hb => act (speciesOf b) a b (gifts a b ha hb) (likeness b hb)

/-- ST I.56.3. Knowing God through the angel's own likeness. -/
theorem natural_knowledge_of_god_by_created_likeness
    (E F : Type)
    (angel god : E)
    (ownForm : F)
    (knowsThrough : E → F → Prop)
    (images : F → E → Prop)
    (reachesByLikeness : E → E → Prop)
    (self : knowsThrough angel ownForm)
    (image : images ownForm god)
    (analogy : ∀ x f y, knowsThrough x f → images f y → reachesByLikeness x y)
    : reachesByLikeness angel god := analogy angel ownForm god self image

/-- ST I.57.1. Material objects under an immaterial mode. -/
theorem immaterial_knowledge_of_material_objects
    (E F : Type)
    (material : E → Prop)
    (speciesOf : E → F)
    (intelligibleForAngel : F → Prop)
    (represents : F → E → Prop)
    (divinePattern : ∀ x, material x → represents (speciesOf x) x)
    (gift : ∀ x, material x → intelligibleForAngel (speciesOf x))
    : ∀ x, material x → ∃ f, intelligibleForAngel f ∧ represents f x := fun x h => ⟨speciesOf x, gift x h, divinePattern x h⟩

/-- ST I.57.2. Singulars within angelic knowledge. -/
theorem impressed_species_disclose_individuating_features
    (E F : Type)
    (individual : E → Prop)
    (formOf : E → F)
    (presentsMatter presentsForm : F → E → Prop)
    (knownSingularly : E → Prop)
    (representation : ∀ x, individual x → presentsMatter (formOf x) x ∧ presentsForm (formOf x) x)
    (whole : ∀ f x, presentsMatter f x → presentsForm f x → knownSingularly x)
    : ∀ x, individual x → knownSingularly x := fun x h => whole (formOf x) x (representation x h).1 (representation x h).2

/-- ST I.57.3. Future events in their causes and in themselves. -/
theorem future_contingents_and_knowledge_by_causes
    (E : Type)
    (naturalFutureCertain knowsInCause fixedByCause seesAsPresent : E → Prop)
    (alternatives : ∀ x, naturalFutureCertain x → (knowsInCause x ∧ fixedByCause x) ∨ seesAsPresent x)
    (finite : ∀ x, ¬ seesAsPresent x)
    : ∀ x, ¬ fixedByCause x → ¬ naturalFutureCertain x := by
  intro x openFuture certainty
  rcases alternatives x certainty with causal | vision
  · exact openFuture causal.2
  · exact finite x vision

/-- ST I.57.4. Thoughts known from signs. -/
theorem signs_of_thought_and_unmanifested_free_thought
    (E : Type)
    (readsNaturally signOf knowsWillDirectly : E → Prop)
    (modes : ∀ t, readsNaturally t → signOf t ∨ knowsWillDirectly t)
    (innerChoice : ∀ t, ¬ knowsWillDirectly t)
    : ∀ t, ¬ signOf t → ¬ readsNaturally t := by
  intro t concealed knowledge
  rcases modes t knowledge with mark | choice
  · exact concealed mark
  · exact innerChoice t choice

/-- ST I.57.5. The mysteries of grace and divine disclosure. -/
theorem graced_disclosure_of_hidden_mysteries
    (E F : Type)
    (angel : E)
    (mystery : F)
    (naturallyKnown disclosed knownByGrace : E → F → Prop)
    (hidden : ¬ naturallyKnown angel mystery)
    (revelation : disclosed angel mystery)
    (reception : ∀ a f, disclosed a f → knownByGrace a f)
    : knownByGrace angel mystery ∧ ¬ naturallyKnown angel mystery := ⟨reception angel mystery revelation, hidden⟩

/-- ST I.58.1. Possession of knowledge and attention to the Word. -/
theorem habitual_science_and_uninterrupted_vision
    (E T : Type)
    (word : E)
    (blessed : T → Prop)
    (possessed considered : E → T → Prop)
    (beatitudeInAct : ∀ t, blessed t → considered word t)
    (actualPossession : ∀ x t, considered x t → possessed x t)
    : ∀ t, blessed t → possessed word t ∧ considered word t := fun t h => ⟨actualPossession word t (beatitudeInAct t h), beatitudeInAct t h⟩

/-- ST I.58.2. Multiple objects in one intellectual act. -/
theorem one_form_can_unite_several_objects_in_an_act
    (E F G : Type)
    (word : F)
    (inWord : E → Prop)
    (through : E → F → Prop)
    (actOf : F → G)
    (seenInAct : E → G → Prop)
    (medium : ∀ x, inWord x → through x word)
    (singleAct : ∀ x f, through x f → seenInAct x (actOf f))
    : ∀ x y, inWord x → inWord y → ∃ a, seenInAct x a ∧ seenInAct y a := fun x y hx hy => ⟨actOf word, singleAct x word (medium x hx), singleAct y word (medium y hy)⟩

/-- ST I.58.3. Conclusions seen in their principles. -/
theorem principles_contain_conclusions_without_acquisition_by_discourse
    (E : Type)
    (follows seenInPrinciple unknownUntilInference : E → Prop)
    (insight : ∀ x, follows x → seenInPrinciple x)
    (immediacy : ∀ x, seenInPrinciple x → ¬ unknownUntilInference x)
    : ∀ x, follows x → ¬ unknownUntilInference x := fun x h => immediacy x (insight x h)

/-- ST I.58.4. Complex contents under a simple act. -/
theorem simple_intuition_of_complex_truths
    (E F : Type)
    (thing : E)
    (properAccount : F)
    (seesEssence : E → F → Prop)
    (determinesComplex : F → E → Prop)
    (knownWithoutComposition : E → Prop)
    (apprehension : seesEssence thing properAccount)
    (contents : determinesComplex properAccount thing)
    (intuitive : ∀ x f, seesEssence x f → determinesComplex f x → knownWithoutComposition x)
    : knownWithoutComposition thing := intuitive thing properAccount apprehension contents

/-- ST I.58.5. Error outside the range of the natural account. -/
theorem natural_competence_does_not_warrant_a_supernatural_denial
    (E : Type)
    (naturallyFollows warrantedNaturally supernatural : E → Prop)
    (warrant : ∀ x, warrantedNaturally x → naturallyFollows x)
    (excess : ∀ x, supernatural x → ¬ naturallyFollows x)
    : ∀ x, supernatural x → ¬ warrantedNaturally x := fun x h w => excess x h (warrant x w)

/-- ST I.58.6. Morning and evening. -/
theorem morning_and_evening_knowledge_of_one_creature
    (E F : Type)
    (x : E)
    (exemplar ownNature : F)
    (originates terminates : E → F → Prop)
    (morning evening : E → F → Prop)
    (source : originates x exemplar)
    (realized : terminates x ownNature)
    (morningRule : ∀ a f, originates a f → morning a f)
    (eveningRule : ∀ a f, terminates a f → evening a f)
    : morning x exemplar ∧ evening x ownNature := ⟨morningRule x exemplar source, eveningRule x ownNature realized⟩

/-- ST I.58.7. When the two kinds of knowledge are distinct. -/
theorem distinguishing_acts_by_their_cognitive_media
    (E F : Type)
    (morning evening : E)
    (medium : E → F)
    (word innate : F)
    (first : medium morning = word)
    (second : medium evening = innate)
    (difference : word ≠ innate)
    : morning ≠ evening := fun same => difference (first.symm.trans ((congrArg medium same).trans second))

end Aquinas.Prima
