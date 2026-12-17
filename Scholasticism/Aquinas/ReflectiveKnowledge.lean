import Scholasticism.Aquinas.HumanKnowledge

namespace Aquinas.Prima

/-- ST I.87.1. Particular awareness and knowledge of the nature of mind. -/
theorem a_mind_perceives_its_existence_through_its_present_operation
    (E F : Type)
    (mind : E)
    (understanding : F)
    (performs : E → F → Prop)
    (awareOf : E → F → Prop)
    (selfPresent : E → Prop)
    (act : performs mind understanding)
    (reflexivity : ∀ x f, performs x f → awareOf x f)
    (recognition : ∀ x f, performs x f → awareOf x f → selfPresent x)
    : selfPresent mind := recognition mind understanding act (reflexivity mind understanding act)

/-- ST I.87.2. The evidence for possession of a habit. -/
theorem a_habit_is_detected_through_its_characteristic_act
    (E F : Type)
    (habit : E)
    (act : F)
    (produces : E → F → Prop)
    (perceived : F → Prop)
    (attributable : F → E → Prop)
    (recognized : E → Prop)
    (operation : produces habit act)
    (experience : perceived act)
    (characteristic : attributable act habit)
    (evidence : ∀ h f, produces h f → perceived f → attributable f h → recognized h)
    : recognized habit := evidence habit act operation experience characteristic

/-- ST I.87.3. Object, act, and power. -/
theorem the_external_object_is_prior_to_the_faculty_in_reflection
    (E : Type)
    (thing act intellect : E)
    (knownBefore : E → E → Prop)
    (objectFirst : knownBefore thing act)
    (actBeforePower : knownBefore act intellect)
    (transitive : ∀ x y z, knownBefore x y → knownBefore y z → knownBefore x z)
    : knownBefore thing intellect := transitive thing act intellect objectFirst actBeforePower

/-- ST I.87.4. Knowing an act of will. -/
theorem a_rational_inclination_is_intelligible_to_its_subject
    (E F : Type)
    (mind : E)
    (volition : F)
    (consequentOnIntellect intelligiblyPresent apprehends : E → F → Prop)
    (will : consequentOnIntellect mind volition)
    (mode : ∀ x a, consequentOnIntellect x a → intelligiblyPresent x a)
    (accessibility : ∀ x a, intelligiblyPresent x a → apprehends x a)
    : apprehends mind volition := accessibility mind volition (mode mind volition will)

/-- ST I.88.1. The direct object of embodied understanding. -/
theorem present_natural_cognition_does_not_grasp_a_separate_essence_directly
    (E : Type)
    (angel : E)
    (directlyGrasped abstractableFromImage separateEssence : E → Prop)
    (naturalScope : ∀ f, directlyGrasped f → abstractableFromImage f)
    (separation : separateEssence angel)
    (limit : ∀ f, separateEssence f → ¬ abstractableFromImage f)
    : ¬ directlyGrasped angel := fun h => limit angel separation (naturalScope angel h)

/-- ST I.88.2. The limit of repeated abstraction. -/
theorem further_abstraction_does_not_cross_an_essential_kind_difference
    (E F : Type)
    (matterForm angel : E)
    (kindOf : E → F)
    (abstractedFrom : E → E → Prop)
    (preservation : ∀ x y, abstractedFrom x y → kindOf x = kindOf y)
    (disparity : kindOf angel ≠ kindOf matterForm)
    : ¬ abstractedFrom angel matterForm := fun h => disparity (preservation angel matterForm h)

/-- ST I.88.3. Whether God is first known to us. -/
theorem knowledge_from_creatures_is_later_than_knowledge_of_the_effect
    (E : Type)
    (created god : E)
    (reachedThrough knownBefore : E → E → Prop)
    (firstKnown : E → Prop)
    (route : reachedThrough god created)
    (epistemic : ∀ x y, reachedThrough x y → knownBefore y x)
    (earliest : ∀ x, firstKnown x → ∀ y, ¬ knownBefore y x)
    : ¬ firstKnown god := fun h => earliest god h created (epistemic god created route)

/-- ST I.89.1. Understanding in the separated state. -/
theorem separation_allows_understanding_without_the_bodily_image
    (E : Type)
    (soul : E)
    (separated receivesIntelligibles understands usesOrgan : E → Prop)
    (state : separated soul)
    (communication : ∀ x, separated x → receivesIntelligibles x)
    (act : ∀ x, receivesIntelligibles x → understands x)
    (lack : ∀ x, separated x → ¬ usesOrgan x)
    : understands soul ∧ ¬ usesOrgan soul := ⟨act soul (communication soul state), lack soul state⟩

/-- ST I.89.2. Other souls and higher spirits. -/
theorem a_separated_soul_knows_its_peers_differently_from_angels
    (E : Type)
    (soul peer angel : E)
    (sameGrade exceeds : E → E → Prop)
    (adequate deficient : E → E → Prop)
    (peerRelation : sameGrade soul peer)
    (angelic : exceeds angel soul)
    (likeness : ∀ x y, sameGrade x y → adequate x y)
    (disparity : ∀ x y, exceeds y x → deficient x y)
    : adequate soul peer ∧ deficient soul angel := ⟨likeness soul peer peerRelation, disparity soul angel angelic⟩

/-- ST I.89.3. The breadth and precision of separated cognition. -/
theorem general_knowledge_of_natures_can_lack_specific_distinctness
    (E : Type)
    (natural coveredByLikeness broadlyKnown distinctlyKnown : E → Prop)
    (kind : E)
    (range : ∀ x, natural x → coveredByLikeness x)
    (reception : ∀ x, coveredByLikeness x → broadlyKnown x)
    (instanceKind : natural kind)
    (deficiency : ¬ distinctlyKnown kind)
    : (∀ x, natural x → broadlyKnown x) ∧ (∃ x, natural x ∧ ¬ distinctlyKnown x) := ⟨fun x n => reception x (range x n), ⟨kind, instanceKind, deficiency⟩⟩

/-- ST I.89.4. Determination to individual things. -/
theorem some_singulars_are_known_without_a_universal_range_over_them
    (E : Type)
    (familiar stranger : E)
    (determined known : E → Prop)
    (trace : determined familiar)
    (unfamiliar : ¬ determined stranger)
    (proper : ∀ x, known x ↔ determined x)
    : (∃ x, known x) ∧ ¬ (∀ x, known x) := ⟨⟨familiar, (proper familiar).mpr trace⟩, fun h => unfamiliar ((proper stranger).mp (h stranger))⟩

/-- ST I.89.5. Persistence of acquired science. -/
theorem the_intellectual_component_of_science_survives_separation
    (E : Type)
    (habit : E)
    (inIntellect losesSubject destroyedByContrary lost : E → Prop)
    (mental : inIntellect habit)
    (bearer : ∀ h, inIntellect h → ¬ losesSubject h)
    (alternatives : ∀ h, lost h → losesSubject h ∨ destroyedByContrary h)
    (noContrary : ¬ destroyedByContrary habit)
    : ¬ lost habit := fun h => (alternatives habit h).elim (bearer habit mental) noContrary

/-- ST I.89.6. The same intelligible species in a different mode of operation. -/
theorem retained_species_support_knowledge_in_a_new_mode
    (E F : Type)
    (species : E)
    (earlier later : F)
    (retainedAcross : E → Prop)
    (knowableUnder : E → F → Prop)
    (requiresPhantasm : F → Prop)
    (retention : retainedAcross species)
    (newExercise : ∀ s, retainedAcross s → knowableUnder s later)
    (embodied : requiresPhantasm earlier)
    (separateMode : ¬ requiresPhantasm later)
    : knowableUnder species later ∧ earlier ≠ later := ⟨newExercise species retention, fun h => separateMode (h ▸ embodied)⟩

/-- ST I.89.7. Local distance and cognition. -/
theorem local_distance_is_irrelevant_to_the_communicated_species
    (E F : Type)
    (near far : E)
    (lightAt : E → F)
    (accessible : F → Prop)
    (equalReach : lightAt near = lightAt far)
    (nearby : accessible (lightAt near))
    : accessible (lightAt far) := equalReach ▸ nearby

/-- ST I.89.8. The dead and the affairs of the living. -/
theorem natural_knowledge_of_earthly_events_requires_a_determining_relation
    (E : Type)
    (event : E)
    (naturallyKnown determined : E → Prop)
    (revealed : E → Prop)
    (scope : ∀ e, naturallyKnown e → determined e)
    (apart : ¬ determined event)
    (specialDisclosure : revealed event)
    : ¬ naturallyKnown event ∧ revealed event := ⟨fun h => apart (scope event h), specialDisclosure⟩

end Aquinas.Prima
