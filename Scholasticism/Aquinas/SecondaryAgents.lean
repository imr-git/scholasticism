import Scholasticism.Aquinas.SpiritualMinistry

namespace Aquinas.Prima

/-- ST I.115.1. Bodies acting on bodies. -/
theorem the_reduction_of_bodily_potency_uses_an_actual_bodily_agent
    (E F : Type)
    (fire fuel : E)
    (heat : F)
    (actual potential : E → F → Prop)
    (actsOn : E → E → F → Prop)
    (suitablyJoined : E → E → Prop)
    (active : actual fire heat)
    (receptive : potential fuel heat)
    (application : suitablyJoined fire fuel)
    (change : ∀ x y f, actual x f → potential y f → suitablyJoined x y → actsOn x y f)
    : actsOn fire fuel heat := change fire fuel heat active receptive application

/-- ST I.115.2. The orders of seminal principles. -/
theorem a_particular_seed_is_downstream_from_the_universal_created_powers
    (E : Type)
    (elements parent seed : E)
    (powerFrom : E → E → Prop)
    (dependsOn : E → E → Prop)
    (generation : powerFrom parent elements)
    (reproduction : powerFrom seed parent)
    (source : ∀ x y, powerFrom x y → dependsOn x y)
    (inherited : ∀ x y z, dependsOn x y → dependsOn y z → dependsOn x z)
    : dependsOn seed elements := inherited seed parent elements (source seed parent reproduction) (source parent elements generation)

/-- ST I.115.3. Celestial and terrestrial bodily motion. -/
theorem the_celestial_causal_order_depends_on_a_historical_physical_premise
    (E : Type)
    (heaven elemental : E)
    (lessChangeable sourceOfMotion : E → E → Prop)
    (movesOnlyLocally variedChanges : E → Prop)
    (celestial : movesOnlyLocally heaven)
    (terrestrial : variedChanges elemental)
    (ranking : ∀ x y, movesOnlyLocally x → variedChanges y → lessChangeable x y)
    (cosmology : ∀ x y, lessChangeable x y → sourceOfMotion x y)
    : sourceOfMotion heaven elemental := cosmology heaven elemental (ranking heaven elemental celestial terrestrial)

/-- ST I.115.4. The limits of celestial influence on action. -/
theorem bodily_influence_on_passion_cannot_determine_every_choice
    (E : Type)
    (episode : E)
    (passionPresent assents resists : E → Prop)
    (inclination : passionPresent episode)
    (freedom : resists episode)
    (opposition : ∀ x, resists x → ¬ assents x)
    : ¬ (∀ x, passionPresent x → assents x) := fun universal => opposition episode freedom (universal episode inclination)

/-- ST I.115.5. Celestial bodies and the fallen spirits. -/
theorem a_disembodied_intellect_lacks_the_organic_route_of_celestial_influence
    (E : Type)
    (spirit : E)
    (bodilySubject unitedToBody affectedByStars : E → Prop)
    (separate : ¬ bodilySubject spirit ∧ ¬ unitedToBody spirit)
    (routes : ∀ x, affectedByStars x → bodilySubject x ∨ unitedToBody x)
    : ¬ affectedByStars spirit := fun h => (routes spirit h).elim separate.1 separate.2

/-- ST I.115.6. An accidental meeting of causes. -/
theorem separate_causal_tendencies_do_not_necessitate_their_coincidence
    (E : Type)
    (strike miss : E)
    (fallingFire fuelPresent meets burns : E → Prop)
    (one : fallingFire strike ∧ fuelPresent strike ∧ meets strike)
    (other : fallingFire miss ∧ fuelPresent miss ∧ ¬ meets miss)
    (contact : ∀ s, burns s ↔ fallingFire s ∧ fuelPresent s ∧ meets s)
    : burns strike ∧ ¬ burns miss := ⟨(contact strike).mpr one, fun h => other.2.2 ((contact miss).mp h).2.2⟩

/-- ST I.116.1. Chance relative to a lower cause. -/
theorem an_encounter_unintended_by_the_servants_can_be_intended_by_the_master
    (E F : Type)
    (master left right : E)
    (meeting : F)
    (intends : E → F → Prop)
    (arranged : E → E → F → Prop)
    (sending : arranged master left meeting ∧ arranged master right meeting)
    (purpose : ∀ x y e, arranged x y e → intends x e)
    (servants : ¬ intends left meeting ∧ ¬ intends right meeting)
    : intends master meeting ∧ ¬ intends left meeting ∧ ¬ intends right meeting := ⟨purpose master left meeting sending.1, servants⟩

/-- ST I.116.2. Providence and fate distinguished by their location. -/
theorem one_planned_effect_can_have_a_created_order_of_execution
    (E F : Type)
    (god : E)
    (effect : F)
    (plans : E → F → Prop)
    (throughCreatedSeries underFate : F → Prop)
    (provident : plans god effect)
    (execution : throughCreatedSeries effect)
    (definition : ∀ e, plans god e → throughCreatedSeries e → underFate e)
    : plans god effect ∧ underFate effect := ⟨provident, definition effect provident execution⟩

/-- ST I.116.3. Necessity conditional on providence. -/
theorem infallible_foreknowledge_imposes_only_conditional_necessity
    (E : Type)
    (actual alternative : E)
    (foreknown occurs : E → Prop)
    (infallible : ∀ w, foreknown w → occurs w)
    (revealed : foreknown actual)
    (contingent : ¬ occurs alternative)
    : occurs actual ∧ ¬ (∀ w, occurs w) ∧ ¬ foreknown alternative := ⟨infallible actual revealed, fun allWorlds => contingent (allWorlds alternative), fun h => contingent (infallible alternative h)⟩

/-- ST I.116.4. The scope of fate. -/
theorem immediate_divine_production_lies_outside_the_series_of_created_causes
    (E : Type)
    (creation : E)
    (immediatelyProduced throughCreatedCause underFate : E → Prop)
    (firstProduction : immediatelyProduced creation)
    (immediacy : ∀ x, immediatelyProduced x → ¬ throughCreatedCause x)
    (definition : ∀ x, underFate x → throughCreatedCause x)
    : ¬ underFate creation := fun h => immediacy creation firstProduction (definition creation h)

/-- ST I.117.1. How one person teaches another. -/
theorem a_teacher_can_supply_the_order_by_which_a_learner_demonstrates
    (E F : Type)
    (pupil teacher : E)
    (premise conclusion : F)
    (knows : E → F → Prop)
    (showsConnection : E → F → F → Prop)
    (canInfer : E → F → F → Prop)
    (prior : knows pupil premise)
    (exposition : showsConnection teacher premise conclusion)
    (instruction : ∀ p q, showsConnection teacher p q → canInfer pupil p q)
    (inference : ∀ x p q, knows x p → canInfer x p q → knows x q)
    : knows pupil conclusion := inference pupil premise conclusion prior (instruction premise conclusion exposition)

/-- ST I.117.2. Human speech and angelic knowledge. -/
theorem a_human_can_disclose_a_concept_to_an_angel_without_illuminating_it
    (E : Type)
    (human angel : E)
    (speaks illuminates ranksHigher : E → E → Prop)
    (disclosure : speaks human angel)
    (rank : ¬ ranksHigher human angel)
    (illumination : ∀ x y, illuminates x y → ranksHigher x y)
    : speaks human angel ∧ ¬ illuminates human angel := ⟨disclosure, fun h => rank (illumination human angel h)⟩

/-- ST I.117.3. The human soul and corporeal formation. -/
theorem a_human_soul_cannot_immediately_reform_extrinsic_matter
    (E : Type)
    (soul god : E)
    (bodilyComposite immediatelyForms : E → Prop)
    (creatorDifference : soul ≠ god)
    (simple : ¬ bodilyComposite soul)
    (naturalModes : ∀ x, immediatelyForms x → x = god ∨ bodilyComposite x)
    : ¬ immediatelyForms soul := fun h => (naturalModes soul h).elim creatorDifference simple

/-- ST I.117.4. The natural motor power of a separated soul. -/
theorem a_separated_soul_has_no_living_member_under_its_natural_motor_power
    (E : Type)
    (soul : E)
    (separated : E → Prop)
    (animates movesByNature : E → E → Prop)
    (apart : separated soul)
    (union : ∀ x y, separated x → ¬ animates x y)
    (motor : ∀ x y, movesByNature x y → animates x y)
    : ∀ b, ¬ movesByNature soul b := fun b h => union soul b apart (motor soul b h)

/-- ST I.118.1. The sensitive soul and the generative instrument. -/
theorem sensitive_generation_can_be_attributed_to_an_instrument_and_its_principal
    (E F : Type)
    (parent seed : E)
    (offspring : F)
    (communicatesPower : E → E → Prop)
    (produces : E → F → Prop)
    (principalCause : E → F → Prop)
    (derivation : communicatesPower parent seed)
    (action : produces seed offspring)
    (instrument : ∀ x y f, communicatesPower x y → produces y f → principalCause x f)
    : produces seed offspring ∧ principalCause parent offspring := ⟨action, instrument parent seed offspring derivation action⟩

/-- ST I.118.2. Why intellectual souls are created. -/
theorem the_subsistent_intellectual_soul_exceeds_the_power_of_bodily_generation
    (E : Type)
    (soul : E)
    (subsistentIntellect immaterial generatedByBodilyPower : E → Prop)
    (intellectual : subsistentIntellect soul)
    (mode : ∀ x, subsistentIntellect x → immaterial x)
    (limit : ∀ x, generatedByBodilyPower x → ¬ immaterial x)
    : ¬ generatedByBodilyPower soul := fun h => limit soul h (mode soul intellectual)

/-- ST I.118.3. Creation of the individual soul at union. -/
theorem prior_disembodied_existence_conflicts_with_the_first_integrity_of_human_nature
    (E : Type)
    (soul : E)
    (madeBeforeUnion naturalCompletion initiallyPerfect : E → Prop)
    (principle : initiallyPerfect soul)
    (creationOrder : ∀ x, initiallyPerfect x → naturalCompletion x)
    (incompleteness : ∀ x, madeBeforeUnion x → ¬ naturalCompletion x)
    : ¬ madeBeforeUnion soul := fun h => incompleteness soul h (creationOrder soul principle)

/-- ST I.119.1. Nutrition and the truth of human nature. -/
theorem nutritive_replacement_is_genuine_bodily_assimilation
    (E : Type)
    (nourishment : E)
    (replacesLostTissue receivesFleshForm belongsToLivingBody : E → Prop)
    (restoration : replacesLostTissue nourishment)
    (replacement : ∀ x, replacesLostTissue x → receivesFleshForm x)
    (substance : ∀ x, receivesFleshForm x → belongsToLivingBody x)
    : belongsToLivingBody nourishment := substance nourishment (replacement nourishment restoration)

/-- ST I.119.2. Nutrition as serving generation. -/
theorem the_generative_material_is_potential_to_the_whole_in_aquinas_account
    (E : Type)
    (material : E)
    (fromNutrition determinateMember potentialToWhole suitableAsSeed : E → Prop)
    (nutritive : fromNutrition material)
    (potential : potentialToWhole material)
    (beforeDetermination : ∀ x, potentialToWhole x → ¬ determinateMember x)
    (generative : ∀ x, fromNutrition x → potentialToWhole x → suitableAsSeed x)
    : suitableAsSeed material ∧ ¬ determinateMember material := ⟨generative material nutritive potential, beforeDetermination material potential⟩

end Aquinas.Prima
