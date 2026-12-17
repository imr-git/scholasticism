import Scholasticism.Aquinas.ImageAndInnocence

namespace Aquinas.Prima

/-- ST I.96.1. Human rule and particular animal estimation. -/
theorem universal_prudence_governs_participated_particular_direction
    (E : Type)
    (human brute : E)
    (universalPrudence particularInstinct : E → Prop)
    (participatesIn subjectTo : E → E → Prop)
    (reason : universalPrudence human)
    (instinct : particularInstinct brute)
    (share : ∀ x y, particularInstinct x → universalPrudence y → participatesIn x y)
    (order : ∀ x y, participatesIn x y → subjectTo x y)
    : subjectTo brute human := order brute human (share brute human instinct reason)

/-- ST I.96.2. Commanding living creatures and using natural things. -/
theorem use_and_command_are_different_modes_of_dominion
    (E : Type)
    (animal tree : E)
    (sensitive purelyVegetative commandable usable : E → Prop)
    (animalLife : sensitive animal)
    (plantLife : purelyVegetative tree)
    (obedience : ∀ x, sensitive x → commandable x)
    (useRule : ∀ x, purelyVegetative x → usable x)
    (limit : ∀ x, purelyVegetative x → ¬ commandable x)
    : commandable animal ∧ usable tree ∧ ¬ commandable tree := ⟨obedience animal animalLife, useRule tree plantLife, limit tree plantLife⟩

/-- ST I.96.3. Differences among persons in innocence. -/
theorem natural_variation_is_compatible_with_original_integrity
    (E F : Type)
    (child adult : E)
    (bodilyStage : E → F)
    (integrity : E → Prop)
    (both : integrity child ∧ integrity adult)
    (age : bodilyStage child ≠ bodilyStage adult)
    : ∃ x y, integrity x ∧ integrity y ∧ x ≠ y := ⟨child, adult, both.1, both.2, fun h => age (congrArg bodilyStage h)⟩

/-- ST I.96.4. Rule as service of the community. -/
theorem government_for_a_common_good_need_not_be_servitude
    (E : Type)
    (office : E)
    (aimsAtCommonGood guidesMany servile : E → Prop)
    (seeksOnlyPrivateAdvantage : E → Prop)
    (community : guidesMany office)
    (benefit : aimsAtCommonGood office)
    (exclusive : ∀ x, aimsAtCommonGood x → ¬ seeksOnlyPrivateAdvantage x)
    (servitude : ∀ x, servile x → seeksOnlyPrivateAdvantage x)
    : guidesMany office ∧ ¬ servile office := ⟨community, fun h => exclusive office benefit (servitude office h)⟩

/-- ST I.97.1. The source of original immortality. -/
theorem conditional_preservation_differs_from_intrinsic_indissolubility
    (E : Type)
    (adam : E)
    (obedient endowed preserved dissolubleByNature : E → Prop)
    (order : obedient adam)
    (gift : endowed adam)
    (material : dissolubleByNature adam)
    (protection : ∀ x, obedient x → endowed x → preserved x)
    : preserved adam ∧ dissolubleByNature adam := ⟨protection adam order gift, material⟩

/-- ST I.97.2. Passibility in two senses. -/
theorem life_can_receive_perfections_without_suffering_harm
    (E : Type)
    (state : E)
    (senses changes harms preventsHarm : E → Prop)
    (sensation : senses state)
    (reception : ∀ x, senses x → changes x)
    (gift : preventsHarm state)
    (protection : ∀ x, preventsHarm x → ¬ harms x)
    : changes state ∧ ¬ harms state := ⟨reception state sensation, protection state gift⟩

/-- ST I.97.3. Food in the original and risen states. -/
theorem animal_life_requires_nutrition_even_under_a_gift_of_preservation
    (E : Type)
    (original risen : E)
    (animalLife spiritualLife requiresFood : E → Prop)
    (firstState : animalLife original)
    (finalState : spiritualLife risen)
    (nutrition : ∀ s, animalLife s → requiresFood s)
    (glory : ∀ s, spiritualLife s → ¬ requiresFood s)
    : requiresFood original ∧ ¬ requiresFood risen := ⟨nutrition original firstState, glory risen finalState⟩

/-- ST I.97.4. The limited efficacy of the tree of life. -/
theorem finite_preservation_by_the_tree_calls_for_renewal_or_translation
    (E : Type)
    (interval : E)
    (expires persists renewed translated : E → Prop)
    (limit : expires interval)
    (survival : persists interval)
    (alternatives : ∀ t, expires t → persists t → renewed t ∨ translated t)
    (continuedAnimalLife : ¬ translated interval)
    : renewed interval := (alternatives interval limit survival).resolve_right continuedAnimalLife

/-- ST I.98.1. Generation in the original state. -/
theorem the_end_of_human_multiplication_supports_generation_before_sin
    (E : Type)
    (original : E)
    (multiplicationIntended ordinaryGeneration : E → Prop)
    (intendedIndividuals : E → Prop)
    (purpose : intendedIndividuals original)
    (relation : ∀ s, intendedIndividuals s → multiplicationIntended s)
    (institution : ∀ s, multiplicationIntended s → ordinaryGeneration s)
    : ordinaryGeneration original := institution original (relation original purpose)

/-- ST I.98.2. The act of generation and its order. -/
theorem generation_by_the_natural_act_does_not_require_unordered_desire
    (E : Type)
    (firstState : E)
    (generativeAct orderedPassions disorderedDesire : E → Prop)
    (generation : generativeAct firstState)
    (integrity : orderedPassions firstState)
    (moderation : ∀ s, orderedPassions s → ¬ disorderedDesire s)
    : generativeAct firstState ∧ ¬ disorderedDesire firstState := ⟨generation, moderation firstState integrity⟩

/-- ST I.99.1. The powers appropriate to infancy. -/
theorem innocent_infants_have_strength_proportioned_to_their_age
    (E : Type)
    (suckling adultTask : E)
    (suitable possible : E → Prop)
    (fit : suitable suckling)
    (unfitting : ¬ suitable adultTask)
    (proportion : ∀ act, possible act ↔ suitable act)
    : possible suckling ∧ ¬ possible adultTask := ⟨(proportion suckling).mpr fit, fun h => unfitting ((proportion adultTask).mp h)⟩

/-- ST I.99.2. The sexes in the first human community. -/
theorem the_ambit_of_generation_includes_both_sexes
    (E : Type)
    (male female : E)
    (belongsToHumanCompleteness realized : E → Prop)
    (both : belongsToHumanCompleteness male ∧ belongsToHumanCompleteness female)
    (originalOrder : ∀ k, belongsToHumanCompleteness k → realized k)
    : realized male ∧ realized female := ⟨originalOrder male both.1, originalOrder female both.2⟩

/-- ST I.100.1. Original justice as a gift to human nature. -/
theorem a_gift_to_the_whole_nature_is_communicated_with_that_nature
    (E F : Type)
    (parent child : E)
    (justice : F)
    (sharesNature : E → E → Prop)
    (speciesGift : F → Prop)
    (gifted : E → F → Prop)
    (generation : sharesNature child parent)
    (endowment : gifted parent justice)
    (universalGift : speciesGift justice)
    (transmission : ∀ x y f, sharesNature x y → speciesGift f → gifted y f → gifted x f)
    : gifted child justice := transmission child parent justice generation universalGift endowment

/-- ST I.100.2. Justice and confirmation in justice. -/
theorem origination_in_justice_does_not_entail_confirmation
    (E : Type)
    (infant : E)
    (confirmed seesEssence generativeState : E → Prop)
    (animalLife : generativeState infant)
    (commonLaw : ∀ x, confirmed x → seesEssence x)
    (transition : ∀ x, seesEssence x → ¬ generativeState x)
    : ¬ confirmed infant := fun h => transition infant (commonLaw infant h) animalLife

/-- ST I.101.1. Children’s acquisition of knowledge. -/
theorem natural_acquisition_excludes_complete_science_at_birth
    (E : Type)
    (child : E)
    (acquiresBySense alreadyComplete awaitsExperience : E → Prop)
    (humanMode : acquiresBySense child)
    (beginning : ∀ x, acquiresBySense x → awaitsExperience x)
    (stages : ∀ x, awaitsExperience x → ¬ alreadyComplete x)
    : ¬ alreadyComplete child := stages child (beginning child humanMode)

/-- ST I.101.2. The exercise of reason in childhood. -/
theorem immature_sensory_operations_limit_the_exercise_of_reason
    (E : Type)
    (child : E)
    (matureInnerSense completeUseOfReason : E → Prop)
    (development : ¬ matureInnerSense child)
    (dependence : ∀ x, completeUseOfReason x → matureInnerSense x)
    : ¬ completeUseOfReason child := fun h => development (dependence child h)

/-- ST I.102.1. Paradise and the literal sense. -/
theorem the_spiritual_reading_preserves_the_literal_garden
    (E : Type)
    (paradise : E)
    (historicalNarrative bodilyPlace signifiesSpiritual : E → Prop)
    (genre : historicalNarrative paradise)
    (literal : ∀ x, historicalNarrative x → bodilyPlace x)
    (figure : signifiesSpiritual paradise)
    : bodilyPlace paradise ∧ signifiesSpiritual paradise := ⟨literal paradise genre, figure⟩

/-- ST I.102.2. A dwelling fitted to conditional immortality. -/
theorem paradise_supplies_food_and_a_temperate_environment
    (E : Type)
    (garden : E)
    (hasPlants mildAir repairsInternal protectsExternal suitableDwelling : E → Prop)
    (growth : hasPlants garden)
    (climate : mildAir garden)
    (provisions : ∀ x, hasPlants x → repairsInternal x)
    (environment : ∀ x, mildAir x → protectsExternal x)
    (fitting : ∀ x, repairsInternal x → protectsExternal x → suitableDwelling x)
    : suitableDwelling garden := fitting garden (provisions garden growth) (environment garden climate)

/-- ST I.102.3. Working and keeping Paradise. -/
theorem cultivating_and_keeping_the_garden_can_benefit_the_person
    (E : Type)
    (work keeping : E)
    (delightful preventsLoss benefitsPerson : E → Prop)
    (experience : delightful work)
    (fidelity : preventsLoss keeping)
    (enjoyment : ∀ x, delightful x → benefitsPerson x)
    (preservation : ∀ x, preventsLoss x → benefitsPerson x)
    : benefitsPerson work ∧ benefitsPerson keeping := ⟨enjoyment work experience, preservation keeping fidelity⟩

/-- ST I.102.4. Creation outside the garden and subsequent placement. -/
theorem placement_after_creation_signifies_a_bestowed_good
    (E : Type)
    (person : E)
    (madeOutside laterPlaced grantedDwelling : E → Prop)
    (belongsByOriginalLocation : E → Prop)
    (origin : madeOutside person)
    (transfer : laterPlaced person)
    (gift : ∀ x, laterPlaced x → grantedDwelling x)
    (native : ∀ x, madeOutside x → ¬ belongsByOriginalLocation x)
    : grantedDwelling person ∧ ¬ belongsByOriginalLocation person := ⟨gift person transfer, native person origin⟩

end Aquinas.Prima
