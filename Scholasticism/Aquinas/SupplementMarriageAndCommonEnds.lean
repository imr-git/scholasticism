import Scholasticism.Aquinas.SupplementPastoralDressAndSigns

namespace Aquinas.Supplement

/-- ST Suppl. 41.1. The test drawn from all animals (objection 1). -/
theorem absence_of_a_fixed_union_in_one_animal_kind_defeats_the_test_that_animal_behavior_must_be_uniform
    (E : Type)
    (otherKind : E)
    (practicesFixedUnion : E → Prop)
    (naturalLaw : Prop)
    (counterexample : ¬ practicesFixedUnion otherKind)
    (uniformity : naturalLaw → ∀ kind, practicesFixedUnion kind)
    : ¬ naturalLaw := fun h => counterexample (uniformity h otherKind)

/-- ST Suppl. 41.1. What the report about early society would establish (objection 2). -/
theorem ciceros_account_defeats_a_rule_requiring_actual_marriage_in_every_historical_condition
    (E : Type)
    (earliestPeople : E)
    (contractedMarriage recognizedOffspring : E → Prop)
    (naturalLaw : Prop)
    (reported : ¬ recognizedOffspring earliestPeople)
    (recognized : ∀ p, contractedMarriage p → recognizedOffspring p)
    (universalPractice : naturalLaw → ∀ p, contractedMarriage p)
    : ¬ naturalLaw := fun h => reported (recognized earliestPeople (universalPractice h earliestPeople))

/-- ST Suppl. 41.1. Diversity of legal celebrations (objection 3). -/
theorem different_forms_of_celebration_undermine_a_natural_law_claim_only_if_it_requires_uniform_legal_forms
    (E F : Type)
    (firstPeople secondPeople : E)
    (ceremony : E → F)
    (naturalLaw : Prop)
    (variation : ceremony firstPeople ≠ ceremony secondPeople)
    (uniformity : naturalLaw → ∀ x y, ceremony x = ceremony y)
    : ¬ naturalLaw := fun h => variation (uniformity h firstPeople secondPeople)

/-- ST Suppl. 41.1. The scope of the reproductive end (objection 4). -/
theorem generation_outside_a_bond_refutes_the_bonds_necessity_for_generation_alone
    (E : Type)
    (birth : E)
    (generated withinBond : E → Prop)
    (exampleOfGeneration : generated birth ∧ ¬ withinBond birth)
    : ¬ (∀ x, generated x → withinBond x) := fun h => exampleOfGeneration.2 (h birth exampleOfGeneration.1)

/-- ST Suppl. 41.1. The Digest’s definition (contrary argument 1). -/
theorem the_juristic_description_applies_to_marriage_under_its_express_identification_of_the_union
    (E : Type)
    (union marriage : E)
    (ofNaturalLaw : E → Prop)
    (digest : ofNaturalLaw union)
    (identification : union = marriage)
    : ofNaturalLaw marriage := identification ▸ digest

/-- ST Suppl. 41.1. Aristotle’s comparison of associations (contrary argument 2). -/
theorem the_conjugal_inclination_is_positive_if_the_political_inclination_is_positive_and_the_conjugal_greater
    (E : Type)
    (conjugal political : E)
    (inclination : E → Nat)
    (politicalAnimal : 0 < inclination political)
    (comparison : inclination political < inclination conjugal)
    : 0 < inclination conjugal := Nat.lt_trans politicalAnimal comparison

/-- ST Suppl. 41.1. Two ends of a determinate association. -/
theorem the_childs_long_term_formation_and_household_assistance_give_two_distinct_reasons_for_a_determinate_association
    (E : Type)
    (child : E)
    (broughtToVirtue educated knownCarers stableAssociation : E → Prop)
    (householdNeeds commonWork : Prop)
    (endOfUpbringing : broughtToVirtue child)
    (instruction : ∀ x, broughtToVirtue x → educated x)
    (parents : ∀ x, educated x → knownCarers x)
    (duration : ∀ x, knownCarers x → stableAssociation x)
    (needForAssistance : householdNeeds)
    (cooperation : householdNeeds → commonWork)
    : (educated child ∧ stableAssociation child) ∧ commonWork := by
  have taught := instruction child endOfUpbringing
  exact ⟨⟨taught, duration child (parents child taught)⟩, cooperation needForAssistance⟩

/-- ST Suppl. 41.1. Different durations of care (reply 1). -/
theorem variation_in_duration_of_dependence_yields_distinct_pairing_requirements_under_the_same_end_of_rearing
    (E : Type)
    (independent bird human : E)
    (periodRequiredForBothCarers pairingPeriod : E → Nat)
    (independentCase : periodRequiredForBothCarers independent = 0)
    (birdCase : 0 < periodRequiredForBothCarers bird)
    (humanCase : periodRequiredForBothCarers bird < periodRequiredForBothCarers human)
    (careRule : ∀ x, pairingPeriod x = periodRequiredForBothCarers x)
    : pairingPeriod independent = 0 ∧ 0 < pairingPeriod bird ∧ pairingPeriod bird < pairingPeriod human := by
  rw [careRule independent, careRule bird, careRule human]
  exact ⟨independentCase, birdCase, humanCase⟩

/-- ST Suppl. 41.1. A local origin and the beginning of humanity (reply 2). -/
theorem a_local_absence_of_marriage_and_its_presence_at_human_origins_are_compatible_with_a_common_inclination
    (E : Type)
    (earlyPeople firstFamily : E)
    (inclined actualMarriage : E → Prop)
    (nature : ∀ p, inclined p)
    (ciceronianCase : ¬ actualMarriage earlyPeople)
    (scripturalOrigins : actualMarriage firstFamily)
    : (∃ p, inclined p ∧ ¬ actualMarriage p) ∧ (∃ p, actualMarriage p) ∧ ¬ (∀ p, ¬ actualMarriage p) := ⟨⟨earlyPeople, nature earlyPeople, ciceronianCase⟩, ⟨firstFamily, scripturalOrigins⟩, fun h => h firstFamily scripturalOrigins⟩

/-- ST Suppl. 41.1. One rule under varying human conditions (reply 3). -/
theorem a_common_principle_can_determine_different_practices_through_the_conditions_to_which_it_applies
    (E F G : Type)
    (firstPeople secondPeople : E)
    (circumstance : E → F)
    (application : F → G)
    (practice : E → G)
    (rule : ∀ p, practice p = application (circumstance p))
    (conditionsMatter : application (circumstance firstPeople) ≠ application (circumstance secondPeople))
    : (∀ p, practice p = application (circumstance p)) ∧ practice firstPeople ≠ practice secondPeople := ⟨rule, by simpa only [rule firstPeople, rule secondPeople] using conditionsMatter⟩

/-- ST Suppl. 41.1. Existence and completed upbringing (reply 4). -/
theorem an_obligation_of_long_term_care_can_be_necessary_for_formation_without_being_necessary_for_begetting
    (E : Type)
    (child : E)
    (begotten wellFormed determinateBond : E → Prop)
    (outsideMarriage : begotten child ∧ ¬ determinateBond child)
    (formation : ∀ x, wellFormed x → determinateBond x)
    : ¬ (∀ x, begotten x → determinateBond x) ∧ (∀ x, wellFormed x → determinateBond x) := ⟨fun h => outsideMarriage.2 (h child outsideMarriage.1), formation⟩

/-- ST Suppl. 41.2. Persistence of a precept (objection 1). -/
theorem continued_force_yields_a_personal_command_only_on_a_premise_preserving_its_original_personal_scope
    (E : Type)
    (original laterTime : E)
    (inForce obligesEach : E → Prop)
    (institution : obligesEach original)
    (persistence : inForce laterTime)
    (sameScope : ∀ t, inForce t → obligesEach original → obligesEach t)
    : obligesEach laterTime := sameScope laterTime persistence institution

/-- ST Suppl. 41.2. Natural law in every age (objection 2). -/
theorem a_natural_inclination_yields_a_permanent_individual_precept_only_if_its_object_is_an_individual_perfection
    (E : Type)
    (marriage : E)
    (natural obligatoryForEach : E → Prop)
    (previousArticle : natural marriage)
    (allegedDistribution : ∀ x, natural x → obligatoryForEach x)
    : obligatoryForEach marriage := allegedDistribution marriage previousArticle

/-- ST Suppl. 41.2. Individual nourishment and the good of the species (objection 3). -/
theorem the_common_goods_greater_dignity_would_transfer_a_universal_duty_only_under_a_further_rule
    (E : Type)
    (nutrition reproduction : E)
    (rank : E → Nat)
    (universallyObligatory : E → Prop)
    (individual : universallyObligatory nutrition)
    (commonGood : rank nutrition < rank reproduction)
    (distribution : ∀ x y, rank x < rank y → universallyObligatory x → universallyObligatory y)
    : universallyObligatory reproduction := distribution nutrition reproduction commonGood individual

/-- ST Suppl. 41.2. Universal abstention and the freedom of each (objection 4). -/
theorem universal_abstention_would_frustrate_reproduction_but_personal_freedom_gives_that_outcome_only_with_an_additional_inference
    (E : Type)
    (freelyMayAbstain marries : E → Prop)
    (continuedGeneration : Prop)
    (permissions : ∀ x, freelyMayAbstain x)
    (allegedJointOutcome : (∀ x, freelyMayAbstain x) → ∀ x, ¬ marries x)
    (generation : continuedGeneration → ∃ x, marries x)
    : ¬ continuedGeneration := fun h => (generation h).elim (fun x hx => allegedJointOutcome permissions x hx)

/-- ST Suppl. 41.2. Paul on refraining from marriage (contrary argument 1). -/
theorem pauls_recommendation_of_one_unmarried_course_conflicts_with_a_universal_command_to_contract_marriage
    (E : Type)
    (virgin : E)
    (praisedUnmarried transgresses : E → Prop)
    (generalCommand : Prop)
    (paul : praisedUnmarried virgin)
    (praise : ∀ x, praisedUnmarried x → ¬ transgresses x)
    (universalCommand : generalCommand → transgresses virgin)
    : ¬ generalCommand := fun h => praise virgin paul (universalCommand h)

/-- ST Suppl. 41.2. The aureole of virginity (contrary argument 2). -/
theorem the_special_reward_for_virginity_provides_a_counterexample_to_an_obligation_of_marriage_for_each_person
    (E : Type)
    (virgin : E)
    (speciallyRewarded transgressesByVirginity : E → Prop)
    (reward : speciallyRewarded virgin)
    (incompatibility : ∀ x, speciallyRewarded x → ¬ transgressesByVirginity x)
    : ¬ (∀ x, transgressesByVirginity x) := fun h => incompatibility virgin reward (h virgin)

inductive CommonService where
  | agriculture | building | familyLife | contemplation
  deriving DecidableEq

inductive MemberWithService where
  | farmer | builder | householder | contemplative
  deriving DecidableEq

def assignedService : MemberWithService → CommonService
  | .farmer => .agriculture
  | .builder => .building
  | .householder => .familyLife
  | .contemplative => .contemplation

theorem a_distribution_of_four_necessary_services_can_meet_every_common_need_without_assigning_every_service_to_every_person :
    (∀ s, ∃ person, assignedService person = s) ∧
    (∀ person, ¬ (∀ s, assignedService person = s)) := by
  constructor
  · intro s
    cases s with
    | agriculture => exact ⟨.farmer, rfl⟩
    | building => exact ⟨.builder, rfl⟩
    | familyLife => exact ⟨.householder, rfl⟩
    | contemplation => exact ⟨.contemplative, rfl⟩
  · intro person allServices
    have contradiction := (allServices .agriculture).symm.trans (allServices .contemplation)
    cases contradiction

/-- ST Suppl. 41.2. The exceptional case of a small population (reply 1). -/
theorem a_common_precept_can_persist_when_its_circumstantial_application_to_every_individual_ceases
    (E : Type)
    (sparse populated : E)
    (preceptInForce commonNeedRequiresEach : E → Prop)
    (individuallyBound : E → Prop)
    (permanence : preceptInForce sparse ∧ preceptInForce populated)
    (conditions : commonNeedRequiresEach sparse ∧ ¬ commonNeedRequiresEach populated)
    (scope : ∀ t, individuallyBound t ↔ preceptInForce t ∧ commonNeedRequiresEach t)
    : individuallyBound sparse ∧ ¬ individuallyBound populated ∧ preceptInForce populated := ⟨(scope sparse).mpr ⟨permanence.1, conditions.1⟩, fun h => conditions.2 ((scope populated).mp h).2, permanence.2⟩

/-- ST Suppl. 41.2. Different choices under providence (reply 3). -/
theorem individual_capacity_for_different_vocations_can_coexist_with_actual_marriages_and_contemplative_lives
    (E : Type)
    (householder contemplative : E)
    (freeToAbstain marries contemplates : E → Prop)
    (freedom : ∀ x, freeToAbstain x)
    (domesticChoice : marries householder)
    (otherChoice : contemplates contemplative ∧ ¬ marries contemplative)
    : (∀ x, freeToAbstain x) ∧ (∃ x, marries x) ∧ (∃ x, contemplates x ∧ ¬ marries x) := ⟨freedom, ⟨householder, domesticChoice⟩, ⟨contemplative, otherChoice⟩⟩

end Aquinas.Supplement
