import Scholasticism.Aquinas.SupplementWorksAndRewards

namespace Aquinas.Supplement

/-- ST Suppl. 15.1. What is pleasing in a penalty (objection 1). -/
theorem divine_displeasure_in_suffering_as_such_would_exclude_reparation_only_if_its_cost_had_to_be_the_pleasing_feature
    (E : Type)
    (suffering : E)
    (pleasingAsPain reparative : E → Prop)
    (noDelight : ¬ pleasingAsPain suffering)
    (disputed : ∀ x, reparative x → pleasingAsPain x)
    : ¬ reparative suffering := fun h => noDelight (disputed suffering h)

/-- ST Suppl. 15.1. Ease arising from love (objection 2). -/
theorem opposite_orders_of_charity_and_felt_pain_create_a_paradox_only_if_efficacy_follows_felt_pain
    (E : Type)
    (moreCharitable lessCharitable : E)
    (feltPain efficacy : E → Nat)
    (readiness : feltPain moreCharitable < feltPain lessCharitable)
    (supposedMeasure : ∀ x y, feltPain x < feltPain y → efficacy x < efficacy y)
    : efficacy moreCharitable < efficacy lessCharitable := supposedMeasure moreCharitable lessCharitable readiness

/-- ST Suppl. 15.1. Honor without penalty (objection 3). -/
theorem an_unpenal_honor_is_a_counterexample_to_every_honor_being_penal
    (E : Type)
    (gift : E)
    (honorsGod costly : E → Prop)
    (worship : honorsGod gift)
    (painless : ¬ costly gift)
    : ¬ (∀ x, honorsGod x → costly x) := fun h => painless (h gift worship)

/-- ST Suppl. 15.1. Gregory’s proportion between harm and lament (contrary argument 1). -/
theorem gregorys_proportion_requires_greater_penitential_lament_for_the_greater_injury
    (E : Type)
    (first second : E)
    (damage lament : E → Nat)
    (greaterInjury : damage first < damage second)
    (rule : ∀ x y, damage x < damage y → lament x < lament y)
    : lament first < lament second := rule first second greaterInjury

/-- ST Suppl. 15.1. Penalties as medicines (contrary argument 2). -/
theorem the_medicinal_argument_connects_full_penitential_cure_to_a_penal_work
    (E : Type)
    (act : E)
    (satisfactory treatsWound penal : E → Prop)
    (healing : ∀ x, satisfactory x → treatsWound x)
    (aristotelianMedicine : ∀ x, treatsWound x → penal x)
    : satisfactory act → penal act := fun h => aristotelianMedicine act (healing act h)

/-- ST Suppl. 15.1. The aspect under which the penalty is accepted (reply 1). -/
theorem a_penalty_can_be_acceptable_under_justice_without_being_pleasing_as_pain
    (E F : Type)
    (penalty : E)
    (pain justice : F)
    (pleasingUnder : E → F → Prop)
    (noDelight : ¬ pleasingUnder penalty pain)
    (justAspect : pleasingUnder penalty justice)
    : pain ≠ justice := fun h => noDelight (h ▸ justAspect)

/-- ST Suppl. 15.1. The act’s burden and the agent’s readiness (reply 2). -/
theorem greater_readiness_can_lower_felt_difficulty_while_increasing_efficacy
    (E : Type)
    (eager reluctant : E)
    (experiencedDifficulty efficacy : E → Nat)
    (easier : experiencedDifficulty eager < experiencedDifficulty reluctant)
    (moreEffective : efficacy reluctant < efficacy eager)
    : ¬ (∀ x y, experiencedDifficulty x < experiencedDifficulty y → efficacy x ≤ efficacy y) := fun h => Nat.not_le_of_gt moreEffective (h eager reluctant easier)

/-- ST Suppl. 15.1. Honor due from a prior offense (reply 3). -/
theorem a_work_honoring_god_without_cost_does_not_pay_the_particular_debt_arising_from_an_offense
    (E : Type)
    (work : E)
    (honorsGod costsAgent paysOffenseDebt : E → Prop)
    (honor : honorsGod work)
    (noCost : ¬ costsAgent work)
    (reparativeDebt : ∀ x, paysOffenseDebt x → costsAgent x)
    : honorsGod work ∧ ¬ paysOffenseDebt work := ⟨honor, fun h => noCost (reparativeDebt work h)⟩

/-- ST Suppl. 15.2. An affliction outside the patient’s control (objection 1). -/
theorem excluding_every_element_of_agency_from_affliction_would_preclude_merit_and_reparation
    (E : Type)
    (affliction : E)
    (freelyUsed meritorious satisfactory : E → Prop)
    (externallyImposed : ¬ freelyUsed affliction)
    (merit : ∀ x, meritorious x → freelyUsed x)
    (efficacy : ∀ x, satisfactory x → meritorious x)
    : ¬ satisfactory affliction := fun h => externallyImposed (merit affliction (efficacy affliction h))

/-- ST Suppl. 15.2. An affliction common to the just and unjust (objection 2). -/
theorem a_shared_trial_would_imply_a_shared_effect_only_if_its_effect_were_independent_of_the_sufferer
    (E F : Type)
    (justPerson unjustPerson : E)
    (trial : F)
    (suffers gainsReparation : E → F → Prop)
    (first : suffers justPerson trial)
    (second : suffers unjustPerson trial)
    (justUse : gainsReparation justPerson trial)
    (uniformity : ∀ x y t, suffers x t → suffers y t → gainsReparation x t → gainsReparation y t)
    : gainsReparation unjustPerson trial := uniformity justPerson unjustPerson trial first second justUse

/-- ST Suppl. 15.2. Job as a counterexample (objection 3). -/
theorem jobs_case_counters_a_universal_inference_from_affliction_to_a_personal_past_offense
    (E : Type)
    (job : E)
    (afflicted guiltyOfPersonalOffense : E → Prop)
    (trial : afflicted job)
    (innocenceInCase : ¬ guiltyOfPersonalOffense job)
    : ¬ (∀ x, afflicted x → guiltyOfPersonalOffense x) := fun h => innocenceInCase (h job trial)

/-- ST Suppl. 15.2. Tribulation, patience and testing (contrary argument 1). -/
theorem tribulation_leads_to_purification_through_patience_on_the_glosss_reading
    (E : Type)
    (caseOfTrial : E)
    (tribulation patientEndurance tested purity : E → Prop)
    (trial : tribulation caseOfTrial)
    (romans : ∀ x, tribulation x → patientEndurance x)
    (testing : ∀ x, patientEndurance x → tested x)
    (gloss : ∀ x, tested x → purity x)
    : purity caseOfTrial := gloss caseOfTrial (testing caseOfTrial (romans caseOfTrial trial))

/-- ST Suppl. 15.2. The contested sense of faith in Ambrose (contrary argument 2). -/
theorem patiently_borne_punishment_for_an_unrecognized_fault_counters_a_requirement_of_explicit_recollection
    (E : Type)
    (trial : E)
    (satisfactory consciousOfFault : E → Prop)
    (ambrose : satisfactory trial)
    (ignorance : ¬ consciousOfFault trial)
    : ¬ (∀ x, satisfactory x → consciousOfFault x) := fun h => ignorance (h trial ambrose)

/-- ST Suppl. 15.2. Making a virtue of necessity (reply 1). -/
theorem patient_use_can_be_voluntary_when_the_occurrence_of_the_trial_is_involuntary
    (E : Type)
    (trial : E)
    (controlsOccurrence canBearPatiently canMakeVoluntaryUse : E → Prop)
    (imposed : ¬ controlsOccurrence trial)
    (response : canBearPatiently trial)
    (agency : ∀ x, canBearPatiently x → canMakeVoluntaryUse x)
    : ¬ controlsOccurrence trial ∧ canMakeVoluntaryUse trial := ⟨imposed, agency trial response⟩

/-- ST Suppl. 15.2. Gold and straw in the same fire (reply 2). -/
theorem the_same_trial_can_have_different_effects_in_two_recipients
    (E F : Type)
    (patient impatient : E)
    (trial : F)
    (undergoes purifiedBy : E → F → Prop)
    (sharedFirst : undergoes patient trial)
    (sharedSecond : undergoes impatient trial)
    (goodUse : purifiedBy patient trial)
    (resistance : ¬ purifiedBy impatient trial)
    : ¬ (∀ x y t, undergoes x t → undergoes y t → purifiedBy x t → purifiedBy y t) := fun h => resistance (h patient impatient trial sharedFirst sharedSecond goodUse)

/-- ST Suppl. 15.2. The human condition and an individual trial (reply 3). -/
theorem a_trial_attributed_to_the_common_condition_can_be_an_occasion_for_virtue_without_implying_a_personal_fault
    (E : Type)
    (trial : E)
    (fromCommonCondition personalFault meritOpportunity guardsAgainstSin : E → Prop)
    (common : fromCommonCondition trial)
    (innocent : ¬ personalFault trial)
    (training : meritOpportunity trial ∧ guardsAgainstSin trial)
    : ∃ x, fromCommonCondition x ∧ ¬ personalFault x ∧ meritOpportunity x ∧ guardsAgainstSin x := ⟨trial, common, innocent, training⟩

/-- ST Suppl. 15.3. Prayer as a remedy for sadness (objection 1). -/
theorem a_prayer_that_relaxes_sadness_would_lack_penal_character_only_if_sadness_were_the_only_kind_of_cost
    (E : Type)
    (prayer : E)
    (easesSadness costly satisfactory : E → Prop)
    (james : easesSadness prayer)
    (exclusivity : ∀ x, easesSadness x → ¬ costly x)
    (cost : ∀ x, satisfactory x → costly x)
    : ¬ satisfactory prayer := fun h => exclusivity prayer james (cost prayer h)

/-- ST Suppl. 15.3. Two genera of illness (objection 2). -/
theorem a_division_into_bodily_and_spiritual_disorders_covers_the_cases_without_proving_that_a_third_remedy_is_redundant
    (E : Type)
    (bodily spiritual addressedByFasting addressedByPrayer : E → Prop)
    (division : ∀ x, bodily x ∨ spiritual x)
    (fasting : ∀ x, bodily x → addressedByFasting x)
    (prayer : ∀ x, spiritual x → addressedByPrayer x)
    : ∀ x, addressedByFasting x ∨ addressedByPrayer x := fun x => (division x).elim (fun h => Or.inl (fasting x h)) (fun h => Or.inr (prayer x h))

/-- ST Suppl. 15.3. The scope of alms in Luke (objection 3). -/
theorem universal_scope_of_almsgiving_does_not_itself_imply_that_every_recipient_can_perform_it
    (E F : Type)
    (fault : E)
    (poor : F)
    (almsCanAddress : E → Prop)
    (canGive : F → Prop)
    (luke : ∀ x, almsCanAddress x)
    (poverty : ¬ canGive poor)
    : almsCanAddress fault ∧ ¬ canGive poor := ⟨luke fault, poverty⟩

/-- ST Suppl. 15.3. Many contrary diseases (contrary argument 1). -/
theorem different_species_of_fault_need_different_remedies_only_if_the_remedy_assignment_is_injective
    (E F : Type)
    (first second : E)
    (remedy : E → F)
    (distinctFaults : first ≠ second)
    (strictPairing : ∀ x y, remedy x = remedy y → x = y)
    : remedy first ≠ remedy second := fun h => distinctFaults (strictPairing first second h)

/-- ST Suppl. 15.3. Pilgrimages and other imposed disciplines (contrary argument 2). -/
theorem a_prescribed_work_outside_all_three_heads_would_disprove_the_threefold_classification
    (E : Type)
    (pilgrimage : E)
    (prescribed fallsUnderAlms fallsUnderFasting fallsUnderPrayer : E → Prop)
    (imposed : prescribed pilgrimage)
    (unlisted : ¬ (fallsUnderAlms pilgrimage ∨ fallsUnderFasting pilgrimage ∨ fallsUnderPrayer pilgrimage))
    : ¬ (∀ x, prescribed x → fallsUnderAlms x ∨ fallsUnderFasting x ∨ fallsUnderPrayer x) := fun h => unlisted (h pilgrimage imposed)

/-- ST Suppl. 15.3. The delight and exertion of prayer (reply 1). -/
theorem a_spiritually_delightful_prayer_can_still_cost_the_body
    (E : Type)
    (prayer : E)
    (spirituallyDelightful bodilyLabor : E → Prop)
    (sweetness : spirituallyDelightful prayer)
    (effort : bodilyLabor prayer)
    : ¬ (∀ x, spirituallyDelightful x → ¬ bodilyLabor x) := fun h => h prayer sweetness effort

/-- ST Suppl. 15.3. Avarice as an intermediate case (reply 2). -/
theorem a_fault_can_concern_bodily_possessions_without_having_bodily_pleasure_as_its_completion
    (E : Type)
    (avarice : E)
    (seeksExternalGoods completedInBodilyPleasure : E → Prop)
    (objectOfGreed : seeksExternalGoods avarice)
    (pleasureOfMind : ¬ completedInBodilyPleasure avarice)
    : ¬ (∀ x, seeksExternalGoods x → completedInBodilyPleasure x) := fun h => pleasureOfMind (h avarice objectOfGreed)

/-- ST Suppl. 15.3. Appropriateness and substitution (reply 3). -/
theorem a_substitute_can_be_assigned_when_the_fitting_remedy_is_inaccessible
    (E F : Type)
    (person : E)
    (fasting alms : F)
    (canPerform : E → F → Prop)
    (addressesFault : F → Prop)
    (unable : ¬ canPerform person fasting)
    (able : canPerform person alms)
    (reachesSameFault : addressesFault alms)
    : ∃ w, w ≠ fasting ∧ canPerform person w ∧ addressesFault w := ⟨alms, fun h => unable (h ▸ able), able, reachesSameFault⟩

/-- ST Suppl. 15.3. From species to roots (reply 4). -/
theorem classifying_each_fault_by_one_of_three_roots_allows_many_species_per_root
    (E F : Type)
    (root : E → F)
    (flesh eyes pride : F)
    (rootTreatment : F → Prop)
    (division : ∀ x, root x = flesh ∨ root x = eyes ∨ root x = pride)
    (allThree : rootTreatment flesh ∧ rootTreatment eyes ∧ rootTreatment pride)
    : ∀ x, rootTreatment (root x) := by
  intro x
  rcases division x with h | h | h
  · exact h ▸ allThree.1
  · exact h ▸ allThree.2.1
  · exact h ▸ allThree.2.2

/-- ST Suppl. 15.3. Classifying a composite work (reply 5). -/
theorem one_work_can_fall_under_several_heads_of_satisfaction
    (E : Type)
    (work : E)
    (benefitsNeighbor bodilyAffliction almsInKind fastingInKind : E → Prop)
    (service : benefitsNeighbor work)
    (effort : bodilyAffliction work)
    (alms : ∀ x, benefitsNeighbor x → almsInKind x)
    (fasting : ∀ x, bodilyAffliction x → fastingInKind x)
    : almsInKind work ∧ fastingInKind work := ⟨alms work service, fasting work effort⟩

/-- The three principal kinds of work and the three classifications in Suppl. 15.3. -/
inductive ReparativeWork where
  | alms | fasting | prayer
  deriving DecidableEq

inductive PenitentialGood where
  | external | bodily | spiritual
  deriving DecidableEq

inductive RootOfOffense where
  | eyes | flesh | pride
  deriving DecidableEq

inductive ObjectOfOffense where
  | neighbor | self | God
  deriving DecidableEq

def remedyForGood : PenitentialGood → ReparativeWork
  | .external => .alms
  | .bodily => .fasting
  | .spiritual => .prayer

def remedyForRoot : RootOfOffense → ReparativeWork
  | .eyes => .alms
  | .flesh => .fasting
  | .pride => .prayer

def remedyForObject : ObjectOfOffense → ReparativeWork
  | .neighbor => .alms
  | .self => .fasting
  | .God => .prayer

/-- ST Suppl. 15.3, main answer. The three applications of the division. -/
theorem the_three_classifications_match_exactly_on_the_corresponding_triples
    (good : PenitentialGood) (root : RootOfOffense) (target : ObjectOfOffense) :
    (remedyForGood good = remedyForRoot root ∧ remedyForRoot root = remedyForObject target) ↔
      ((good = .external ∧ root = .eyes ∧ target = .neighbor) ∨
       (good = .bodily ∧ root = .flesh ∧ target = .self) ∨
       (good = .spiritual ∧ root = .pride ∧ target = .God)) := by
  cases good <;> cases root <;> cases target <;> decide

end Aquinas.Supplement
