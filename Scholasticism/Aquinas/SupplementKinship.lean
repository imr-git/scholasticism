import Scholasticism.Aquinas.SupplementConsent

namespace Aquinas.Supplement

/-- ST Suppl. 54.1. A common stock. -/
theorem a_common_ancestor_witnesses_a_symmetric_relation
    (E : Type)
    (left right : E)
    (ancestor : E → E → Prop)
    (root : ∃ x, ancestor x left ∧ ancestor x right)
    : ∃ x, ancestor x right ∧ ancestor x left := by
  obtain ⟨x, l, r⟩ := root
  exact ⟨x, r, l⟩

/-- ST Suppl. 54.2. Counting degrees of collateral descent. -/
theorem the_civil_and_canonical_measures_differ_for_siblings
    (distance : Nat)
    (civil canonical : Nat → Nat → Nat)
    (oneStep : distance = 1)
    (civilRule : ∀ i j, civil i j = i + j)
    (canonRule : ∀ i, canonical i i = i)
    : civil distance distance = 2 ∧ canonical distance distance = 1 := by
  rw [oneStep, civilRule, canonRule]
  decide

/-- ST Suppl. 54.3. Grounds for excluding close relatives. -/
theorem one_kinship_prohibition_can_have_a_distinct_legislative_ground
    (E : Type)
    (direct remoter : E)
    (intrinsicConflict statute barsUnion : E → Prop)
    (reverence : intrinsicConflict direct)
    (enacted : statute remoter)
    (first : ∀ x, intrinsicConflict x → barsUnion x)
    (second : ∀ x, statute x → barsUnion x)
    : barsUnion direct ∧ barsUnion remoter := ⟨first direct reverence, second remoter enacted⟩

/-- ST Suppl. 54.4. A changing historical limit. -/
theorem a_change_of_degree_limit_can_change_the_status_of_the_same_pair
    (oldLimit newLimit degree : Nat)
    (former : degree ≤ oldLimit)
    (revised : newLimit < degree)
    : degree ≤ oldLimit ∧ ¬ degree ≤ newLimit := ⟨former, Nat.not_le_of_gt revised⟩

/-- ST Suppl. 55.1. Descent and affinity. -/
theorem union_with_a_blood_relative_supplies_a_witness_for_affinity
    (E : Type)
    (spouse kinsman relative : E)
    (bodilyUnion kin : E → E → Prop)
    (marriage : bodilyUnion spouse kinsman)
    (descent : kin kinsman relative)
    : ∃ middle, bodilyUnion spouse middle ∧ kin middle relative := ⟨kinsman, marriage, descent⟩

/-- ST Suppl. 55.2. A relation founded on a past act. -/
theorem the_death_of_the_intermediary_does_not_undo_a_past_ground
    (E : Type)
    (spouse middle relative : E)
    (formerlyUnited kin affinity : E → E → Prop)
    (alive : E → Prop)
    (union : formerlyUnited spouse middle)
    (descent : kin middle relative)
    (death : ¬ alive middle)
    (historicalGround : ∀ x y z, formerlyUnited x y → kin y z → affinity x z)
    : affinity spouse relative ∧ ¬ alive middle := ⟨historicalGround spouse middle relative union descent, death⟩

/-- ST Suppl. 55.3. A ground shared by different unions. -/
theorem the_sources_physical_ground_can_be_present_outside_lawful_marriage
    (E : Type)
    (act : E)
    (bodilyUnion lawful bearsAffinity : E → Prop)
    (union : bodilyUnion act)
    (illicit : ¬ lawful act)
    (ground : ∀ x, bodilyUnion x → bearsAffinity x)
    : bearsAffinity act ∧ ¬ lawful act := ⟨ground act union, illicit⟩

/-- ST Suppl. 55.4. An ecclesiastical rule concerning betrothal. -/
theorem betrothal_can_ground_a_rule_of_public_honesty_before_actual_affinity
    (E : Type)
    (pair : E)
    (betrothed actualUnion publicHonesty actualAffinity : E → Prop)
    (promise : betrothed pair)
    (noUnion : ¬ actualUnion pair)
    (institution : ∀ x, betrothed x → publicHonesty x)
    (ground : ∀ x, actualAffinity x → actualUnion x)
    : publicHonesty pair ∧ ¬ actualAffinity pair := ⟨institution pair promise, fun h => noUnion (ground pair h)⟩

/-- ST Suppl. 55.5. Iteration of a marriage link. -/
theorem an_iterated_marriage_link_is_not_the_first_kind_of_affinity
    (E : Type)
    (secondLink : E)
    (iterated firstKind barredByFirstKind : E → Prop)
    (chain : iterated secondLink)
    (kinds : ∀ x, iterated x → ¬ firstKind x)
    (rule : ∀ x, barredByFirstKind x → firstKind x)
    : ¬ barredByFirstKind secondLink := fun h => kinds secondLink chain (rule secondLink h)

/-- ST Suppl. 55.6. Priority of an impediment. -/
theorem the_time_of_affinity_changes_its_effect_on_a_bond
    (E : Type)
    (first later : E)
    (preexistingAffinity laterAffinity preventsBond dissolvesBond : E → Prop)
    (prior : preexistingAffinity first)
    (subsequent : laterAffinity later)
    (initiation : ∀ x, preexistingAffinity x → preventsBond x)
    (maintenance : ∀ x, laterAffinity x → ¬ dissolvesBond x)
    : preventsBond first ∧ ¬ dissolvesBond later := ⟨initiation first prior, maintenance later subsequent⟩

/-- ST Suppl. 55.7. Transport of degree. -/
theorem affinity_inherits_the_degree_of_the_intervening_descent
    (E : Type)
    (ego spouse relative : E)
    (bloodDegree affineDegree : E → E → Nat)
    (marriedTo : E → E → Prop)
    (degree : Nat)
    (marriage : marriedTo relative spouse)
    (measure : bloodDegree ego relative = degree)
    (transport : ∀ x y z, marriedTo y z → affineDegree x z = bloodDegree x y)
    : affineDegree ego spouse = degree := (transport ego relative spouse marriage).trans measure

/-- ST Suppl. 55.8. The range of the inherited degree. -/
theorem degrees_realized_by_affinity_and_blood_have_the_same_range_under_transport
    (E : Type)
    (kin affine : E → Nat)
    (mate : E → E)
    (forward : ∀ x, affine (mate x) = kin x)
    (backward : ∀ y, ∃ x, kin x = affine y)
    : ∀ d, (∃ x, kin x = d) ↔ (∃ y, affine y = d) := by
  intro d
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨mate x, (forward x).trans hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := backward y
    exact ⟨x, hx.trans hy⟩

/-- ST Suppl. 55.9. The historical court’s duty to intervene. -/
theorem the_proposed_official_duty_follows_from_a_bar_to_valid_contraction
    (E : Type)
    (couple : E)
    (prohibitedKinship validUnion continuingActToPrevent : E → Prop)
    (prohibition : prohibitedKinship couple)
    (invalidity : ∀ x, prohibitedKinship x → ¬ validUnion x)
    (office : ∀ x, ¬ validUnion x → continuingActToPrevent x)
    : continuingActToPrevent couple := office couple (invalidity couple prohibition)

/-- ST Suppl. 55.10. Accusing an act on the basis of a hidden circumstance. -/
theorem an_unknown_impediment_can_explain_incorrect_public_assessment
    (E : Type)
    (marriageCase : E)
    (reputedValid hiddenImpediment actuallyValid : E → Prop)
    (presumption : reputedValid marriageCase)
    (fact : hiddenImpediment marriageCase)
    (legalEffect : ∀ x, hiddenImpediment x → ¬ actuallyValid x)
    : reputedValid marriageCase ∧ ¬ actuallyValid marriageCase := ⟨presumption, legalEffect marriageCase fact⟩

/-- ST Suppl. 55.11. Evidence in the medieval procedure. -/
theorem admitting_reported_testimony_does_not_remove_the_requirement_of_evidence
    (E : Type)
    (testimony : E)
    (receivedByReport admissible suppliesEvidence : E → Prop)
    (hearsay : receivedByReport testimony)
    (exceptionRule : ∀ x, receivedByReport x → admissible x)
    (evidence : ∀ x, admissible x → suppliesEvidence x)
    : ∃ x, receivedByReport x ∧ suppliesEvidence x := ⟨testimony, hearsay, evidence testimony (exceptionRule testimony hearsay)⟩

/-- ST Suppl. 56.1. Spiritual kinship before and after marriage. -/
theorem a_subsequent_emergency_baptism_preserves_an_existing_bond
    (E : Type)
    (household : E)
    (alreadyMarried emergencyBaptism laterKinship dissolves : E → Prop)
    (marriage : alreadyMarried household)
    (baptism : emergencyBaptism household)
    (genesis : ∀ x, emergencyBaptism x → laterKinship x)
    (priority : ∀ x, alreadyMarried x → laterKinship x → ¬ dissolves x)
    : laterKinship household ∧ ¬ dissolves household := ⟨genesis household baptism, priority household marriage (genesis household baptism)⟩

/-- ST Suppl. 56.2. Competing accounts of the relevant rites. -/
theorem the_common_opinion_limits_sacramental_kinship_to_two_rites
    (E : Type)
    (baptism confirmation catechesis : E)
    (generatesKinship : E → Prop)
    (classification : ∀ x, generatesKinship x → x = baptism ∨ x = confirmation)
    (distinctB : catechesis ≠ baptism)
    (distinctC : catechesis ≠ confirmation)
    : ¬ generatesKinship catechesis := fun h => (classification catechesis h).elim distinctB distinctC

/-- ST Suppl. 56.3. Minister and sponsor. -/
theorem the_minister_and_sponsor_have_distinct_roles_in_spiritual_generation
    (E : Type)
    (minister sponsor child : E)
    (administers sponsors spiritualKin : E → E → Prop)
    (rite : administers minister child)
    (reception : sponsors sponsor child)
    (divineInstrument : ∀ x y, administers x y → spiritualKin x y)
    (churchRepresentative : ∀ x y, sponsors x y → spiritualKin x y)
    : spiritualKin minister child ∧ spiritualKin sponsor child := ⟨divineInstrument minister child rite, churchRepresentative sponsor child reception⟩

/-- ST Suppl. 56.4. A relation attributed through one’s own act. -/
theorem personal_sponsorship_and_the_spousal_relation_enter_a_derived_claim
    (E : Type)
    (sponsor spouse child : E)
    (sponsors oneFlesh derivedKin : E → E → Prop)
    (rite : sponsors sponsor child)
    (union : oneFlesh spouse sponsor)
    (derivative : ∀ x y z, oneFlesh x y → sponsors y z → derivedKin x z)
    : derivedKin spouse child := derivative spouse sponsor child union rite

/-- ST Suppl. 56.5. Three forms of spiritual relationship. -/
theorem a_shared_child_connects_a_spiritual_parent_and_natural_parent
    (E : Type)
    (sponsor parent child : E)
    (spiritualParent naturalParent : E → E → Prop)
    (rite : spiritualParent sponsor child)
    (birth : naturalParent parent child)
    : ∃ x, spiritualParent sponsor x ∧ naturalParent parent x := ⟨child, rite, birth⟩

/-- ST Suppl. 57.1. Adoption as a legal transition. -/
theorem adoption_establishes_a_legal_relation_to_a_former_outsider
    (E : Type)
    (adopter child : E)
    (outsider legallyReceived filialStanding : E → E → Prop)
    (former : outsider child adopter)
    (act : legallyReceived adopter child)
    (institution : ∀ x y, legallyReceived x y → filialStanding y x)
    : outsider child adopter ∧ filialStanding child adopter := ⟨former, institution adopter child act⟩

/-- ST Suppl. 57.2. Adoptive kinship and shared residence. -/
theorem common_household_and_legal_recognition_ground_the_historical_prohibition
    (E : Type)
    (adoptivePair : E)
    (sharesHousehold civilBar churchRecognizes : E → Prop)
    (residence : sharesHousehold adoptivePair)
    (statute : ∀ x, sharesHousehold x → civilBar x)
    (received : ∀ x, civilBar x → churchRecognizes x)
    : churchRecognizes adoptivePair := received adoptivePair (statute adoptivePair residence)

/-- ST Suppl. 57.3. Duration of the three adoptive relationships. -/
theorem emancipation_can_end_a_collateral_adoptive_impediment
    (E : Type)
    (pair : E)
    (collateral emancipated remainsUnderPower continuingBar : E → Prop)
    (kind : collateral pair)
    (freedom : emancipated pair)
    (release : ∀ x, emancipated x → ¬ remainsUnderPower x)
    (condition : ∀ x, collateral x → continuingBar x → remainsUnderPower x)
    : ¬ continuingBar pair := fun h => release pair freedom (condition pair kind h)

end Aquinas.Supplement
