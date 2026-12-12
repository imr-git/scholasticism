import Scholasticism.Aquinas.SupplementAffinityAndHistoricalCauses

namespace Aquinas.Supplement

/-- ST Suppl. 55.3. The honor of an effect and a morally disordered act (objection 1). -/
theorem the_objection_from_dishonor_requires_every_effect_to_share_the_moral_character_of_its_source
    (E : Type)
    (union tie : E)
    (honorable : E → Prop)
    (produces : E → E → Prop)
    (oneDishonorable : ¬ honorable union)
    (tieHonorable : honorable tie)
    (moralTransmission : ∀ x y, produces x y → honorable y → honorable x)
    : ¬ produces union tie := fun h => oneDishonorable (moralTransmission union tie h tieHonorable)

/-- ST Suppl. 55.3. An alleged conflict with the definition (objection 2). -/
theorem the_kinship_objection_requires_the_same_pair_to_be_unable_to_bear_different_relations_on_different_grounds
    (E : Type)
    (first second : E)
    (bloodKin affinity : E → E → Prop)
    (kinship : bloodKin first second)
    (excludes : ∀ x y, bloodKin x y → ¬ affinity x y)
    : ¬ affinity first second := excludes first second kinship

/-- ST Suppl. 55.3. Which feature transmits the classification? (objection 3). -/
theorem a_common_moral_class_transfers_the_absence_of_affinity_only_if_that_class_is_the_causal_differentia
    (E : Type)
    (one other : E)
    (illicit groundsAffinity : E → Prop)
    (common : illicit one ∧ illicit other)
    (firstCase : ¬ groundsAffinity one)
    (rule : ∀ x y, illicit x → illicit y → groundsAffinity y → groundsAffinity x)
    : ¬ groundsAffinity other := fun h => firstCase (rule one other common.1 common.2 h)

/-- ST Suppl. 55.3. One body in 1 Corinthians 6 (contrary argument 1). -/
theorem pauls_one_body_description_supplies_the_ground_of_affinity_if_what_matters_is_the_union_itself
    (E : Type)
    (act : E)
    (oneBody groundsAffinity : E → Prop)
    (paul : oneBody act)
    (ground : ∀ x, oneBody x → groundsAffinity x)
    : groundsAffinity act := ground act paul

/-- ST Suppl. 55.3. The defining source of affinity (contrary argument 2). -/
theorem the_definition_admits_a_witness_having_the_required_bodily_ground_outside_the_marital_setting
    (E : Type)
    (act : E)
    (bodilyGround marital givesAffinity : E → Prop)
    (caseAtIssue : bodilyGround act ∧ ¬ marital act)
    (definitionRule : ∀ x, bodilyGround x → givesAffinity x)
    : ∃ x, givesAffinity x ∧ ¬ marital x := ⟨act, definitionRule act caseAtIssue.1, caseAtIssue.2⟩

/-- ST Suppl. 55.3. Two respects under which one act is considered (reply 1). -/
theorem a_single_act_can_have_a_natural_feature_grounding_affinity_and_an_additional_feature_carrying_the_moral_disorder
    (E : Type)
    (act : E)
    (naturalGround disorder groundsAffinity : E → Prop)
    (features : naturalGround act ∧ disorder act)
    (causalRule : ∀ x, naturalGround x → groundsAffinity x)
    : groundsAffinity act ∧ disorder act := ⟨causalRule act features.1, features.2⟩

def affineThroughRelative {Person : Type} (kin union : Person → Person → Prop) (x y : Person) : Prop :=
  x ≠ y ∧ ∃ middle, kin x middle ∧ union middle y

theorem distinct_paternal_and_maternal_paths_allow_overlap_of_kinship_and_affinity_without_reflexive_affinity
    (Person : Type) (subject paternalRelative maternalRelative : Person) (kin union : Person → Person → Prop)
    (paternal : kin subject paternalRelative) (maternal : kin subject maternalRelative)
    (marriage : union paternalRelative maternalRelative) (distinct : subject ≠ maternalRelative) :
    kin subject maternalRelative ∧ affineThroughRelative kin union subject maternalRelative ∧
      ¬ affineThroughRelative kin union subject subject :=
  ⟨maternal, ⟨distinct, paternalRelative, paternal, marriage⟩, fun h => h.1 rfl⟩

/-- ST Suppl. 55.3. The author’s criterion for a bodily cause (reply 3). -/
theorem the_absence_of_the_generative_ground_distinguishes_the_case_raised_by_the_third_objection
    (E : Type)
    (act : E)
    (meetsGenerativeCriterion groundsBodilyAffinity : E → Prop)
    (sourceClassification : ¬ meetsGenerativeCriterion act)
    (bodilyAccount : ∀ x, groundsBodilyAffinity x → meetsGenerativeCriterion x)
    : ¬ groundsBodilyAffinity act := fun h => sourceClassification (bodilyAccount act h)

/-- ST Suppl. 55.4. A preparatory promise can cease (objection 1). -/
theorem an_ending_betrothal_would_remove_every_derived_tie_only_if_the_ground_had_to_remain_active
    (E : Type)
    (later : E)
    (betrothed related : E → Prop)
    (ended : ¬ betrothed later)
    (dependsOnPresent : ∀ t, related t → betrothed t)
    : ¬ related later := fun h => ended (dependsOnPresent later h)

/-- ST Suppl. 55.4. A comparison based on physical proximity (objection 2). -/
theorem failure_of_the_physically_nearer_case_defeats_betrothal_only_if_the_effect_is_monotone_in_physical_proximity
    (E : Type)
    (promise incompleteAct : E)
    (bodilyProximity : E → Nat)
    (producesTie : E → Prop)
    (closer : bodilyProximity promise < bodilyProximity incompleteAct)
    (noTie : ¬ producesTie incompleteAct)
    (monotonicity : ∀ x y, bodilyProximity x < bodilyProximity y → producesTie x → producesTie y)
    : ¬ producesTie promise := fun h => noTie (monotonicity promise incompleteAct closer h)

/-- ST Suppl. 55.4. Counterexamples involving defective promises (objection 3). -/
theorem a_promise_by_ineligible_parties_can_defeat_unqualified_sufficiency_of_every_promise_for_the_instituted_tie
    (E : Type)
    (defective : E)
    (promise createsTie : E → Prop)
    (counterexample : promise defective ∧ ¬ createsTie defective)
    : ¬ (∀ x, promise x → createsTie x) := fun h => counterexample.2 (h defective counterexample.1)

/-- ST Suppl. 55.4. Alexander’s decision and the identity of its ground (contrary argument 1). -/
theorem the_decretal_case_of_a_brothers_former_betrothed_demonstrates_a_prohibition_even_without_resolving_its_precise_kind
    (E : Type)
    (woman : E)
    (betrothedToBrother canMarry : E → Prop)
    (historicalCase : betrothedToBrother woman ∧ ¬ canMarry woman)
    : ∃ x, betrothedToBrother x ∧ ¬ canMarry x := ⟨woman, historicalCase⟩

/-- ST Suppl. 55.4. The end to which the valid promise was directed (reply 1). -/
theorem a_past_valid_promise_can_remain_a_ground_of_the_instituted_tie_after_the_betrothal_itself_has_ended
    (E : Type)
    (later : E)
    (earlierValidPromise stillBetrothed publicHonesty : E → Prop)
    (condition : earlierValidPromise later ∧ ¬ stillBetrothed later)
    (ruleOfTheText : ∀ t, earlierValidPromise t → publicHonesty t)
    : publicHonesty later ∧ ¬ stillBetrothed later := ⟨ruleOfTheText later condition.1, condition.2⟩

inductive SourceOfMaritalConnection where
  | qualifyingBodilyUnion | presentMarriageAgreement | validBetrothal | noCompletedGround
inductive DerivedMaritalTie where | affinity | publicHonesty
def derivedTieFrom : SourceOfMaritalConnection → Option DerivedMaritalTie
  | .qualifyingBodilyUnion | .presentMarriageAgreement => some .affinity
  | .validBetrothal => some .publicHonesty
  | .noCompletedGround => none
theorem bodily_union_present_marital_agreement_and_a_valid_betrothal_support_different_grounds_in_the_reply :
    derivedTieFrom .qualifyingBodilyUnion = some .affinity ∧
    derivedTieFrom .presentMarriageAgreement = some .affinity ∧
    derivedTieFrom .validBetrothal = some .publicHonesty ∧
    derivedTieFrom .noCompletedGround = none := ⟨rfl, rfl, rfl, rfl⟩

/-- ST Suppl. 55.4. Validity at the time of betrothal (reply 3). -/
theorem the_rule_about_a_valid_betrothal_distinguishes_an_existing_bar_from_a_condition_without_a_present_impeding_effect
    (E : Type)
    (voidPromise validMinorPromise : E)
    (validBetrothal publicHonesty : E → Prop)
    (presentBar : ¬ validBetrothal voidPromise)
    (noOperativeBar : validBetrothal validMinorPromise)
    (ruleOfInstitution : ∀ x, publicHonesty x ↔ validBetrothal x)
    : ¬ publicHonesty voidPromise ∧ publicHonesty validMinorPromise := ⟨fun h => presentBar ((ruleOfInstitution voidPromise).mp h), (ruleOfInstitution validMinorPromise).mpr noOperativeBar⟩

end Aquinas.Supplement
