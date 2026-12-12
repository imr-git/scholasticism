import Scholasticism.Aquinas.SupplementKinshipLawAndTime

namespace Aquinas.Supplement

/-- ST Suppl. 55.1. The name of a cause and the name of its effect (objection 1). -/
theorem denying_the_name_affinity_of_the_spouses_defeats_an_indirect_relation_only_if_every_cause_bears_the_name_of_its_effect
    (E : Type)
    (wife husband relative : E)
    (affinal : E → E → Prop)
    (maritalName : ¬ affinal wife husband)
    (transferToCause : ∀ x, affinal wife x → affinal wife husband)
    : ¬ affinal wife relative := fun h => maritalName (transferToCause relative h)

/-- ST Suppl. 55.1. Separate persons of the same family (objection 2). -/
theorem numerical_distinction_of_two_relatives_excludes_a_derived_union_only_if_their_shared_root_is_disregarded
    (E : Type)
    (husband relative wife : E)
    (relatedTo : E → E → Prop)
    (separatePersons : husband ≠ relative)
    (exclusive : ∀ x y, x ≠ y → relatedTo wife x → ¬ relatedTo wife y)
    (marriage : relatedTo wife husband)
    : ¬ relatedTo wife relative := exclusive husband relative separatePersons marriage

/-- ST Suppl. 55.1. A relation arising without present motion in both subjects (objection 3). -/
theorem lack_of_a_new_event_in_a_relative_blocks_an_affinal_relation_only_if_all_real_relations_require_a_concurrent_event_in_each_endpoint
    (E : Type)
    (relative : E)
    (changedNow acquiresAffinity : E → Prop)
    (noCurrentChange : ¬ changedNow relative)
    (simultaneity : ∀ x, acquiresAffinity x → changedNow x)
    : ¬ acquiresAffinity relative := fun h => noCurrentChange (simultaneity relative h)

/-- ST Suppl. 55.1. The spouses as one flesh (contrary argument 1). -/
theorem the_one_flesh_argument_transfers_the_husbands_tie_to_a_relative_under_an_explicit_rule_of_derived_relatedness
    (E : Type)
    (wife husband relative : E)
    (maritalUnion bloodKin derivedKin : E → E → Prop)
    (marriage : maritalUnion wife husband)
    (kinship : bloodKin husband relative)
    (oneFlesh : ∀ x y z, maritalUnion x y → bloodKin y z → derivedKin x z)
    : derivedKin wife relative := oneFlesh wife husband relative marriage kinship

/-- ST Suppl. 55.1. Gregory’s worked example in the Sentences (contrary argument 2). -/
theorem the_authorities_collected_by_lombard_apply_the_same_degree_to_the_spouses_sister_as_to_a_sibling
    (E : Type)
    (spouse sister : E)
    (bloodDegree affineDegree : E → E → Nat)
    (sisters : bloodDegree spouse sister = 1)
    (citedRule : ∀ x y, affineDegree x y = bloodDegree x y)
    : affineDegree spouse sister = 1 := (citedRule spouse sister).trans sisters

/-- ST Suppl. 55.1. An equivocal cause and the derived relation (reply 1). -/
theorem a_distinct_marital_relation_can_cause_an_affinal_relation_without_being_named_affinity
    (E : Type)
    (marriage affinity : E)
    (name : E → Nat)
    (causes : E → E → Prop)
    (ground : causes marriage affinity)
    (names : name marriage ≠ name affinity)
    : ¬ (∀ x y, causes x y → name x = name y) := fun h => names (h marriage affinity ground)

/-- ST Suppl. 55.1. Connected in one respect and distant in another (reply 2). -/
theorem the_common_root_and_distinct_persons_allow_a_derived_relation_with_a_different_kind_of_link
    (E : Type)
    (wife husband relative : E)
    (sharesRoot joinedDirectly affinal : E → E → Prop)
    (blood : sharesRoot husband relative ∧ husband ≠ relative)
    (union : joinedDirectly wife husband)
    (derivative : ∀ x y z, joinedDirectly x y → sharesRoot y z → y ≠ z → affinal x z)
    : affinal wife relative ∧ husband ≠ relative := ⟨derivative wife husband relative union blood.1 blood.2, blood.2⟩

theorem a_later_equality_can_arise_through_one_subjects_change_against_a_quantity_the_other_already_had
    (firstBefore secondBefore firstAfter secondAfter : Nat)
    (notYetEqual : firstBefore < secondBefore) (secondStable : secondAfter = secondBefore)
    (firstGrowsTo : firstAfter = secondBefore) :
    firstBefore ≠ secondBefore ∧ firstAfter = secondAfter ∧ firstBefore < firstAfter := by omega

/-- ST Suppl. 55.2. Romans 7 and the continuing cause assumed by the objection (objection 1). -/
theorem the_death_of_a_spouse_ends_affinity_only_under_the_assumption_that_present_marriage_is_its_continuing_cause
    (E : Type)
    (laterTime : E)
    (marriageContinues affineTie : E → Prop)
    (romans : ¬ marriageContinues laterTime)
    (continuingCause : ∀ t, affineTie t → marriageContinues t)
    : ¬ affineTie laterTime := fun h => romans (continuingCause laterTime h)

/-- ST Suppl. 55.2. The intermediary’s former kinship (objection 2). -/
theorem the_disappearance_of_the_dead_intermediarys_present_relation_would_end_the_survivors_tie_only_if_it_were_the_necessary_proximate_cause
    (E : Type)
    (time : E)
    (intermediarysCurrentKinship survivorsAffinity : E → Prop)
    (firstLost : ¬ intermediarysCurrentKinship time)
    (continuingDependence : ∀ t, survivorsAffinity t → intermediarysCurrentKinship t)
    : ¬ survivorsAffinity time := fun h => firstLost (continuingDependence time h)

/-- ST Suppl. 55.2. The two surviving endpoints (contrary argument 1). -/
theorem an_enduring_tie_between_living_endpoints_can_survive_the_death_of_the_intermediary
    (E : Type)
    (wife relative intermediate : E)
    (alive : E → Prop)
    (historicTie remains : E → E → Prop)
    (survivors : alive wife ∧ alive relative)
    (death : ¬ alive intermediate)
    (ground : historicTie wife relative)
    (persistence : ∀ x y, historicTie x y → alive x → alive y → remains x y)
    : remains wife relative ∧ ¬ alive intermediate := ⟨persistence wife relative ground survivors.1 survivors.2, death⟩

def remainsAffinalByPastUnion (unionAt now : Nat) (firstAlive secondAlive : Bool) : Prop :=
  unionAt ≤ now ∧ firstAlive = true ∧ secondAlive = true

theorem a_preceding_union_remains_a_past_event_at_every_later_date_while_life_is_required_only_of_the_two_affines
    (event date later : Nat) (eventPassed : event ≤ date) (timeAdvances : date ≤ later) :
    remainsAffinalByPastUnion event later true true ∧
    ¬ remainsAffinalByPastUnion event later false true ∧
    ¬ remainsAffinalByPastUnion event later true false := by
  unfold remainsAffinalByPastUnion
  simp [Nat.le_trans eventPassed timeAdvances]

/-- ST Suppl. 55.2. What it means that a union once took place (reply 1). -/
theorem a_union_completed_before_a_death_remains_earlier_than_any_subsequent_time
    (dateOfUnion dateOfDeath later : Nat)
    (beforeDeath : dateOfUnion < dateOfDeath)
    (afterDeath : dateOfDeath ≤ later)
    : dateOfUnion < later := Nat.lt_of_lt_of_le beforeDeath afterDeath

/-- ST Suppl. 55.2. The proximate historical cause (reply 2). -/
theorem a_prior_union_with_a_then_living_relative_is_an_available_intermediate_witness_after_death
    (E : Type)
    (wife intermediate relative : E)
    (onceUnited onceKin : E → E → Prop)
    (alive : E → Prop)
    (history : onceUnited wife intermediate ∧ onceKin intermediate relative)
    (death : ¬ alive intermediate)
    : ∃ p, onceUnited wife p ∧ onceKin p relative ∧ ¬ alive p := ⟨intermediate, history.1, history.2, death⟩

end Aquinas.Supplement
