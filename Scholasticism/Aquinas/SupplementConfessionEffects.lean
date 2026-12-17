import Scholasticism.Aquinas.SupplementConfessionForm

namespace Aquinas.Supplement

/-- ST Suppl. 10.1. Contrition precedes confession (objection 1). -/
theorem the_prior_remission_of_guilt_would_exclude_confessional_agency_only_if_act_and_desire_were_unrelated
    (E : Type)
    (timeBefore : E)
    (hasRemission hasActualConfession : E → Prop)
    (contrition : hasRemission timeBefore)
    (chronologicalOrder : ¬ hasActualConfession timeBefore)
    : ¬ (∀ t, hasRemission t → hasActualConfession t) := fun h => chronologicalOrder (h timeBefore contrition)

/-- ST Suppl. 10.1. What becomes venial? (objection 2). -/
theorem the_apparent_conversion_of_one_fault_into_another_depends_on_reading_venial_as_a_kind_of_guilt
    (E : Type)
    (afterPardon : E)
    (calledVenial outstandingGuilt : E → Prop)
    (mastersWords : calledVenial afterPardon)
    (singleSense : ∀ x, calledVenial x → outstandingGuilt x)
    : outstandingGuilt afterPardon := singleSense afterPardon mastersWords

/-- ST Suppl. 10.1. A part sharing in sacramental efficacy (contrary argument 1). -/
theorem the_argument_from_penance_to_confession_requires_the_part_to_share_in_the_effect_of_the_whole
    (E F : Type)
    (confession penance : E)
    (guilt : F)
    (partOf : E → E → Prop)
    (removes : E → F → Prop)
    (part : partOf confession penance)
    (effectOfWhole : removes penance guilt)
    (participation : ∀ x y z, partOf x y → removes y z → removes x z)
    : removes confession guilt := participation confession penance guilt part effectOfWhole

/-- ST Suppl. 10.1. Desire before the act (reply 1). -/
theorem a_remission_preceding_actual_confession_can_already_include_the_purpose_of_confession
    (E : Type)
    (act : E)
    (genuineContrition includesPurpose actualDisclosure : E → Prop)
    (penance : genuineContrition act)
    (purpose : ∀ x, genuineContrition x → includesPurpose x)
    (beforeSpeech : ¬ actualDisclosure act)
    : includesPurpose act ∧ ¬ actualDisclosure act := ⟨purpose act penance, beforeSpeech⟩

/-- ST Suppl. 10.1. Three senses of venial (reply 2). -/
theorem a_pardonable_outcome_and_an_outstanding_venial_fault_are_different_respects
    (E : Type)
    (formerFault : E)
    (pardonedByEvent remainsUlteriorGuilt : E → Prop)
    (outcome : pardonedByEvent formerFault)
    (removal : ¬ remainsUlteriorGuilt formerFault)
    : ¬ (∀ x, pardonedByEvent x → remainsUlteriorGuilt x) := fun h => removal (h formerFault outcome)

/-- ST Suppl. 10.2. Two kinds of penalty (objection 1). -/
theorem exhaustion_of_penal_kinds_would_exclude_confession_only_if_each_kind_had_an_exclusive_assigned_remedy
    (E : Type)
    (p : E)
    (eternal temporal touchedByConfession : E → Prop)
    (alternatives : eternal p ∨ temporal p)
    (exclusivelyContrition : ∀ x, eternal x → ¬ touchedByConfession x)
    (exclusivelySatisfaction : ∀ x, temporal x → ¬ touchedByConfession x)
    : ¬ touchedByConfession p := alternatives.elim (exclusivelyContrition p) (exclusivelySatisfaction p)

/-- ST Suppl. 10.2. When the will counts for the deed (objection 2). -/
theorem a_full_substitution_of_intention_for_reception_would_make_a_later_increment_impossible
    (intendedBenefit receivedBenefit : Nat)
    (fullSubstitution : intendedBenefit = receivedBenefit)
    : ¬ intendedBenefit < receivedBenefit := by simp [fullSubstitution]

/-- ST Suppl. 10.2. The penal character of avowal (contrary argument 1). -/
theorem the_shame_of_disclosure_can_belong_to_the_class_of_penal_acts_that_reduce_a_debt
    (E : Type)
    (confession : E)
    (hasPenalElement canReduceDebt : E → Prop)
    (shame : hasPenalElement confession)
    (expiation : ∀ x, hasPenalElement x → canReduceDebt x)
    : canReduceDebt confession := expiation confession shame

/-- ST Suppl. 10.2. The contribution not wholly in the recipient’s control (reply 2). -/
theorem an_effect_received_from_another_can_increase_the_benefit_beyond_the_persons_prior_intention
    (benefitOfPurpose contributionOfMinister : Nat)
    (addedEffect : 0 < contributionOfMinister)
    : benefitOfPurpose < benefitOfPurpose + contributionOfMinister := Nat.lt_add_of_pos_right addedEffect

/-- ST Suppl. 10.3. Different causes and one effect (objection 1). -/
theorem two_distinct_sacraments_would_not_open_the_same_end_only_if_distinct_causes_had_disjoint_effects
    (E : Type)
    (baptism confession : E)
    (opensParadise : E → Prop)
    (baptismalEffect : opensParadise baptism)
    (differentRites : confession ≠ baptism)
    (exclusiveEffect : ∀ x y, opensParadise x → opensParadise y → x = y)
    : ¬ opensParadise confession := fun h => differentRites (exclusiveEffect confession baptism h baptismalEffect)

/-- ST Suppl. 10.3. Entry before an external act (objection 2). -/
theorem entry_before_an_actual_confession_rules_out_actual_performance_as_an_exceptionless_prior_condition
    (E : Type)
    (dying : E)
    (mayEnter hasActuallyConfessed : E → Prop)
    (entry : mayEnter dying)
    (beforeSpeech : ¬ hasActuallyConfessed dying)
    : ¬ (∀ x, mayEnter x → hasActuallyConfessed x) := fun h => beforeSpeech (h dying entry)

/-- ST Suppl. 10.3. The power symbolized by the keys (contrary argument 1). -/
theorem submission_to_the_keys_can_mediate_access_to_paradise
    (E : Type)
    (penitent : E)
    (confesses submitsToKeys wayOpened : E → Prop)
    (disclosure : confesses penitent)
    (submission : ∀ x, confesses x → submitsToKeys x)
    (keys : ∀ x, submitsToKeys x → wayOpened x)
    : wayOpened penitent := keys penitent (submission penitent disclosure)

/-- ST Suppl. 10.3. A single principal source (reply 1). -/
theorem distinct_rites_can_share_efficacy_from_one_passion
    (E F : Type)
    (baptism penance : E)
    (passion : F)
    (drawsOn : E → F → Prop)
    (differentRites : baptism ≠ penance)
    (first : drawsOn baptism passion)
    (second : drawsOn penance passion)
    : ∃ x y z, x ≠ y ∧ drawsOn x z ∧ drawsOn y z := ⟨baptism, penance, passion, differentRites, first, second⟩

/-- ST Suppl. 10.3. Opening before the act and a remaining impediment (reply 2). -/
theorem the_desire_of_confession_can_remove_one_obstacle_while_leaving_a_temporal_debt
    (E : Type)
    (penitent : E)
    (hasPurpose guiltyOfMortalFault stillOwesTemporalDebt : E → Prop)
    (intent : hasPurpose penitent)
    (pardoned : ¬ guiltyOfMortalFault penitent)
    (remaining : stillOwesTemporalDebt penitent)
    : hasPurpose penitent ∧ ¬ guiltyOfMortalFault penitent ∧ stillOwesTemporalDebt penitent := ⟨intent, pardoned, remaining⟩

/-- ST Suppl. 10.4. Hope from many meritorious acts (objection 1). -/
theorem a_shared_effect_is_not_exclusive_to_confession
    (E : Type)
    (confession otherMeritoriousAct : E)
    (givesHope : E → Prop)
    (other : otherMeritoriousAct ≠ confession)
    (merit : givesHope otherMeritoriousAct)
    : ¬ (∀ x, givesHope x → x = confession) := fun h => other (h otherMeritoriousAct merit)

/-- ST Suppl. 10.4. Tribulation and satisfaction (objection 2). -/
theorem the_argument_from_tribulation_establishes_a_route_to_hope_through_satisfaction
    (E : Type)
    (work : E)
    (satisfactory entailsTribulation canFosterHope : E → Prop)
    (satisfaction : satisfactory work)
    (burdensome : ∀ x, satisfactory x → entailsTribulation x)
    (romans : ∀ x, entailsTribulation x → canFosterHope x)
    : canFosterHope work := romans work (burdensome work satisfaction)

/-- ST Suppl. 10.4. The Master’s account of the penitent (contrary argument 1). -/
theorem the_masters_account_of_humility_and_meekness_supplies_an_intermediate_ground_of_hope
    (E : Type)
    (person : E)
    (confesses humbled growsMeek gainsHope : E → Prop)
    (disclosure : confesses person)
    (mastersAccount : ∀ x, confesses x → humbled x ∧ growsMeek x)
    (hope : ∀ x, humbled x → growsMeek x → gainsHope x)
    : gainsHope person := hope person (mastersAccount person disclosure).1 (mastersAccount person disclosure).2

/-- ST Suppl. 10.4. The principal ground of hope (reply 1). -/
theorem the_sacramental_ground_of_hope_can_be_distinguished_from_the_general_merit_of_an_act
    (E : Type)
    (confession : E)
    (meritorious foundedOnRedeemersGrace sacramentalGroundForHope : E → Prop)
    (act : meritorious confession)
    (foundation : foundedOnRedeemersGrace confession)
    (efficacy : ∀ x, foundedOnRedeemersGrace x → sacramentalGroundForHope x)
    : meritorious confession ∧ sacramentalGroundForHope confession := ⟨act, efficacy confession foundation⟩

/-- ST Suppl. 10.4. Experience of virtue and sacramental reliance (reply 2). -/
theorem tribulation_and_confession_can_give_hope_through_different_means
    (E F : Type)
    (suffering confession : E)
    (testedVirtue keys : F)
    (givesHopeThrough : E → F → Prop)
    (experience : givesHopeThrough suffering testedVirtue)
    (absolution : givesHopeThrough confession keys)
    (difference : testedVirtue ≠ keys)
    : ∃ x y, x ≠ y ∧ givesHopeThrough suffering x ∧ givesHopeThrough confession y := ⟨testedVirtue, keys, difference, experience, absolution⟩

end Aquinas.Supplement
