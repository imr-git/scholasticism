import Scholasticism.Aquinas.SupplementAffinityAndPublicHonesty

namespace Aquinas.Supplement

/-- ST Suppl. 55.5. The older canons on successive marriages (objection 1). -/
theorem the_older_prohibitions_reported_for_a_relatives_widow_imply_true_affinity_only_if_public_honesty_is_excluded_as_a_ground
    (E : Type)
    (widow : E)
    (prohibited firstKindAffinity : E → Prop)
    (decrees : prohibited widow)
    (uniqueGround : ∀ x, prohibited x → firstKindAffinity x)
    : firstKindAffinity widow := uniqueGround widow decrees

/-- ST Suppl. 55.5. The shared numerical scale (objection 2). -/
theorem equal_degree_numbers_transmit_the_causal_role_of_blood_kinship_only_if_the_degree_exhausts_the_kind_of_tie
    (E : Type)
    (kin affinity : E)
    (degree : E → Nat)
    (causesFirstKind : E → Prop)
    (equalNumerals : degree kin = degree affinity)
    (kinshipGround : causesFirstKind kin)
    (numericalCriterion : ∀ x y, degree x = degree y → causesFirstKind x → causesFirstKind y)
    : causesFirstKind affinity := numericalCriterion kin affinity equalNumerals kinshipGround

/-- ST Suppl. 55.5. The scope of an identity argument (objection 3). -/
theorem transitivity_of_identity_can_transfer_a_connection_only_if_the_intermediate_identifications_hold_in_every_relevant_respect
    (E : Type)
    (first middle last : E)
    (profile : E → Nat)
    (firstIdentity : profile first = profile middle)
    (secondIdentity : profile middle = profile last)
    : profile first = profile last := firstIdentity.trans secondIdentity

/-- ST Suppl. 55.5. The counterexample involving two earlier partners (contrary argument 1). -/
theorem a_general_closure_rule_is_refuted_if_it_would_forbid_marriage_to_either_of_two_women_in_the_reported_counterexample
    (E : Type)
    (first second : E)
    (bothAssociated barred : E → Prop)
    (exampleCase : bothAssociated first ∧ bothAssociated second)
    (permissible : ¬ barred first)
    : ¬ (∀ x, bothAssociated x → barred x) := fun h => permissible (h first exampleCase.1)

/-- ST Suppl. 55.5. A widow’s first and second husbands (contrary argument 2). -/
theorem an_unrestricted_closure_rule_for_a_widows_later_husband_would_give_a_relation_even_to_the_deceased_earlier_husband
    (E : Type)
    (earlierHusband : E)
    (linkedThroughWife secondKind : E → Prop)
    (sharedSpouse : linkedThroughWife earlierHusband)
    (denied : ¬ secondKind earlierHusband)
    : ¬ (∀ x, linkedThroughWife x → secondKind x) := fun h => denied (h earlierHusband sharedSpouse)

/-- ST Suppl. 55.5. The relatives of both spouses (contrary argument 3). -/
theorem the_argument_from_a_stronger_tie_requires_monotonicity_across_distinct_kinds_of_extension
    (E : Type)
    (bloodSide affineSide : E)
    (strength : E → Nat)
    (transfersTie : E → Prop)
    (ranking : strength affineSide < strength bloodSide)
    (strongerFails : ¬ transfersTie bloodSide)
    (monotonicity : ∀ x y, strength x < strength y → transfersTie x → transfersTie y)
    : ¬ transfersTie affineSide := fun h => strongerFails (monotonicity affineSide bloodSide ranking h)

structure KinshipAccount where
  maritalSteps : Nat
  kinDegree : Nat

def KinshipAccount.marriedExtension (p : KinshipAccount) : KinshipAccount :=
  {p with maritalSteps := p.maritalSteps + 1}
def KinshipAccount.generationExtension (p : KinshipAccount) : KinshipAccount :=
  {p with kinDegree := p.kinDegree + 1}
def kindFormerlyIncluded (p : KinshipAccount) : Prop := 0 < p.maritalSteps ∧ p.maritalSteps ≤ 3
def kindLaterIncluded (p : KinshipAccount) : Prop := p.maritalSteps = 1

theorem adding_marriages_changes_affinity_kind_while_an_added_generation_preserves_kind_and_changes_degree
    (d : Nat) :
    let blood : KinshipAccount := ⟨0, d⟩
    let first := blood.marriedExtension
    let second := first.marriedExtension
    let third := second.marriedExtension
    kindLaterIncluded first ∧ kindFormerlyIncluded second ∧ kindFormerlyIncluded third ∧
    ¬ kindLaterIncluded second ∧ ¬ kindLaterIncluded third ∧
    first.generationExtension.maritalSteps = first.maritalSteps ∧
    first.generationExtension.kinDegree = d + 1 := by
  simp [kindLaterIncluded, kindFormerlyIncluded, KinshipAccount.marriedExtension, KinshipAccount.generationExtension]

/-- ST Suppl. 55.5. Different operations on the relationship (reply 2). -/
theorem the_same_degree_does_not_make_a_marital_step_equivalent_to_a_step_of_generation
    (E : Type)
    (marriage generation : E)
    (altersKind preservesDegree : E → Prop)
    (maritalCase : altersKind marriage ∧ preservesDegree marriage)
    (geneticCase : ¬ altersKind generation ∧ ¬ preservesDegree generation)
    : (∃ x, altersKind x ∧ preservesDegree x) ∧ (∃ x, ¬ altersKind x ∧ ¬ preservesDegree x) := ⟨⟨marriage, maritalCase⟩, ⟨generation, geneticCase⟩⟩

/-- ST Suppl. 55.5. Degree is the shared respect (reply 3). -/
theorem identity_of_the_degree_does_not_entail_identity_of_kind_between_a_wife_and_her_husbands_blood_relative
    (E : Type)
    (kin affine : E)
    (kind degree : E → Nat)
    (sameDegree : degree kin = degree affine)
    (difference : kind kin ≠ kind affine)
    : ¬ (∀ x y, degree x = degree y → kind x = kind y) := fun h => difference (h kin affine sameDegree)

/-- ST Suppl. 55.5. The missing first step (reply 4). -/
theorem without_a_first_kind_link_to_the_shared_partner_the_two_further_affinal_steps_in_the_objection_do_not_begin
    (E : Type)
    (first second proposed : E)
    (hasFirst hasSecond hasThird : E → Prop)
    (missing : ¬ hasFirst first)
    (dependsSecond : hasSecond second → hasFirst first)
    (dependsThird : hasThird proposed → hasSecond second)
    : ¬ hasSecond second ∧ ¬ hasThird proposed := ⟨fun h => missing (dependsSecond h), fun h => missing (dependsSecond (dependsThird h))⟩

/-- ST Suppl. 55.5. The two husbands in the second contrary (reply 5). -/
theorem the_second_husband_does_not_acquire_second_kind_affinity_to_the_first_when_the_wife_was_never_his_first_kind_affine
    (E : Type)
    (firstHusband secondHusband : E)
    (firstKindThroughWife secondKindThroughWife : E → Prop)
    (noInitial : ¬ firstKindThroughWife firstHusband)
    (requires : secondKindThroughWife secondHusband → firstKindThroughWife firstHusband)
    : ¬ secondKindThroughWife secondHusband := fun h => noInitial (requires h)

/-- ST Suppl. 55.5. Orientation matters in the historical extension (reply 6). -/
theorem an_affines_child_and_new_spouse_supply_forward_extensions_while_a_parent_or_brother_need_not_supply_either
    (E : Type)
    (child husband father brother : E)
    (addedByBirth addedByMarriage : E → Prop)
    (forward : addedByBirth child ∧ addedByMarriage husband)
    (relatives : (¬ addedByBirth father ∧ ¬ addedByMarriage father) ∧ (¬ addedByBirth brother ∧ ¬ addedByMarriage brother))
    : (addedByBirth child ∨ addedByMarriage child) ∧ (addedByBirth husband ∨ addedByMarriage husband) ∧ ¬ (addedByBirth father ∨ addedByMarriage father) ∧ ¬ (addedByBirth brother ∨ addedByMarriage brother) := ⟨Or.inl forward.1, Or.inr forward.2, fun h => h.elim relatives.1.1 relatives.1.2, fun h => h.elim relatives.2.1 relatives.2.2⟩

/-- ST Suppl. 55.6. The marriage causing affinity and a subsequent marriage (objection 1). -/
theorem an_effect_of_one_marriage_can_bar_another_unless_every_marriage_is_identified_with_its_producing_instance
    (E : Type)
    (originating contemplated : E)
    (compatibleWithAffinity : E → Prop)
    (ownCause : compatibleWithAffinity originating)
    (proposedUniformity : ∀ x y, compatibleWithAffinity x → compatibleWithAffinity y)
    : compatibleWithAffinity contemplated := proposedUniformity originating contemplated ownCause

/-- ST Suppl. 55.6. The objection’s property analogy (objection 2). -/
theorem the_inheritance_argument_requires_treating_the_surviving_wife_as_an_item_of_the_estate
    (E : Type)
    (wife : E)
    (estateItem inheritable : E → Prop)
    (classification : estateItem wife)
    (rule : ∀ x, estateItem x → inheritable x)
    : inheritable wife := rule wife classification

/-- ST Suppl. 55.6. The father’s wife in Leviticus 18 (contrary argument 1). -/
theorem the_levitical_case_supplies_an_affinal_prohibition_without_a_blood_tie_to_the_woman
    (E : Type)
    (fathersWife : E)
    (affine prohibited : E → Prop)
    (relationship : affine fathersWife)
    (leviticus : prohibited fathersWife)
    : ∃ x, affine x ∧ prohibited x := ⟨fathersWife, relationship, leviticus⟩

/-- ST Suppl. 55.6. Two unions and two matrimonial ends (reply 1). -/
theorem the_marriage_that_established_a_tie_and_a_subsequent_marriage_it_precludes_have_distinct_roles
    (E : Type)
    (original proposed : E)
    (producedTie obstructsNewFriendship weakensRestraint barred : E → Prop)
    (cause : producedTie original)
    (conflict : obstructsNewFriendship proposed ∧ weakensRestraint proposed)
    (rule : ∀ x, obstructsNewFriendship x → weakensRestraint x → barred x)
    : producedTie original ∧ barred proposed := ⟨cause, rule proposed conflict.1 conflict.2⟩

/-- ST Suppl. 55.6. Marriage and the estate (reply 2). -/
theorem the_one_flesh_ground_distinguishes_a_spouse_from_property_transmitted_at_death
    (E : Type)
    (wife estate : E)
    (oneFleshWithDeceased passesAsProperty : E → Prop)
    (maritalGround : oneFleshWithDeceased wife)
    (goods : passesAsProperty estate ∧ ¬ oneFleshWithDeceased estate)
    (distinctSort : ∀ x, oneFleshWithDeceased x → ¬ passesAsProperty x)
    : ¬ passesAsProperty wife ∧ passesAsProperty estate := ⟨distinctSort wife maritalGround, goods.1⟩

/-- ST Suppl. 55.7. Intrinsic or derivative measurement (objection 1). -/
theorem treating_every_proximity_as_intrinsically_measured_would_give_affinity_its_own_measure
    (E : Type)
    (affinity : E)
    (proximity hasIndependentDegrees : E → Prop)
    (classified : proximity affinity)
    (supposedUniversal : ∀ x, proximity x → hasIndependentDegrees x)
    : hasIndependentDegrees affinity := supposedUniversal affinity classified

/-- ST Suppl. 55.7. Lombard on the child of a second marriage (objection 2). -/
theorem the_historical_exclusion_of_a_child_from_a_second_union_proves_independent_degrees_only_if_no_other_ground_explains_that_exclusion
    (E : Type)
    (child : E)
    (prohibited independentlyAffinal : E → Prop)
    (earlierRule : prohibited child)
    (proposedGround : ∀ x, prohibited x → independentlyAffinal x)
    : independentlyAffinal child := proposedGround child earlierRule

/-- ST Suppl. 55.7. The contrary from the cause of the relation (contrary argument 1). -/
theorem if_an_affinal_degree_is_taken_from_the_associated_blood_degree_a_change_of_affinal_number_requires_a_change_in_the_underlying_measure
    (E : Type)
    (first second : E)
    (bloodDegree affineDegree : E → Nat)
    (rule : ∀ x, affineDegree x = bloodDegree x)
    (unequal : affineDegree first ≠ affineDegree second)
    : bloodDegree first ≠ bloodDegree second := fun h => unequal ((rule first).trans (h.trans (rule second).symm))

/-- ST Suppl. 55.7. Ascent or descent supplies the numbers (reply 1). -/
theorem an_affines_degree_of_two_can_be_recovered_from_the_intermediate_blood_path
    (E : Type)
    (relative : E)
    (inheritedDegree pathDegree : E → Nat)
    (path : pathDegree relative = 2)
    (derivative : ∀ x, inheritedDegree x = pathDegree x)
    : inheritedDegree relative = 2 := (derivative relative).trans path

/-- ST Suppl. 55.7. A prior rule for the child of an affine (reply 2). -/
theorem a_withdrawn_historical_public_honesty_rule_does_not_supply_an_inherent_first_kind_affinity
    (E : Type)
    (childOfLaterUnion : E)
    (earlierBar currentBar inherentFirstKind : E → Prop)
    (olderLaw : earlierBar childOfLaterUnion)
    (newerLaw : ¬ currentBar childOfLaterUnion)
    (persistenceIfIntrinsic : ∀ x, inherentFirstKind x → currentBar x)
    : earlierBar childOfLaterUnion ∧ ¬ inherentFirstKind childOfLaterUnion := ⟨olderLaw, fun h => newerLaw (persistenceIfIntrinsic childOfLaterUnion h)⟩

end Aquinas.Supplement
