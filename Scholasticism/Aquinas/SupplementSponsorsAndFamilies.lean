import Scholasticism.Aquinas.SupplementSacramentalKinship

namespace Aquinas.Supplement

/-- ST Suppl. 56.3. A disputed comparison with the person receiving a newborn (objection 1). -/
theorem a_sponsor_looks_like_a_bystander_only_if_receiving_the_child_is_excluded_from_participation_in_spiritual_generation
    (E : Type)
    (sponsor : E)
    (cooperatesInGeneration spiritualKin : E → Prop)
    (allegation : ¬ cooperatesInGeneration sponsor)
    (criterion : ∀ x, spiritualKin x → cooperatesInGeneration x)
    : ¬ spiritualKin sponsor := fun h => allegation (criterion sponsor h)

/-- ST Suppl. 56.3. Dionysius on the sponsor’s office (objection 2). -/
theorem the_inadequacy_of_teaching_alone_would_exclude_a_sponsor_only_if_the_sponsors_office_were_exhausted_by_teaching
    (E : Type)
    (sponsor : E)
    (onlyTeaching spiritualKin : E → Prop)
    (objectorsAccount : onlyTeaching sponsor)
    (inadequacy : ∀ x, onlyTeaching x → ¬ spiritualKin x)
    : ¬ spiritualKin sponsor := inadequacy sponsor objectorsAccount

/-- ST Suppl. 56.3. An unbaptized participant (objection 3). -/
theorem the_unbaptized_counterexample_excludes_sufficiency_of_a_bare_bodily_action
    (E : Type)
    (person : E)
    (physicallyReceives canContractKinship : E → Prop)
    (proposedCase : physicallyReceives person ∧ ¬ canContractKinship person)
    : ¬ (∀ x, physicallyReceives x → canContractKinship x) := fun h => proposedCase.2 (h person proposedCase.1)

/-- ST Suppl. 56.3. The definition in the Sentences (contrary argument 1). -/
theorem the_received_definition_includes_the_sponsor_who_holds_the_recipient_for_a_relevant_sacrament
    (E : Type)
    (sponsor child : E)
    (holdsForRite spiritualKin : E → E → Prop)
    (fact : holdsForRite sponsor child)
    (citedDefinition : ∀ x y, holdsForRite x y → spiritualKin x y)
    : spiritualKin sponsor child := citedDefinition sponsor child fact

/-- ST Suppl. 56.3. The sponsor offers and receives on behalf of the Church (reply 1). -/
theorem the_minister_and_sponsor_can_contribute_under_different_representative_roles_to_one_recipient
    (E : Type)
    (minister sponsor child : E)
    (representsDivineMinister representsChurch : E → Prop)
    (related : E → E → Prop)
    (ministerRole : representsDivineMinister minister)
    (sponsorRole : representsChurch sponsor)
    (first : ∀ x, representsDivineMinister x → related x child)
    (second : ∀ x, representsChurch x → related x child)
    : related minister child ∧ related sponsor child := ⟨first minister ministerRole, second sponsor sponsorRole⟩

/-- ST Suppl. 56.3. What explains the sponsor’s kinship (reply 2). -/
theorem generation_as_a_ground_distinguishes_the_sponsors_case_from_instruction_by_itself
    (E : Type)
    (sponsor teacher : E)
    (instructs cooperatesInGeneration spiritualKin : E → Prop)
    (persons : instructs teacher ∧ ¬ cooperatesInGeneration teacher)
    (sponsorCase : instructs sponsor ∧ cooperatesInGeneration sponsor)
    (strictGround : ∀ x, spiritualKin x ↔ cooperatesInGeneration x)
    : spiritualKin sponsor ∧ ¬ spiritualKin teacher := ⟨(strictGround sponsor).mpr sponsorCase.2, fun h => persons.2 ((strictGround teacher).mp h)⟩

/-- ST Suppl. 56.3. Ministerial agency, membership and sponsorship (reply 3). -/
theorem permission_to_baptize_in_the_relevant_case_does_not_itself_make_the_minister_eligible_to_represent_the_church_as_sponsor
    (E : Type)
    (unbaptized : E)
    (mayBaptize churchMember maySponsor canAcquireKinship : E → Prop)
    (roleAsMinister : mayBaptize unbaptized)
    (noMembership : ¬ churchMember unbaptized)
    (sponsorship : ∀ x, maySponsor x → churchMember x)
    (spiritualLife : ∀ x, canAcquireKinship x → churchMember x)
    : mayBaptize unbaptized ∧ ¬ maySponsor unbaptized ∧ ¬ canAcquireKinship unbaptized := ⟨roleAsMinister, fun h => noMembership (sponsorship unbaptized h), fun h => noMembership (spiritualLife unbaptized h)⟩

/-- ST Suppl. 56.4. A proposed barrier between genera (objection 1). -/
theorem different_kinds_of_union_prevent_transmission_only_on_the_assumption_that_every_cause_shares_its_effects_genus
    (E : Type)
    (bodilyUnion spiritualTie : E)
    (genus : E → Nat)
    (causes : E → E → Prop)
    (different : genus bodilyUnion ≠ genus spiritualTie)
    (sameKindCause : ∀ x y, causes x y → genus x = genus y)
    : ¬ causes bodilyUnion spiritualTie := fun h => different (sameKindCause bodilyUnion spiritualTie h)

/-- ST Suppl. 56.4. Two sponsors and one couple (objection 2). -/
theorem two_sponsors_sharing_one_rite_provide_a_counterexample_only_to_an_unrestricted_measure_of_closeness
    (E : Type)
    (cosponsors spouses : E)
    (jointParticipation : E → Nat)
    (derivedRelationship : E → Prop)
    (ranking : jointParticipation spouses < jointParticipation cosponsors)
    (noAutomaticTie : ¬ derivedRelationship cosponsors)
    (monotone : ∀ x y, jointParticipation x < jointParticipation y → derivedRelationship x → derivedRelationship y)
    : ¬ derivedRelationship spouses := fun h => noAutomaticTie (monotone spouses cosponsors ranking h)

/-- ST Suppl. 56.4. Only one spouse converts (objection 3). -/
theorem an_unbaptized_spouse_is_a_counterexample_to_automatic_transmission_without_a_capacity_condition
    (E : Type)
    (wife : E)
    (marriedToSponsor receivesTie : E → Prop)
    (caseAtIssue : marriedToSponsor wife ∧ ¬ receivesTie wife)
    : ¬ (∀ x, marriedToSponsor x → receivesTie x) := fun h => caseAtIssue.2 (h wife caseAtIssue.1)

/-- ST Suppl. 56.4. The same person under two descriptions (objection 4). -/
theorem exclusion_of_two_grounds_for_one_persons_spiritual_parenthood_would_prevent_joint_sponsorship
    (E : Type)
    (wife : E)
    (directlySponsors hasSpousalGround : E → Prop)
    (jointSponsor : directlySponsors wife)
    (twoGroundsExcluded : ∀ x, directlySponsors x → ¬ hasSpousalGround x)
    : ¬ hasSpousalGround wife := twoGroundsExcluded wife jointSponsor

/-- ST Suppl. 56.4. The analogy with spousal affinity (contrary argument 1). -/
theorem a_bodily_analogy_supports_spousal_transmission_only_if_the_source_treats_the_relevant_spiritual_goods_as_at_least_as_communicable
    (E : Type)
    (bodily spiritual : E)
    (canBeCommunicated : E → Prop)
    (communicability : E → Nat)
    (bodilyExample : canBeCommunicated bodily)
    (comparison : communicability bodily ≤ communicability spiritual)
    (transfer : ∀ x y, communicability x ≤ communicability y → canBeCommunicated x → canBeCommunicated y)
    : canBeCommunicated spiritual := transfer bodily spiritual comparison bodilyExample

inductive SourceOfCoparenthood where
  | thirdPartyActsForChild (wifeIsNaturalMother : Bool)
  | husbandActsAsSponsor (coupleUnited : Bool)
def spiritualTieOfWife (wifeBaptized : Bool) : SourceOfCoparenthood → Bool
  | .thirdPartyActsForChild isMother => wifeBaptized && isMother
  | .husbandActsAsSponsor coupleUnited => wifeBaptized && coupleUnited
theorem direct_parental_participation_and_transmission_after_ones_own_sponsorship_require_different_facts :
    spiritualTieOfWife true (.thirdPartyActsForChild true) = true ∧
    spiritualTieOfWife true (.thirdPartyActsForChild false) = false ∧
    spiritualTieOfWife true (.husbandActsAsSponsor true) = true ∧
    spiritualTieOfWife true (.husbandActsAsSponsor false) = false ∧
    (∀ route, spiritualTieOfWife false route = false) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro route
  cases route <;> rfl

/-- ST Suppl. 56.4. Different kinds can participate in a causal order (reply 1). -/
theorem nonidentity_of_two_things_is_consistent_with_a_causal_relation_between_them
    (E : Type)
    (first second : E)
    (kind : E → Nat)
    (causes : E → E → Prop)
    (differentKinds : kind first ≠ kind second)
    (exampleOfCausation : causes first second)
    : first ≠ second ∧ causes first second := ⟨fun h => differentKinds (congrArg kind h), exampleOfCausation⟩

/-- ST Suppl. 56.4. Coincidental combination and the spousal union (reply 2). -/
theorem one_sponsor_suffices_in_the_office_even_when_two_are_present_and_so_their_joint_presence_need_not_establish_mutual_kinship
    (E : Type)
    (first second : E)
    (sponsors : E → Prop)
    (coSponsorsAreKin : E → E → Prop)
    (both : sponsors first ∧ sponsors second)
    (noMutualTie : ¬ coSponsorsAreKin first second)
    : ¬ (∀ x y, sponsors x → sponsors y → coSponsorsAreKin x y) := fun h => noMutualTie (h first second both.1 both.2)

/-- ST Suppl. 56.4. The recipient’s qualification (reply 3). -/
theorem the_spouses_absence_of_baptism_blocks_the_derived_tie_at_the_capacity_requirement
    (E : Type)
    (spouse : E)
    (baptized acquiresDerivedTie : E → Prop)
    (lack : ¬ baptized spouse)
    (needed : ∀ x, acquiresDerivedTie x → baptized x)
    : ¬ acquiresDerivedTie spouse := fun h => lack (needed spouse h)

/-- ST Suppl. 56.4. Two grounds for the same person (reply 4). -/
theorem two_distinct_grounds_can_pick_out_one_spiritual_mother_of_the_same_child
    (E F : Type)
    (wife : E)
    (act marriage : F)
    (motherBy : F → E → Prop)
    (direct : motherBy act wife)
    (derived : motherBy marriage wife)
    (distinct : act ≠ marriage)
    : ∃ x y, x ≠ y ∧ motherBy x wife ∧ motherBy y wife := ⟨act, marriage, distinct, direct, derived⟩

/-- ST Suppl. 56.5. A new bodily generation and a spiritual relation (objection 1). -/
theorem a_transfer_to_a_child_would_require_numerical_degrees_only_if_every_new_bodily_generation_increased_the_degree_of_every_kind_of_kinship
    (E : Type)
    (child : E)
    (inheritedRelationship increasesSpiritualDegree : E → Prop)
    (noDegrees : ¬ increasesSpiritualDegree child)
    (indiscriminateTransfer : ∀ x, inheritedRelationship x → increasesSpiritualDegree x)
    : ¬ inheritedRelationship child := fun h => noDegrees (indiscriminateTransfer child h)

/-- ST Suppl. 56.5. The equal degrees of child and sibling (objection 2). -/
theorem equal_canonical_degree_between_father_and_child_and_between_siblings_does_not_force_a_common_spiritual_result_without_a_degree_only_rule
    (E : Type)
    (child brother : E)
    (degree : E → Nat)
    (receivesRelationship : E → Prop)
    (theSame : degree child = degree brother)
    (noSiblingTransfer : ¬ receivesRelationship brother)
    (degreeCriterion : ∀ x y, degree x = degree y → receivesRelationship x → receivesRelationship y)
    : ¬ receivesRelationship child := fun h => noSiblingTransfer (degreeCriterion child brother theSame h)

/-- ST Suppl. 56.5. The authority in the Sentences (contrary argument 1). -/
theorem lombards_listing_of_spiritual_and_bodily_children_of_one_parent_gives_a_case_of_spiritual_fraternity
    (E : Type)
    (parent first second : E)
    (spiritualChild bodilyChild spiritualSiblings : E → E → Prop)
    (spiritual : spiritualChild parent first)
    (bodily : bodilyChild parent second)
    (listedGround : ∀ p x y, spiritualChild p x → bodilyChild p y → spiritualSiblings x y)
    : spiritualSiblings first second := listedGround parent first second spiritual bodily

inductive SpiritualRelationPattern where
  | spiritualParenthood | coparenthood | spiritualFraternity
def endpointsOfSpiritualRelation {Person : Type} (sponsor recipient naturalParent sponsorsChild : Person) :
    SpiritualRelationPattern → Person × Person
  | .spiritualParenthood => (sponsor, recipient)
  | .coparenthood => (sponsor, naturalParent)
  | .spiritualFraternity => (recipient, sponsorsChild)
theorem spiritual_parenthood_coparenthood_and_fraternity_distinguish_three_pairs_around_one_child
    (Person : Type) (sponsor recipient naturalParent sponsorsChild : Person)
    (firstDistinct : recipient ≠ naturalParent) (secondDistinct : sponsor ≠ recipient) :
    let pair := endpointsOfSpiritualRelation sponsor recipient naturalParent sponsorsChild
    pair .spiritualParenthood ≠ pair .coparenthood ∧
    pair .coparenthood ≠ pair .spiritualFraternity ∧
    pair .spiritualParenthood ≠ pair .spiritualFraternity := by
  exact ⟨fun h => firstDistinct (congrArg Prod.snd h),
    fun h => secondDistinct (congrArg Prod.fst h), fun h => secondDistinct (congrArg Prod.fst h)⟩

/-- ST Suppl. 56.5. A change of kind and the limits of degrees (reply 1). -/
theorem different_spiritual_roles_can_arise_from_the_same_sponsors_relation_without_forming_a_numerical_ladder_of_spiritual_degrees
    (E : Type)
    (sponsor child : E)
    (actsAsSpiritualParent relatedAsSpiritualSibling : E → Prop)
    (positions : actsAsSpiritualParent sponsor ∧ relatedAsSpiritualSibling child)
    (distinction : ¬ actsAsSpiritualParent child)
    : (∃ x, relatedAsSpiritualSibling x ∧ ¬ actsAsSpiritualParent x) ∧ actsAsSpiritualParent sponsor := ⟨⟨child, positions.2, distinction⟩, positions.1⟩

/-- ST Suppl. 56.5. Two directions of connection (reply 2). -/
theorem belonging_to_a_parent_as_offspring_gives_a_direction_of_transfer_that_a_brother_as_such_does_not_share
    (E : Type)
    (child brother : E)
    (proceedsAsOffspring receivesThroughParent : E → Prop)
    (asymmetry : proceedsAsOffspring child ∧ ¬ proceedsAsOffspring brother)
    (ruleForThisRoute : ∀ x, receivesThroughParent x ↔ proceedsAsOffspring x)
    : receivesThroughParent child ∧ ¬ receivesThroughParent brother := ⟨(ruleForThisRoute child).mpr asymmetry.1, fun h => asymmetry.2 ((ruleForThisRoute brother).mp h)⟩

end Aquinas.Supplement
