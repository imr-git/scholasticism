import Scholasticism.Aquinas.PersonalPropertiesAndTheirSubsistingBearers

namespace Aquinas.Prima

/-- ST I. 40.2, arg. 1 The simplicity of the persons. -/
theorem distinction_through_oneself_excludes_a_relational_ground_only_if_the_ground_is_additional
    (Person Kind : Type)
    (father : Person)
    (paternity : Kind)
    (simple : Person → Prop)
    (distinguishes foreign : Kind → Person → Prop)
    (divine : simple father)
    (maximal : ∀ p r, simple p → ¬ foreign r p)
    (proposed : ∀ r p, distinguishes r p → foreign r p)
    : ¬ distinguishes paternity father ∧ ¬ foreign paternity father := ⟨fun h => maximal _ _ divine (proposed _ _ h),maximal _ _ divine⟩

/-- ST I. 40.2, arg. 2 White and black belong to one category. -/
theorem a_rule_that_distinguishing_forms_must_share_a_category_excludes_relational_determination_of_substance
    (Kind : Type)
    (hypostasis relation substantial relative : Kind)
    (category : Kind → Kind)
    (distinguishes : Kind → Kind → Prop)
    (subject : category hypostasis = substantial)
    (ground : category relation = relative)
    (difference : relative ≠ substantial)
    (categoryRule : ∀ x y, distinguishes x y → category x = category y)
    : ¬ distinguishes relation hypostasis := fun h => difference (ground.symm.trans ((categoryRule _ _ h).trans subject))

/-- ST I. 40.2, arg. 3 The priority of the absolute. -/
theorem absolute_priority_would_determine_the_first_distinction_only_if_the_ground_inherits_its_place_in_the_order
    (Kind : Type)
    (persons : Kind)
    (first absolute relative : Kind → Prop)
    (ground : Kind → Kind)
    (priority : first persons)
    (originRule : ∀ d, first d → absolute (ground d))
    (division : ∀ x, absolute x → ¬ relative x)
    : absolute (ground persons) ∧ ¬ relative (ground persons) := ⟨originRule _ priority,division _ (originRule _ priority)⟩

/-- ST I. 40.2, arg. 4 Does the definition presuppose another?. -/
theorem taking_the_other_in_a_relation_as_prior_would_exclude_that_relation_as_the_first_principle_of_distinction
    (Kind : Type)
    (paternal : Kind)
    (relational priorDifference firstGround : Kind → Prop)
    (towardOther : relational paternal)
    (proposed : ∀ r, relational r → priorDifference r)
    (ordering : ∀ r, priorDifference r → ¬ firstGround r)
    : priorDifference paternal ∧ ¬ firstGround paternal := ⟨proposed _ towardOther,ordering _ (proposed _ towardOther)⟩

/-- ST I. 40.2, s. c. Substance and relation in Boethius. -/
theorem boethiuss_division_reserves_personal_multiplicity_for_relative_predication
    (Person Kind : Type)
    (father son : Person)
    (nature mark : Person → Kind)
    (common : nature father = nature son)
    (different : mark father ≠ mark son)
    : (father ≠ son ∧ nature father = nature son) ∧ ¬ (∀ p q, nature p = nature q → mark p = mark q) := by
  have h := Lombard.personal_determination_does_not_factor_through_the_common_nature father son nature mark common different
  exact ⟨⟨h.1,common⟩,fun all => different (all _ _ common)⟩

/-- ST I. 40.2, co. The common and the distinguishing accounts. -/
theorem a_common_essence_cannot_distinguish_bearers_who_share_it_while_opposed_relations_can
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (opposed : Person → Person → Prop)
    (subsists personal : Person → Prop)
    (origin : opposed father son)
    (irreflexive : ∀ p, ¬ opposed p p)
    (one : nature father = nature son)
    (subsisting : subsists father ∧ subsists son)
    (personRule : ∀ p, subsists p → personal p)
    : (∃ p q, personal p ∧ personal q ∧ p ≠ q ∧ nature p = nature q) ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  have witness := (opposed_personal_bearers_can_be_distinguished_while_their_essence_is_numerically_one Person Kind father son nature opposed subsists personal origin irreflexive one subsisting personRule).1
  obtain ⟨p,q,pp,pq,different,same⟩ := witness
  exact ⟨⟨p,q,pp,pq,different,same⟩,fun all => different (all _ _ same)⟩

/-- ST I. 40.2, co. First argument against priority of origin alone. -/
theorem an_act_considered_as_the_path_from_an_agent_to_a_recipient_cannot_supply_both_intrinsic_distinguishers
    (Kind : Type)
    (essence relation path : Kind)
    (qualifies intrinsic : Kind → Prop)
    (exhaustive : ∀ x, qualifies x → x = essence ∨ x = relation ∨ x = path)
    (groundExists : ∃ x, qualifies x)
    (shared : ¬ qualifies essence)
    (groundRule : ∀ x, qualifies x → intrinsic x)
    (externalPath : ¬ intrinsic path)
    : qualifies relation ∧ ¬ qualifies path := by
  have no : ¬ qualifies path := fun h => externalPath (groundRule _ h)
  obtain ⟨x,q⟩ := groundExists
  rcases exhaustive _ q with r | r | r
  · exact (shared (r ▸ q)).elim
  · exact ⟨r ▸ q,no⟩
  · exact (no (r ▸ q)).elim

/-- ST I. 40.2, co. Second argument against priority of origin alone. -/
theorem active_origin_presupposes_an_agent_and_passive_birth_is_a_way_to_its_subject_before_it_constitutes_any_person
    (Kind : Type)
    (activeOrigin passiveBirth paternity : Kind)
    (alreadyRequires isWayTo constitutes : Kind → Prop)
    (activeCase : alreadyRequires activeOrigin)
    (passiveCase : isWayTo passiveBirth)
    (actRule : ∀ x, alreadyRequires x → ¬ constitutes x)
    (wayRule : ∀ x, isWayTo x → ¬ constitutes x)
    (form : constitutes paternity)
    : (¬ constitutes activeOrigin ∧ ¬ constitutes passiveBirth) ∧ paternity ≠ activeOrigin ∧ paternity ≠ passiveBirth := by
  have a := actRule _ activeCase
  have p := wayRule _ passiveCase
  exact ⟨⟨a,p⟩,fun e => a (e ▸ form),fun e => p (e ▸ form)⟩

/-- ST I. 40.2, co. What the two names contribute. -/
theorem sharing_the_same_agent_does_not_make_father_and_generator_equivalent_as_accounts_of_hypostasis
    (Kind Person : Type)
    (fatherName generator : Kind)
    (father : Person)
    (refers : Kind → Person)
    (constitutes signifiesAct : Kind → Prop)
    (person : refers fatherName = father ∧ refers generator = father)
    (form : constitutes fatherName)
    (act : signifiesAct generator)
    (prior : ∀ n, signifiesAct n → ¬ constitutes n)
    : refers fatherName = refers generator ∧ constitutes fatherName ∧ ¬ constitutes generator ∧ fatherName ≠ generator := by
  have no := prior _ act
  exact ⟨person.1.trans person.2.symm,form,no,fun e => no (e ▸ form)⟩

/-- ST I. 40.2, ad 1 What simplicity rules out. -/
theorem distinguishing_a_person_by_a_subsisting_relation_does_not_add_an_extrinsic_principle
    (Person Kind : Type)
    (father son : Person)
    (nature mark intrinsicGround : Person → Kind)
    (natureSame : nature father = nature son)
    (marks : mark father ≠ mark son)
    (intrinsic : ∀ p, intrinsicGround p = mark p)
    : (father ≠ son ∧ nature father = nature son) ∧ intrinsicGround father ≠ intrinsicGround son := by
  have h := a_personal_property_can_determine_the_person_without_factoring_through_the_common_essence Person Kind father son nature mark natureSame marks
  exact ⟨h.1,fun e => marks ((intrinsic father).symm.trans (e.trans (intrinsic son)))⟩

/-- ST I. 40.2, ad 2 Substance is what the persons share. -/
theorem the_same_substantial_being_is_consistent_with_two_opposed_relative_accounts
    (Person Kind : Type)
    (father son : Person)
    (being relation : Person → Kind)
    (one : being father = being son)
    (opposition : relation father ≠ relation son)
    : (father ≠ son ∧ being father = being son) ∧ ¬ (∀ p q, relation p ≠ relation q → being p ≠ being q) := ⟨⟨fun e => opposition (congrArg relation e),one⟩,fun r => r _ _ opposition one⟩

/-- ST I. 40.2, ad 3 Why the first distinction is the least. -/
theorem a_distinction_that_adds_no_absolute_difference_is_closer_to_unity_than_one_that_divides_the_absolute
    (Kind : Type)
    (relational substantial : Kind)
    (dividesAbsolute nearest : Kind → Prop)
    (contrast : ¬ dividesAbsolute relational ∧ dividesAbsolute substantial)
    (standard : ∀ k, nearest k ↔ ¬ dividesAbsolute k)
    : nearest relational ∧ ¬ nearest substantial ∧ relational ≠ substantial := by
  have no : ¬ nearest substantial := fun n => (standard _).1 n contrast.2
  have yes := (standard _).2 contrast.1
  exact ⟨yes,no,fun e => no (e ▸ yes)⟩

/-- ST I. 40.2, ad 4 What the definition presupposes. -/
theorem simultaneous_correlatives_carry_difference_without_the_prior_distinction_an_accidental_relation_requires
    (Person : Type)
    (father son : Person)
    (relative simultaneous earlier : Person → Person → Prop)
    (paternal : relative father son)
    (opposition : ∀ p, ¬ relative p p)
    (correlatives : simultaneous father son)
    (joint : ∀ x y, simultaneous x y → ¬ earlier y x)
    : (father ≠ son ∧ ¬ earlier son father) ∧ ¬ (∀ x y, relative x y → earlier y x) := by
  have no := joint _ _ correlatives
  exact ⟨⟨fun e => opposition _ (e ▸ paternal),no⟩,fun all => no (all _ _ paternal)⟩

end Aquinas.Prima
