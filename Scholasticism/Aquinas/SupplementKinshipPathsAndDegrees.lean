import Scholasticism.Aquinas.SupplementOrdersAndPriorMarriage

namespace Aquinas.Supplement

/-- ST Suppl. 54.1. The remote ancestor counterexample (objection 1). -/
theorem an_unrestricted_ancestry_witness_would_make_every_pair_kin_under_the_objections_adamic_descent_premise
    (E : Type)
    (adam : E)
    (descends : E → E → Prop)
    (commonOrigin : ∀ p, descends p adam)
    : ∀ p q, ∃ ancestor, descends p ancestor ∧ descends q ancestor := fun p q => ⟨adam, commonOrigin p, commonOrigin q⟩

/-- ST Suppl. 54.1. The inadequacy of species membership alone (objection 2). -/
theorem species_identity_and_numerical_distinction_are_equally_present_in_a_kin_pair_and_an_unrelated_pair
    (E F : Type)
    (sibling stranger subject : E)
    (species : E → F)
    (kin : E → E → Prop)
    (sameSpecies : species sibling = species subject ∧ species stranger = species subject)
    (relationships : kin subject sibling ∧ ¬ kin subject stranger)
    : species sibling = species stranger ∧ ¬ (∀ x, species x = species subject → kin subject x) := ⟨sameSpecies.1.trans sameSpecies.2.symm, fun h => relationships.2 (h stranger sameSpecies.2)⟩

/-- ST Suppl. 54.1. The source of nutritive matter (objection 3). -/
theorem a_material_origin_criterion_would_attach_the_bond_to_the_material_source_under_the_objectors_theory_of_generation
    (E : Type)
    (food eater contribution : E)
    (materialFrom generates : E → E → Prop)
    (inheritedBond : E → E → Prop)
    (substrate : materialFrom contribution food)
    (agent : generates eater contribution)
    (deniedLink : ¬ inheritedBond contribution food)
    : generates eater contribution ∧ ¬ (∀ x y, materialFrom x y → inheritedBond x y) := ⟨agent, fun h => deniedLink (h contribution food substrate)⟩

/-- ST Suppl. 54.1. Laban’s language in Genesis 29 (objection 4). -/
theorem the_naming_proposal_depends_on_treating_the_word_chosen_in_a_scriptural_description_as_the_proper_name_of_a_relation
    (E : Type)
    (flesh : E)
    (usedByLaban preferredTerm : E → Prop)
    (genesis : usedByLaban flesh)
    (lexicalRule : ∀ x, usedByLaban x → preferredTerm x)
    : preferredTerm flesh := lexicalRule flesh genesis

/-- ST Suppl. 54.1. The same mode of generation (objection 5). -/
theorem extending_the_animals_case_to_human_kinship_requires_generation_alone_to_determine_the_kind_of_bond
    (E : Type)
    (human animal : E)
    (bodilyGeneration friendshipBond : E → Prop)
    (commonMeans : bodilyGeneration human ∧ bodilyGeneration animal)
    (animalCase : ¬ friendshipBond animal)
    (invariance : ∀ x y, bodilyGeneration x → bodilyGeneration y → friendshipBond x → friendshipBond y)
    : ¬ friendshipBond human := fun h => animalCase (invariance human animal commonMeans.1 commonMeans.2 h)

def retainedIndividualInfluence (initial depth : Nat) : Nat := initial - depth

theorem a_finite_decreasing_measure_can_distinguish_proximate_and_remote_common_ancestors
    (initial near far : Nat) (closer : near < initial) (remote : initial ≤ far) :
    0 < retainedIndividualInfluence initial near ∧ retainedIndividualInfluence initial far = 0 := by
  unfold retainedIndividualInfluence
  omega

/-- ST Suppl. 54.1. Resemblance to a remoter ancestor (reply 2). -/
theorem a_shared_individual_trait_can_relationally_distinguish_kin_even_among_members_of_one_species
    (E F : Type)
    (child grandfather stranger : E)
    (trait : E → F)
    (resemblance : trait child = trait grandfather)
    (difference : trait stranger ≠ trait grandfather)
    : trait child ≠ trait stranger := fun h => difference (h.symm.trans resemblance)

/-- ST Suppl. 54.1. Charcoal, wood and fire (reply 3). -/
theorem formal_assimilation_can_reverse_the_material_provenance_comparison
    (E F : Type)
    (coal wood fire : E)
    (presentForm matterOrigin : E → F)
    (form : presentForm coal = presentForm fire)
    (origin : matterOrigin coal = matterOrigin wood)
    (divergent : presentForm coal ≠ presentForm wood)
    : presentForm coal = presentForm fire ∧ matterOrigin coal = matterOrigin wood ∧ ¬ (∀ x y, matterOrigin x = matterOrigin y → presentForm x = presentForm y) := ⟨form, origin, fun h => divergent (h coal wood origin)⟩

/-- ST Suppl. 54.1. An explanation of two expressions (reply 4). -/
theorem a_name_taken_from_the_proximate_material_can_coexist_with_the_scriptural_description_of_what_that_material_can_become
    (E : Type)
    (blood flesh : E)
    (proximateMaterial potentialProduct : E → Prop)
    (fittingName scripturalDescription : E → Prop)
    (authorPhysiology : proximateMaterial blood ∧ potentialProduct flesh)
    (technical : ∀ x, proximateMaterial x → fittingName x)
    (figurative : ∀ x, potentialProduct x → scripturalDescription x)
    : fittingName blood ∧ scripturalDescription flesh := ⟨technical blood authorPhysiology.1, figurative flesh authorPhysiology.2⟩

/-- ST Suppl. 54.1. The rejected theory and a social bond (reply 5). -/
theorem a_permanently_shared_original_substance_cannot_alone_explain_a_kinship_relation_that_sometimes_ceases_to_count
    (E : Type)
    (remote : E)
    (sharesFirstOrigin countsAsCloseKin : E → Prop)
    (originalSubstanceTheory : sharesFirstOrigin remote)
    (remoteness : ¬ countsAsCloseKin remote)
    : ¬ (∀ x, sharesFirstOrigin x → countsAsCloseKin x) := fun h => remoteness (h remote originalSubstanceTheory)

/-- ST Suppl. 54.2. Relation and ordered collection (objection 1). -/
theorem identifying_every_kinship_relation_with_a_line_would_make_distinguishing_the_two_concepts_impossible
    (E : Type)
    (line kinship : E)
    (distinguishes : E → E → Prop)
    (identity : line = kinship)
    (irreflexive : ∀ x, ¬ distinguishes x x)
    : ¬ distinguishes kinship line := fun h => irreflexive kinship (identity ▸ h)

/-- ST Suppl. 54.2. Two uses of descent (objection 2). -/
theorem a_direction_in_the_definition_common_to_every_line_cannot_serve_as_the_distinguishing_orientation_of_one_line
    (E : Type)
    (collateral : E)
    (involvesDescent descendsFromSubject : E → Prop)
    (commonDescent : involvesDescent collateral)
    (noDirectDescent : ¬ descendsFromSubject collateral)
    : ¬ (∀ x, involvesDescent x → descendsFromSubject x) := fun h => noDirectDescent (h collateral commonDescent)

/-- ST Suppl. 54.2. A geometrical use of the word line (objection 3). -/
theorem two_terminating_points_entail_a_single_degree_only_if_every_line_is_a_single_step
    (E : Type)
    (line : E)
    (hasTwoEndpoints : E → Prop)
    (degree : E → Nat)
    (endpoints : hasTwoEndpoints line)
    (proposedRule : ∀ x, hasTwoEndpoints x → degree x = 1)
    : degree line = 1 := proposedRule line endpoints

/-- ST Suppl. 54.2. Distance within a relation (objection 4). -/
theorem a_degree_would_exclude_kinship_if_every_positive_distance_were_opposed_to_proximity
    (E : Type)
    (pair : E)
    (degree : E → Nat)
    (closeKin : E → Prop)
    (distance : 0 < degree pair)
    (opposition : ∀ x, 0 < degree x → ¬ closeKin x)
    : ¬ closeKin pair := opposition pair distance

/-- ST Suppl. 54.2. A distinction suggested by the decretal (objection 5). -/
theorem a_shared_degree_cannot_measure_every_respect_of_closeness_when_the_intensities_differ
    (E : Type)
    (greatUncle descendant : E)
    (degree intensity : E → Nat)
    (equalDegree : degree greatUncle = degree descendant)
    (differentCloseness : intensity greatUncle ≠ intensity descendant)
    : ¬ (∀ x y, degree x = degree y → intensity x = intensity y) := fun h => differentCloseness (h greatUncle descendant equalDegree)

/-- ST Suppl. 54.2. A father and a paternal uncle (objection 6). -/
theorem the_objectors_argument_from_an_added_person_compares_branches_from_the_root
    (E : Type)
    (father uncle : E)
    (distanceFromRoot : E → Nat)
    (siblings : distanceFromRoot father = 1 ∧ distanceFromRoot uncle = 1)
    : distanceFromRoot father = distanceFromRoot uncle := siblings.1.trans siblings.2.symm

/-- ST Suppl. 54.2. Branches of unequal length (objection 7). -/
theorem different_distances_to_a_root_do_not_have_the_symmetry_one_expects_of_a_mutual_degree
    (E : Type)
    (left right : E)
    (fromRoot : E → Nat)
    (branches : fromRoot left = 3 ∧ fromRoot right = 4)
    : fromRoot left ≠ fromRoot right := by omega

inductive GenealogicalPath where
  | up (intermediate : Nat)
  | down (intermediate : Nat)
  | collateral (leftIntermediate rightIntermediate : Nat)

def GenealogicalPath.reverse : GenealogicalPath → GenealogicalPath
  | .up n => .down n
  | .down n => .up n
  | .collateral l r => .collateral r l

def GenealogicalPath.civilDegree : GenealogicalPath → Nat
  | .up n | .down n => n + 1
  | .collateral l r => (l + 1) + (r + 1)

def GenealogicalPath.canonicalDegree : GenealogicalPath → Nat
  | .up n | .down n => n + 1
  | .collateral l r => max (l + 1) (r + 1)

theorem degrees_of_direct_and_collateral_paths_follow_the_civil_sum_and_the_canonical_longer_branch :
    (∀ p : GenealogicalPath, p.reverse.civilDegree = p.civilDegree ∧
      p.reverse.canonicalDegree = p.canonicalDegree) ∧
    (GenealogicalPath.collateral 0 0).civilDegree = 2 ∧
    (GenealogicalPath.collateral 0 0).canonicalDegree = 1 ∧
    (GenealogicalPath.collateral 1 1).civilDegree = 4 ∧
    (GenealogicalPath.collateral 1 1).canonicalDegree = 2 ∧
    (GenealogicalPath.collateral 0 1).canonicalDegree = 2 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  intro p
  cases p <;> simp [GenealogicalPath.reverse, GenealogicalPath.civilDegree,
    GenealogicalPath.canonicalDegree, Nat.add_comm, Nat.max_comm]

/-- ST Suppl. 54.2. A relation and the persons ordered by it (reply 1). -/
theorem the_same_kinship_relation_can_be_instantiated_in_two_oppositely_ordered_lists
    (E : Type)
    (parent child : E)
    (kin : E → E → Prop)
    (relation : kin parent child)
    (distinct : parent ≠ child)
    (symmetry : ∀ x y, kin x y → kin y x)
    : kin parent child ∧ kin child parent ∧ parent ≠ child := ⟨relation, symmetry parent child relation, distinct⟩

/-- ST Suppl. 54.2. The direction from a specified person (reply 2). -/
theorem collateral_descent_from_a_root_does_not_make_either_relative_a_descendant_of_the_other
    (E : Type)
    (root left right : E)
    (descendedFrom : E → E → Prop)
    (collateral : descendedFrom left root ∧ descendedFrom right root)
    (distinctBranches : ¬ descendedFrom left right ∧ ¬ descendedFrom right left)
    : (∃ r, descendedFrom left r ∧ descendedFrom right r) ∧ ¬ (descendedFrom left right ∨ descendedFrom right left) := ⟨⟨root, collateral⟩, fun h => h.elim distinctBranches.1 distinctBranches.2⟩

/-- ST Suppl. 54.2. Degrees inside one line (reply 3). -/
theorem an_ordered_series_can_contain_a_positive_number_of_steps_between_its_endpoints_exceeding_one
    (n : Nat)
    (atLeastOneIntermediate : 0 < n)
    : 1 < n + 1 := by omega

/-- ST Suppl. 54.2. The distance consistent with proximity (reply 4). -/
theorem a_positive_distance_within_a_finite_limit_is_neither_identity_nor_excessive_remoteness
    (distance limit : Nat)
    (distinctPersons : 0 < distance)
    (nearEnough : distance ≤ limit)
    : distance ≠ 0 ∧ ¬ limit < distance := ⟨Nat.ne_of_gt distinctPersons, Nat.not_lt_of_ge nearEnough⟩

/-- ST Suppl. 54.2. Closeness of source and length of path (reply 5). -/
theorem coincidence_of_canonical_degrees_does_not_make_the_father_and_brother_identical_in_the_texts_intensive_order
    (E : Type)
    (father brother : E)
    (intensity : E → Nat)
    (closerPrinciple : intensity brother < intensity father)
    : intensity father ≠ intensity brother := Nat.ne_of_gt closerPrinciple

theorem a_father_and_an_uncle_are_equally_far_from_their_father_but_occupy_different_degrees_from_the_child :
    (GenealogicalPath.up 0).canonicalDegree = 1 ∧
    (GenealogicalPath.collateral 1 0).canonicalDegree = 2 ∧
    (GenealogicalPath.up 0).canonicalDegree < (GenealogicalPath.collateral 1 0).canonicalDegree := by decide

theorem the_longer_branch_determines_a_mutual_degree_that_bounds_either_unequal_distance_to_the_root
    (l r : Nat) :
    l + 1 ≤ (GenealogicalPath.collateral l r).canonicalDegree ∧
    r + 1 ≤ (GenealogicalPath.collateral l r).canonicalDegree ∧
    (GenealogicalPath.collateral l r).canonicalDegree = (GenealogicalPath.collateral r l).canonicalDegree :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, Nat.max_comm _ _⟩

end Aquinas.Supplement
