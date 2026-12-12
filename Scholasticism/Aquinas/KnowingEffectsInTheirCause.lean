import Scholasticism.Aquinas.TheMeasureOfSelfKnowledgeAndItsAct

namespace Aquinas.Prima

/-- ST I. 14.5, arg. 1 Outside the divine mind. -/
theorem the_objection_moves_from_no_exterior_exemplar_to_no_exterior_object
    (Person : Type)
    (god creature : Person)
    (knows outside : Person → Person → Prop)
    (other : outside creature god)
    (unrestricted : ∀ x, outside x god → ¬ knows god x)
    : ¬ knows god creature := unrestricted _ other

/-- ST I. 14.5, arg. 2 Does the known perfect the knower?. -/
theorem the_objection_requires_the_exterior_object_itself_to_confer_a_superior_perfection
    (Person : Type)
    (god creature : Person)
    (knows perfects nobler : Person → Person → Prop)
    (first : ∀ x y, knows x y → perfects y x)
    (superiority : ∀ y, perfects y god → nobler y god)
    (highest : ¬ nobler creature god)
    : ¬ knows god creature := fun h => highest (superiority _ (first _ _ h))

/-- ST I. 14.5, arg. 3 What specifies an intellectual act?. -/
theorem specification_by_every_known_object_would_make_divine_being_depend_on_a_creature
    (Kind : Type)
    (god act creature : Kind)
    (knownBy specifies : Kind → Kind → Prop)
    (identity : act = god)
    (rule : ∀ x, knownBy x act → specifies x act)
    (independence : ¬ specifies creature god)
    : ¬ knownBy creature act := fun h => independence (identity ▸ rule _ h)

/-- ST I. 14.5, s. c. Creatures exposed to divine sight. -/
theorem the_visibility_of_every_creature_in_hebrews_includes_things_other_than_god
    (Kind : Type)
    (god creature : Kind)
    (created openToSight : Kind → Prop)
    (caseCreature : created creature ∧ creature ≠ god)
    (scripture : ∀ x, created x → openToSight x)
    : ∃ x, x ≠ god ∧ openToSight x := ⟨creature,caseCreature.2,scripture _ caseCreature.1⟩

/-- ST I. 14.5, co. The range of a perfectly known power. -/
theorem perfect_knowledge_of_the_first_agents_power_reaches_a_distinct_effect_in_its_cause
    (Person : Type)
    (god creature : Person)
    (perfectlyKnown powerKnown : Person → Prop)
    (effectOf knownIn : Person → Person → Prop)
    (self : perfectlyKnown god)
    (power : ∀ x, perfectlyKnown x → powerKnown x)
    (rangeRule : ∀ x y, powerKnown x → effectOf y x → knownIn y x)
    (exampleEffect : effectOf creature god ∧ creature ≠ god)
    : ∃ x, x ≠ god ∧ knownIn x god := by
  have all := knowledge_of_power_includes_its_effects Person god perfectlyKnown powerKnown effectOf knownIn self power rangeRule
  exact ⟨creature,exampleEffect.2,all _ exampleEffect.1⟩

/-- ST I. 14.5, co. The eye, the whole and the mirror. -/
theorem knowing_a_part_in_a_whole_and_a_person_in_a_mirror_distinguishes_what_is_seen_from_that_through_which_it_is_seen
    (Kind : Type)
    (person mirror : Kind)
    (seenThrough : Kind → Kind → Prop)
    (givenIn : Kind → Kind → Prop)
    (reflected : givenIn person mirror)
    (medium : ∀ x m, givenIn x m → seenThrough x m)
    (distinct : person ≠ mirror)
    : ∃ x m, seenThrough x m ∧ x ≠ m := ⟨person,mirror,medium _ _ reflected,distinct⟩

/-- ST I. 14.5, ad 1 The scope of looking outside. -/
theorem an_external_effect_known_by_an_internal_exemplar_is_consistent_with_augustines_denial
    (Person Kind : Type)
    (god creature : Person)
    (reasonFor : Person → Kind)
    (exemplarIn knownBy : Kind → Person → Prop)
    (externalThing : creature ≠ god)
    (internalExemplar : exemplarIn (reasonFor creature) god)
    (useExemplar : ∀ x, exemplarIn (reasonFor x) god → knownBy (reasonFor x) god)
    : creature ≠ god ∧ knownBy (reasonFor creature) god ∧ exemplarIn (reasonFor creature) god := ⟨externalThing,useExemplar _ internalExemplar,internalExemplar⟩

/-- ST I. 14.5, ad 2 The stone and its intelligible form. -/
theorem knowing_a_stone_through_a_species_does_not_put_the_stone_itself_in_the_soul
    (Kind : Type)
    (stone : Kind)
    (speciesInMind materialThingInMind known : Kind → Prop)
    (species : speciesInMind stone)
    (material : ¬ materialThingInMind stone)
    (intelligibility : ∀ x, speciesInMind x → known x)
    : known stone ∧ ¬ (∀ x, known x → materialThingInMind x) := ⟨intelligibility _ species,fun h => material (h _ (intelligibility _ species))⟩

/-- ST I. 14.5, ad 3 The specifier of an act. -/
theorem the_principal_intelligible_form_specifies_an_act_which_also_reaches_other_objects
    (Kind : Type)
    (act essence creature : Kind)
    (principalOf : Kind → Kind)
    (specifies seenInAct : Kind → Kind → Prop)
    (primary : principalOf act = essence)
    (rule : ∀ f, specifies f act ↔ f = principalOf act)
    (distinct : creature ≠ essence)
    (secondary : seenInAct creature act)
    : specifies essence act ∧ seenInAct creature act ∧ ¬ specifies creature act := ⟨(rule _).2 primary.symm,secondary,fun h => distinct (((rule _).1 h).trans primary)⟩

/-- ST I. 14.6, arg. 1 A cause common to many effects. -/
theorem the_objection_from_a_universal_cause_assumes_it_explains_only_what_effects_share
    (Kind : Type)
    (cause : Kind)
    (universalCause onlyCommonGround groundsDifferences : Kind → Prop)
    (universal : universalCause cause)
    (restriction : ∀ x, universalCause x → onlyCommonGround x)
    (limit : ∀ x, onlyCommonGround x → ¬ groundsDifferences x)
    : ¬ groundsDifferences cause := limit _ (restriction _ universal)

/-- ST I. 14.6, arg. 2 Distance and the direction of knowledge. -/
theorem symmetric_distance_yields_symmetric_epistemic_failure_only_on_an_added_reciprocity_rule
    (Kind : Type)
    (god creature : Kind)
    (distance : Kind → Kind → Nat)
    (discloses : Kind → Kind → Prop)
    (symmetry : distance god creature = distance creature god)
    (insufficiency : ¬ discloses creature god)
    (bridge : ∀ x y, distance x y = distance y x → ¬ discloses y x → ¬ discloses x y)
    : ¬ discloses god creature := bridge _ _ symmetry insufficiency

/-- ST I. 14.6, arg. 3 A distinct account for each object. -/
theorem the_third_objection_requires_a_single_ratio_to_be_adequate_in_exactly_one_way
    (Person Kind : Type)
    (first second : Person)
    (onePattern : Kind)
    (fitsPattern : Kind → Person → Prop)
    (distinct : first ≠ second)
    (oneToOne : ∀ f x y, fitsPattern f x → fitsPattern f y → x = y)
    : ¬ (fitsPattern onePattern first ∧ fitsPattern onePattern second) := fun h => distinct (oneToOne _ _ _ h.1 h.2)

/-- ST I. 14.6, s. c. Discerning the heart in Hebrews. -/
theorem discerning_thoughts_and_intentions_goes_beyond_a_common_classification_of_inner_acts
    (Kind : Type)
    (thought intention : Kind)
    (discerns : Kind → Kind → Prop)
    (indiscriminate : Prop)
    (different : thought ≠ intention)
    (witness : discerns thought intention)
    (commonOnly : ∀ x y, indiscriminate → x ≠ y → ¬ discerns x y)
    : ¬ indiscriminate := fun h => commonOnly _ _ h different witness

/-- ST I. 14.6, co. Where the analogies of a center and a light fail. -/
theorem a_common_center_does_not_by_itself_determine_the_directions_of_its_lines
    (Person Kind : Type)
    (east north : Person)
    (center direction : Person → Kind)
    (common : center east = center north)
    (different : direction east ≠ direction north)
    : ¬ (∃ f : Kind → Kind, (∀ x, direction x = f (center x))) := fun ⟨f,h⟩ => different ((h _).trans ((congrArg f common).trans (h _).symm))

/-- ST I. 14.6, co. How life and intellect differentiate effects. -/
theorem a_cause_containing_differentiating_perfections_can_be_known_as_ground_of_distinct_creatures
    (Person Kind : Type)
    (first second : Person)
    (creature : Person → Prop)
    (mode : Person → Kind)
    (attainable knownMode : Kind → Prop)
    (knownDistinctly : Person → Prop)
    (participation : ∀ x, creature x → attainable (mode x))
    (sourceKnowledge : ∀ m, attainable m → knownMode m)
    (properGround : ∀ x, knownMode (mode x) → knownDistinctly x)
    (examples : creature first ∧ creature second)
    (diversity : mode first ≠ mode second)
    : knownDistinctly first ∧ knownDistinctly second ∧ mode first ≠ mode second := by
  have h := proper_knowledge_of_particular_modes Person Kind creature mode attainable knownMode knownDistinctly participation sourceKnowledge properGround
  exact ⟨h _ examples.1,h _ examples.2,diversity⟩

/-- ST I. 14.6, co. The perfect number six. -/
theorem six_has_exactly_three_positive_proper_divisors_and_is_their_sum
    (d : Nat)
    (positive : 0 < d)
    (proper : d < 6)
    : (6 % d = 0 ↔ d = 1 ∨ d = 2 ∨ d = 3) ∧ (1 + 2 + 3 : Nat) = 6 := by
  have cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases cases with h | h | h | h | h <;> subst d <;> decide

/-- ST I. 14.6, ad 1 The scope of as it is in the knower. -/
theorem knowing_a_stone_as_naturally_existing_differs_from_knowing_only_its_mental_existence
    (Kind : Type)
    (stone : Kind)
    (hasForm knowsIntelligiblePresence knowsNaturalThing : Kind → Prop)
    (form : hasForm stone)
    (reflection : ∀ x, hasForm x → knowsIntelligiblePresence x)
    (representation : ∀ x, hasForm x → knowsNaturalThing x)
    : knowsIntelligiblePresence stone ∧ knowsNaturalThing stone := ⟨reflection _ form,representation _ form⟩

/-- ST I. 14.6, ad 2 Unequal explanatory reach. -/
theorem the_one_way_explanatory_inclusion_of_an_imperfect_act_defeats_the_distance_argument
    (Kind : Type)
    (god creature : Kind)
    (containsPerfection discloses : Kind → Kind → Prop)
    (contains : containsPerfection god creature)
    (rule : ∀ x y, containsPerfection x y → discloses x y)
    (finite : ¬ discloses creature god)
    : discloses god creature ∧ ¬ (∀ x y, discloses x y → discloses y x) := ⟨rule _ _ contains,fun h => finite (h _ _ (rule _ _ contains))⟩

/-- ST I. 14.6, ad 3 Adequate copy and exceeding exemplar. -/
theorem two_ways_of_imitating_one_exemplar_can_yield_different_proper_accounts
    (Person Kind : Type)
    (first second : Person)
    (exemplar imitation : Person → Kind)
    (account : Kind → Kind)
    (sameSource : exemplar first = exemplar second)
    (marks : imitation first ≠ imitation second)
    (faithful : ∀ i j, account i = account j → i = j)
    : exemplar first = exemplar second ∧ account (imitation first) ≠ account (imitation second) := ⟨sameSource,fun h => marks (faithful _ _ h)⟩

end Aquinas.Prima
