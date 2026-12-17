import Scholasticism.Aquinas.RestFromInstitutionAndTheActivityThatSustainsTheWorld

namespace Aquinas.Prima

/-- ST I. 73.3, arg. 1 Whose good marks the day?. -/
theorem a_special_blessing_would_be_excluded_by_divine_immutability_only_if_the_good_received_had_to_be_received_by_god
    (Kind : Type)
    (day : Kind)
    (blessed divineGain divineLoss : Kind → Prop)
    (unchanged : ¬ divineGain day ∧ ¬ divineLoss day)
    (exclusive : ∀ d, blessed d → divineGain d ∨ divineLoss d)
    : ¬ blessed day ∧ (blessed day → ¬ (∀ d, blessed d → divineGain d ∨ divineLoss d)) := by
  have n := fun h => (exclusive _ h).elim unchanged.1 unchanged.2
  exact ⟨n,fun h => False.elim (n h)⟩

/-- ST I. 73.3, arg. 2 Communication of goodness. -/
theorem ranking_days_of_blessing_solely_by_new_production_would_prefer_the_days_of_initial_making
    (Kind : Type)
    (works restDay : Kind)
    (production blessing : Kind → Nat)
    (newWorks : production restDay < production works)
    (measure : ∀ x y, production x < production y → blessing x < blessing y)
    : blessing restDay < blessing works ∧ ¬ (blessing works ≤ blessing restDay) := by
  have h := measure _ _ newWorks
  exact ⟨h,Nat.not_le_of_lt h⟩

/-- ST I. 73.3, arg. 3 Good works and the concluding blessing. -/
theorem the_repeated_approval_of_each_good_work_makes_the_seventh_day_blessing_redundant_only_if_it_has_the_same_object_and_scope
    (Kind : Type)
    (approval seventh : Kind)
    (object : Kind → Nat)
    (purpose : Kind → Nat)
    (redundant : Kind → Prop)
    (scope : object approval = object seventh)
    (intent : purpose approval = purpose seventh)
    (criterion : ∀ x y, object x = object y → purpose x = purpose y → redundant y)
    : redundant seventh ∧ (¬ redundant seventh → ¬ (object approval = object seventh ∧ purpose approval = purpose seventh)) := by
  have h := criterion _ _ scope intent
  exact ⟨h,fun n e => n (criterion _ _ e.1 e.2)⟩

/-- ST I. 73.3, s. c. The grammatical subject of the three clauses. -/
theorem genesis_refers_blessing_and_sanctification_to_the_same_day_on_which_it_says_god_rested
    (Kind : Type)
    (blessedDay sacredDay restDay : Kind)
    (blessed holy rested : Kind → Prop)
    (reference : blessedDay = restDay ∧ sacredDay = restDay)
    (clauses : blessed blessedDay ∧ holy sacredDay ∧ rested restDay)
    : (blessed restDay ∧ holy restDay ∧ rested restDay) ∧ (∃ d, blessed d ∧ holy d) := by
  have h := reference.1 ▸ clauses.1
  have s := reference.2 ▸ clauses.2.1
  exact ⟨⟨h,s,clauses.2.2⟩,⟨_,h,s⟩⟩

/-- ST I. 73.3, co. From government to blessing and from rest to holiness. -/
theorem the_seventh_days_blessing_and_sanctification_have_distinct_explanatory_routes
    (Kind : Type)
    (seventh : Kind)
    (governs multiplies blessed restsInGod holy : Kind → Prop)
    (administration : governs seventh)
    (propagation : ∀ d, governs d → multiplies d)
    (benediction : ∀ d, multiplies d → blessed d)
    (dedication : restsInGod seventh)
    (sanctification : ∀ d, restsInGod d → holy d)
    : (multiplies seventh ∧ restsInGod seventh) ∧ (blessed seventh ∧ holy seventh) := by
  have h := benediction_and_sanctification_of_the_seventh_day Kind seventh governs multiplies blessed restsInGod holy administration propagation benediction dedication sanctification
  exact ⟨⟨propagation _ administration,dedication⟩,h⟩

/-- ST I. 73.3, ad 1 The gain of creatures. -/
theorem a_creaturely_increase_can_ground_a_blessing_even_when_the_creators_own_good_is_unchanged
    (Kind : Type)
    (before seventh : Kind)
    (creatureGood divineGood : Kind → Nat)
    (increase : creatureGood before < creatureGood seventh)
    (constant : divineGood before = divineGood seventh)
    : (before ≠ seventh ∧ divineGood before = divineGood seventh) ∧ ¬ (∀ x y, creatureGood x < creatureGood y → divineGood x < divineGood y) := by
  exact ⟨⟨fun e => (Nat.ne_of_lt increase) (congrArg creatureGood e),constant⟩,fun all => (Nat.ne_of_lt (all _ _ increase)) constant⟩

/-- ST I. 73.3, ad 2 An effect of goodness after first institution. -/
theorem communicated_goodness_extends_from_the_first_causes_to_the_conserved_effects_multiplied_from_them
    (Kind : Type)
    (later : Kind)
    (fromFirst preserved sharesGood newlyInstituted : Kind → Prop)
    (origins : fromFirst later ∧ preserved later)
    (goodness : ∀ x, fromFirst x → preserved x → sharesGood x)
    (cessation : ¬ newlyInstituted later)
    : (sharesGood later ∧ ¬ newlyInstituted later) ∧ ¬ (∀ x, sharesGood x → newlyInstituted x) := by
  have h := goodness _ origins.1 origins.2
  exact ⟨⟨h,cessation⟩,fun all => cessation (all _ h)⟩

/-- ST I. 73.3, ad 3 Approval of institution and blessing of propagation. -/
theorem the_goodness_of_an_initial_nature_and_the_blessing_of_its_subsequent_propagation_can_have_distinct_objects
    (Kind Person : Type)
    (parent child : Person)
    (species : Person → Kind)
    (begins : Person → Nat)
    (shared : species parent = species child)
    (later : begins parent < begins child)
    : (parent ≠ child ∧ species parent = species child) ∧ ¬ (∀ x y, species x = species y → begins x = begins y) := by
  have n := Nat.ne_of_lt later
  exact ⟨⟨fun e => n (congrArg begins e),shared⟩,fun all => n (all _ _ shared)⟩

end Aquinas.Prima
