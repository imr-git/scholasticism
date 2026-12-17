import Scholasticism.Aquinas.WhyOneSourceCanIntendDiverseEffects

namespace Aquinas.Prima

/-- ST I. 47.2, arg. 1 How the best maker would make equals. -/
theorem making_each_effect_maximal_in_one_measure_would_force_equality_of_the_measured_effects
    (Kind : Type)
    (first second : Kind)
    (grade : Kind → Nat)
    (maximum : Nat)
    (produced : Kind → Prop)
    (works : produced first ∧ produced second)
    (maximal : ∀ x, produced x → grade x = maximum)
    : grade first = grade second ∧ ¬ (grade first < grade second) := by
  have e := (maximal _ works.1).trans (maximal _ works.2).symm
  exact ⟨e,by rw [e]; exact Nat.lt_irrefl _⟩

/-- ST I. 47.2, arg. 2 How far equality follows from unity. -/
theorem treating_the_first_equality_that_follows_unity_as_a_rule_for_all_effects_would_rule_out_unequal_creatures
    (Kind : Type)
    (first second : Kind)
    (grade : Kind → Nat)
    (fromOne : Kind → Prop)
    (different : grade first ≠ grade second)
    (transfer : ∀ x y, fromOne x → fromOne y → grade x = grade y)
    : ¬ (fromOne first ∧ fromOne second) := fun h => different (transfer _ _ h.1 h.2)

/-- ST I. 47.2, arg. 3 Whether justice presupposes a prior claim. -/
theorem a_rule_that_every_unequal_gift_requires_an_earlier_inequality_would_require_equal_first_gifts
    (Person : Type)
    (first second : Person)
    (desert gift : Person → Nat)
    (noDifference : desert first = desert second)
    (rule : ∀ x y, gift x ≠ gift y → desert x ≠ desert y)
    : gift first = gift second ∧ ¬ (gift first < gift second) := by
  have eq : gift first = gift second := Classical.byContradiction (fun h => rule _ _ h noDifference)
  exact ⟨eq,by rw [eq]; exact Nat.lt_irrefl _⟩

/-- ST I. 47.2, s. c. Sirach on the unequal days. -/
theorem distinguishing_feast_and_ordinary_days_under_one_sun_requires_no_second_source_of_their_light
    (Person Kind : Type)
    (feast ordinary : Kind)
    (sun : Person)
    (illuminates : Person → Kind → Prop)
    (appointed : Kind → Prop)
    (light : illuminates sun feast ∧ illuminates sun ordinary)
    (calendar : appointed feast ∧ ¬ appointed ordinary)
    : (feast ≠ ordinary ∧ (∃ s, illuminates s feast ∧ illuminates s ordinary)) ∧ ¬ (∀ x y, illuminates sun x → illuminates sun y → (appointed x ↔ appointed y)) := by
  have d : feast ≠ ordinary := fun e => calendar.2 (e ▸ calendar.1)
  exact ⟨⟨d,⟨sun,light⟩⟩,fun rule => calendar.2 ((rule _ _ light.1 light.2).mp calendar.1)⟩

/-- ST I. 47.2, co. A historical explanation of unequal conditions. -/
theorem equal_initial_conditions_and_divergent_free_choices_can_produce_unequal_later_conditions_in_origens_account
    (Person Kind : Type)
    (first second : Person)
    (initial choice later : Person → Kind)
    (outcome : Kind → Kind)
    (start : initial first = initial second)
    (different : outcome (choice first) ≠ outcome (choice second))
    (assignment : ∀ p, later p = outcome (choice p))
    : (initial first = initial second ∧ later first ≠ later second) ∧ choice first ≠ choice second := by
  exact ⟨⟨start,fun e => different ((assignment first).symm.trans (e.trans (assignment second)))⟩,fun e => different (congrArg outcome e)⟩

/-- ST I. 47.2, co. The scope of the criticism in the manuscripts. -/
theorem an_explanation_of_bodily_diversity_by_desert_need_not_make_punishment_the_only_end_of_the_entire_bodily_creation
    (Kind : Type)
    (distribution whole : Kind)
    (penal goodOfAll : Kind → Prop)
    (roles : penal distribution ∧ goodOfAll whole)
    (independent : ¬ penal whole)
    : (distribution ≠ whole ∧ goodOfAll whole) ∧ ¬ (∀ x, penal distribution → goodOfAll x → penal x) := by
  have d : distribution ≠ whole := fun e => independent (e ▸ roles.1)
  exact ⟨⟨d,roles.2⟩,fun rule => independent (rule _ roles.1 roles.2)⟩

/-- ST I. 47.2, co. The counterfactual of a hundred suns. -/
theorem augustines_hundred_suns_follow_only_if_similar_prior_offenses_each_require_their_own_sun
    (countSuns : Nat → Nat)
    (initial : countSuns 0 = 0)
    (each : ∀ n, countSuns (n + 1) = countSuns n + 1)
    : countSuns 100 = 100 ∧ ¬ (∀ n, countSuns n = 1) := by
  have count (n : Nat) : countSuns n = n := by
    induction n with
    | zero => exact initial
    | succ n ih => simpa [Nat.succ_eq_add_one,ih] using each n
  exact ⟨count _,fun h => by have e := (count 100).symm.trans (h 100); omega⟩

/-- ST I. 47.2, co. Species, individuals and grades. -/
theorem representing_distinct_species_by_distinct_ordered_grades_makes_one_uniform_grade_insufficient
    (Person Kind : Type)
    (first second : Person)
    (species : Person → Kind)
    (grade : Person → Nat)
    (difference : species first ≠ species second)
    (ordering : ∀ x y, species x ≠ species y → grade x < grade y ∨ grade y < grade x)
    : grade first ≠ grade second ∧ ¬ (∃ n, ∀ x, grade x = n) := by
  have diff := formal_diversity_entails_unequal_grades Person Kind Nat first second species grade (fun x y => x < y) difference ordering Nat.lt_irrefl
  exact ⟨diff,fun ⟨n,all⟩ => diff ((all first).trans (all second).symm)⟩

/-- ST I. 47.2, co. The persistence of a kind through different members. -/
theorem successive_perishable_members_can_preserve_a_species_that_no_one_member_preserves_throughout
    (Person Kind : Type)
    (early late : Kind)
    (first : Person)
    (alive : Person → Kind → Prop)
    (ofKind : Person → Prop)
    (earlier : ofKind first ∧ alive first early)
    (death : ¬ alive first late)
    (persistence : ∃ p, ofKind p ∧ alive p late)
    : ((ofKind first ∧ alive first early) ∧ (∃ p, ofKind p ∧ p ≠ first ∧ alive p late)) ∧ ¬ (∀ t, alive first t) := by
  obtain ⟨p,k,h⟩ := persistence
  exact ⟨⟨earlier,⟨p,k,fun e => death (e ▸ h),h⟩⟩,fun all => death (all late)⟩

/-- ST I. 47.2, ad 1 Why the best part does not make the best whole by repetition. -/
theorem an_animal_with_only_eyes_would_lose_a_capacity_needed_for_its_good_as_a_whole
    (Person Kind : Type)
    (animal : Person)
    (needed : Kind)
    (partOf : Kind → Person → Prop)
    (eye otherFunction : Kind → Prop)
    (member : partOf needed animal)
    (required : otherFunction needed)
    (limitation : ∀ p, eye p → ¬ otherFunction p)
    : (∃ p, partOf p animal ∧ ¬ eye p) ∧ ¬ (∀ p, partOf p animal → eye p) := by
  have non := fun h => limitation _ h required
  exact ⟨⟨needed,member,non⟩,fun all => non (all _ member)⟩

/-- ST I. 47.2, ad 2 Absolute equality and proportion within an order. -/
theorem reciprocal_equality_in_the_son_and_father_leaves_room_for_proportionally_equal_creatures_of_unequal_grade
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (equalIn derives : Person → Person → Prop)
    (first second : Kind)
    (grade fulfillment : Kind → Nat)
    (same : nature father = nature son)
    (equality : ∀ p q, nature p = nature q → equalIn p q)
    (sonFrom : derives son father)
    (fatherNotFrom : ¬ derives father son)
    (unlike : grade first ≠ grade second)
    (proportion : fulfillment first = fulfillment second)
    : (equalIn father son ∧ equalIn son father) ∧ ((fulfillment first = fulfillment second ∧ grade first ≠ grade second) ∧ ¬ (∀ x y, fulfillment x = fulfillment y → grade x = grade y)) := by
  have reciprocal := first_disclosure_of_reciprocal_equality_in_the_son_does_not_make_the_son_the_source_of_the_fathers_perfection Person Kind father son nature equalIn derives same equality sonFrom fatherNotFrom
  exact ⟨reciprocal.1,⟨proportion,unlike⟩,fun rule => unlike (rule _ _ proportion)⟩

/-- ST I. 47.2, ad 3 Constitution and recompense. -/
theorem a_house_can_require_different_materials_for_roof_and_foundation_before_either_has_a_claim_of_merit
    (Kind : Type)
    (roof base : Kind)
    (purpose material : Kind → Kind)
    (priorMerit : Kind → Nat)
    (roles : purpose roof ≠ purpose base)
    (construction : ∀ x y, material x = material y → purpose x = purpose y)
    (before : priorMerit roof = priorMerit base)
    : (material roof ≠ material base ∧ priorMerit roof = priorMerit base) ∧ ¬ (∀ x y, material x ≠ material y → priorMerit x ≠ priorMerit y) := by
  have diff := fun e => roles (construction _ _ e)
  exact ⟨⟨diff,before⟩,fun rule => rule _ _ diff before⟩

end Aquinas.Prima
