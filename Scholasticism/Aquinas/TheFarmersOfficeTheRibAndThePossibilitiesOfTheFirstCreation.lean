import Scholasticism.Aquinas.TheRibTheLoavesAndTheMeasureOfAnIncrease

namespace Aquinas.Prima

/-- ST I. 92.4, arg. 1 The qualification on a same-species cause. -/
theorem sharing_a_species_with_the_source_of_ones_bodily_material_does_not_establish_natural_generation_by_that_source
    (Person SortTag : Type)
    (adam eve : Person)
    (species : Person → SortTag)
    (materialFrom naturalChild : Person → Person → Prop)
    (human : species eve = species adam)
    (origin : materialFrom eve adam)
    (extraordinary : ¬ naturalChild eve adam)
    : (∃ x y, species x = species y ∧ materialFrom x y) ∧ ¬ (∀ x y, species x = species y → materialFrom x y → naturalChild x y) := by
  exact ⟨⟨eve,adam,human,origin⟩,fun rule => extraordinary (rule _ _ human origin)⟩

/-- ST I. 92.4, arg. 2 The application of Augustine on bodily administration. -/
theorem administering_a_material_object_and_producing_its_substantial_nature_distinguish_two_acts_on_the_same_object
    (Act Material : Type)
    (assistance forming : Act)
    (rib : Material)
    (handles : Act → Material → Prop)
    (givesNature : Act → Prop)
    (agency : handles assistance rib ∧ handles forming rib)
    (different : ¬ givesNature assistance ∧ givesNature forming)
    : assistance ≠ forming ∧ ¬ (∀ a m, handles a m → givesNature a) := by
  exact ⟨fun eq => different.1 (eq.symm ▸ different.2),fun rule => different.1 (rule _ _ agency.1)⟩

/-- ST I. 92.4, arg. 3 The force assigned to a causal principle. -/
theorem preexisting_as_a_capacity_need_not_mean_being_determined_by_a_created_active_cause
    (Course : Type)
    (actual alternative : Course)
    (initial fromRib : Course → Prop)
    (effect : initial actual ∧ fromRib actual)
    (other : initial alternative ∧ ¬ fromRib alternative)
    : (∃ h, initial h ∧ fromRib h) ∧ ¬ (∀ h, initial h → fromRib h) := by
  exact ⟨⟨actual,effect⟩,fun all => other.2 (all _ other.1)⟩

/-- ST I. 92.4, s. c. Augustine’s distinction between worker and creator. -/
theorem the_maker_on_whom_a_created_nature_subsists_is_distinct_from_the_farmer_or_angel_who_uses_existing_material
    (Agent Essence : Type)
    (god minister : Agent)
    (woman other : Essence)
    (depends : Essence → Agent → Prop)
    (makesLiving : Agent → Essence → Prop)
    (sustains : ∀ n, depends n god)
    (limit : ¬ depends other minister)
    (form : ∀ a, makesLiving a woman → (∀ n, depends n a))
    (work : makesLiving god woman)
    : (makesLiving god woman ∧ ¬ makesLiving minister woman) ∧ god ≠ minister := by
  exact ⟨⟨work,fun own => limit (form _ own _)⟩,fun eq => limit (eq ▸ sustains other)⟩

/-- ST I. 92.4, co. One rule for the two formations. -/
theorem the_materials_of_adam_and_eve_exclude_the_ordinary_mode_of_generation_on_the_same_principle
    (Matter Agent : Type)
    (clay rib : Matter)
    (god : Agent)
    (suitable ordinary extraordinary : Matter → Prop)
    (producedBy : Matter → Agent → Prop)
    (materials : ¬ suitable clay ∧ ¬ suitable rib)
    (regular : ∀ m, ordinary m → suitable m)
    (alternatives : (ordinary clay ∨ extraordinary clay) ∧ (ordinary rib ∨ extraordinary rib))
    (author : ∀ m x, extraordinary m → producedBy m x → x = god)
    : (extraordinary clay ∧ extraordinary rib) ∧ (∀ x, producedBy clay x → x = god) ∧ (∀ x, producedBy rib x → x = god) := by
  have c := formation_from_a_rib_exceeds_the_assumed_mode_of_generation Matter clay suitable ordinary extraordinary materials.1 regular alternatives.1
  have r := formation_from_a_rib_exceeds_the_assumed_mode_of_generation Matter rib suitable ordinary extraordinary materials.2 regular alternatives.2
  exact ⟨⟨c,r⟩,fun x h => author _ _ c h,fun x h => author _ _ r h⟩

/-- ST I. 92.4, ad 1 How the rule is restored. -/
theorem a_regular_rule_about_same_species_generation_does_not_classify_a_case_with_only_the_same_species_material
    (Event : Type)
    (firstUnion : Event)
    (naturalBirth sameSpeciesMaterial : Event → Prop)
    (regular : ∀ e, naturalBirth e → sameSpeciesMaterial e)
    (case1 : sameSpeciesMaterial firstUnion ∧ ¬ naturalBirth firstUnion)
    : (∀ e, naturalBirth e → sameSpeciesMaterial e) ∧ ¬ (∀ e, sameSpeciesMaterial e → naturalBirth e) := by
  exact ⟨regular,fun every => case1.2 (every _ case1.1)⟩

/-- ST I. 92.4, ad 2 What Augustine leaves open. -/
theorem certainty_about_the_principal_maker_is_compatible_with_reserving_whether_an_angel_assisted
    (Activity Material Agent : Type)
    (farm attendanceCase : Activity)
    (seed rib : Material)
    (uses : Activity → Material → Prop)
    (fromNothing ministry fulfilled : Activity → Prop)
    (god angel : Agent)
    (bodilyMaker : Agent → Prop)
    (crop : uses farm seed)
    (service : ministry farm)
    (creator : ∀ a, fromNothing a → (∀ m, ¬ uses a m))
    (possibleHelp : fulfilled attendanceCase → uses attendanceCase rib ∧ ministry attendanceCase)
    (divine : bodilyMaker god)
    (unique : ∀ x, bodilyMaker x → x = god)
    (distinct : angel ≠ god)
    : (bodilyMaker god ∧ ¬ bodilyMaker angel) ∧ (fulfilled attendanceCase → ministry attendanceCase ∧ ¬ fromNothing attendanceCase) ∧ ¬ (∀ a, ministry a → fromNothing a) := by
  have farmCase := Lombard.a_farmer_can_serve_the_growth_of_a_tree_he_did_not_create_and_the_conditional_angelic_ministry_has_the_same_limit farm attendanceCase seed rib uses fromNothing ministry fulfilled crop service creator possibleHelp
  exact ⟨⟨divine,fun action => distinct (unique _ action)⟩,farmCase.2⟩

/-- ST I. 92.4, ad 3 Augustine’s two modalities. -/
theorem the_first_creations_permission_and_the_creators_determination_leave_different_sets_of_courses_open
    (Course : Type)
    (actual other : Course)
    (admissible counsel fromSide : Course → Prop)
    (fulfilled : admissible actual ∧ fromSide actual)
    (alternative : admissible other ∧ ¬ fromSide other)
    (chosen : counsel actual)
    (resolves : ∀ c, counsel c → fromSide c)
    (respects : ∀ c, counsel c → admissible c)
    : ((∃ c, admissible c ∧ fromSide c) ∧ ¬ (∀ c, admissible c → fromSide c)) ∧ (counsel actual ∧ ¬ counsel other) ∧ actual ≠ other := by
  have h := Lombard.the_possibility_given_to_the_first_creation_and_the_determination_in_the_divine_counsel_quantify_over_different_courses actual other admissible counsel fromSide fulfilled alternative chosen resolves respects
  exact ⟨⟨h.1,h.2.1⟩,⟨chosen,h.2.2.2.2⟩,fun eq => h.2.2.2.2 (eq ▸ chosen)⟩

end Aquinas.Prima
