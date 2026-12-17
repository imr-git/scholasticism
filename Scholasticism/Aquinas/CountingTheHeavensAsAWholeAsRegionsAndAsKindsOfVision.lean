import Scholasticism.Aquinas.BoundariesBetweenWatersAndTheScopeOfVisibleNames

namespace Aquinas.Prima

/-- ST I. 68.4, arg. 1 One earth and one heaven. -/
theorem the_unity_of_the_earth_would_imply_one_heaven_if_the_joint_genesis_pairing_required_a_unique_heaven_per_earth
    (Person Kind : Type)
    (heaven : Person → Prop)
    (earthFor : Person → Kind)
    (earth : Kind)
    (oneEarth : ∀ x, heaven x → earthFor x = earth)
    (correspondence : ∀ x y, heaven x → heaven y → earthFor x = earthFor y → x = y)
    : ∀ x y, heaven x → heaven y → x = y := by
  exact fun x y hx hy => correspondence x y hx hy ((oneEarth _ hx).trans (oneEarth _ hy).symm)

/-- ST I. 68.4, arg. 2 The scope of all matter. -/
theorem two_wholes_cannot_each_exhaust_the_same_matter_if_material_wholes_are_determined_by_their_parts
    (Person Kind : Type)
    (contains : Person → Kind → Prop)
    (whole : Person → Prop)
    (allMatter : ∀ h, whole h → (∀ m, contains h m))
    (extensional : ∀ h k, (∀ m, contains h m ↔ contains k m) → h = k)
    : ∀ h k, whole h → whole k → h = k := by
  exact fun h k a b => extensional h k (fun m => ⟨fun _ => allMatter _ b m,fun _ => allMatter _ a m⟩)

/-- ST I. 68.4, arg. 3 What counts as several heavens?. -/
theorem the_failure_to_find_a_common_definition_excludes_proper_plural_predication_only_on_a_univocity_requirement
    (Kind : Type)
    (first second : Kind)
    (properPair : Prop)
    (account : Kind → Kind → Prop)
    (criterion : properPair → (∃ d, account first d ∧ account second d))
    (noCommon : ¬ (∃ d, account first d ∧ account second d))
    : ¬ properPair := by
  exact fun h => noCommon (criterion h)

/-- ST I. 68.4, s. c. The heavens of heavens. -/
theorem the_plural_invitation_of_psalm_148_requires_a_separate_language_premise_to_determine_the_number_of_bodily_wholes
    (Kind : Type)
    (whole regions : Kind)
    (plural moreThanOne : Kind → Prop)
    (usages : (plural whole ∧ ¬ moreThanOne whole) ∧ (plural regions ∧ moreThanOne regions))
    : (plural whole ∧ plural regions) ∧ ¬ (∀ x, plural x → moreThanOne x) := by
  exact ⟨⟨usages.1.1,usages.2.1⟩,fun law => usages.1.2 (law _ usages.1.1)⟩

/-- ST I. 68.4, co. A common account of the apparent disagreement. -/
theorem one_heaven_as_the_encompassing_body_and_several_heavens_as_its_regions_satisfy_different_counting_conditions
    (Person Kind : Type)
    (first second : Person)
    (sky : Kind)
    (belongs : Person → Kind → Prop)
    (heaven : Kind → Prop)
    (regions : belongs first sky ∧ belongs second sky)
    (distinct : first ≠ second)
    (whole : heaven sky)
    : (heaven sky ∧ (∃ x y, x ≠ y ∧ belongs x sky ∧ belongs y sky)) ∧ ¬ (∀ x y, belongs x sky → belongs y sky → x = y) := by
  have h := one_heaven_and_several_regions Person Kind first second sky belongs heaven regions distinct whole
  exact ⟨h,fun all => distinct (all _ _ regions.1 regions.2)⟩

/-- ST I. 68.4, co. Three heavens in the proper bodily sense. -/
theorem three_idealized_luminosity_patterns_distinguish_the_empyrean_the_transparent_heaven_and_the_starred_heaven
    (Person Kind : Type)
    (empyrean crystal stars : Person)
    (bright : Person → Kind → Prop)
    (first second : Kind)
    (full : ∀ p, bright empyrean p)
    (clearSky : ∀ p, ¬ bright crystal p)
    (mixed : bright stars first ∧ ¬ bright stars second)
    : (empyrean ≠ crystal ∧ empyrean ≠ stars ∧ crystal ≠ stars) ∧ first ≠ second := by
  exact ⟨⟨fun e => clearSky first (e ▸ full first),fun e => mixed.2 (e ▸ full second),fun e => clearSky first (e.symm ▸ mixed.1)⟩,fun e => mixed.2 (e ▸ mixed.1)⟩

/-- ST I. 68.4, co. What the counts three, seven, and eight enumerate. -/
theorem subdividing_two_sublunar_elements_into_two_regions_each_gives_four_lower_heavens_and_seven_when_the_three_upper_are_added
    (elements regionsPerElement upper fixed planetary : Nat)
    (twoElements : elements = 2)
    (levels : regionsPerElement = 2)
    (upperKinds : upper = 3)
    (fixedSphere : fixed = 1)
    (wanderers : planetary = 7)
    : (elements * regionsPerElement = 4 ∧ elements * regionsPerElement + upper = 7) ∧ fixed + planetary = 8 := by
  simp [twoElements,levels,upperKinds,fixedSphere,wanderers]

/-- ST I. 68.4, co. The reward in the heavens. -/
theorem a_permanent_reward_under_the_name_heaven_cannot_be_identified_with_a_transient_visible_region
    (Kind : Type)
    (reward visibleSky : Kind)
    (permanent transient calledHeaven : Kind → Prop)
    (spiritual : permanent reward ∧ calledHeaven reward)
    (corporeal : transient visibleSky ∧ calledHeaven visibleSky)
    (opposite : ∀ x, permanent x → ¬ transient x)
    : (calledHeaven reward ∧ calledHeaven visibleSky ∧ reward ≠ visibleSky) ∧ ¬ (∀ x, calledHeaven x → transient x) := by
  have n := opposite _ spiritual.1
  exact ⟨⟨spiritual.2,corporeal.2,fun e => n (e.symm ▸ corporeal.1)⟩,fun all => n (all _ spiritual.2)⟩

/-- ST I. 68.4, co. Paul’s rapture and the orders of vision. -/
theorem numbering_an_intellectual_vision_third_does_not_require_that_its_object_be_a_third_bodily_region
    (Kind : Type)
    (letters neighbour love : Kind)
    (visible pictured understood : Kind → Prop)
    (order : Kind → Nat)
    (letter : visible letters)
    (image : ¬ visible neighbour ∧ pictured neighbour)
    (meaning : understood love ∧ ¬ pictured love)
    (third : order love = 3)
    : ((letters ≠ neighbour ∧ neighbour ≠ love) ∧ ¬ (∀ x, understood x → pictured x)) ∧ (order love = 3 ∧ ¬ pictured love) := by
  have h := the_letters_the_imagined_neighbour_and_the_love_grasped_in_one_command_are_three_distinct_objects_of_attention Kind letters neighbour love visible pictured understood letter image meaning
  exact ⟨⟨h.1,h.2.1⟩,third,meaning.2⟩

/-- ST I. 68.4, ad 1 One center and two radii. -/
theorem two_different_concentric_circumferences_share_one_center_without_being_the_same_circumference
    (Person Kind : Type)
    (inner outer : Person)
    (center : Person → Kind)
    (radius : Person → Nat)
    (shared : center inner = center outer)
    (nested : radius inner < radius outer)
    : (center inner = center outer ∧ inner ≠ outer) ∧ ¬ (∀ x y, center x = center y → x = y) := by
  have n := fun e => (Nat.ne_of_lt nested) (congrArg radius e)
  exact ⟨⟨shared,n⟩,fun law => n (law _ _ shared)⟩

/-- ST I. 68.4, ad 2 The universe of bodily creatures. -/
theorem the_uniqueness_of_the_material_whole_is_compatible_with_distinct_subregions_of_it
    (Person Kind : Type)
    (first second : Person)
    (witness : Kind)
    (contains : Person → Kind → Prop)
    (whole : Person → Prop)
    (exhausts : ∀ h, whole h → (∀ m, contains h m))
    (extensional : ∀ h k, (∀ m, contains h m ↔ contains k m) → h = k)
    (division : contains first witness ∧ ¬ contains second witness)
    : (∀ h k, whole h → whole k → h = k) ∧ first ≠ second := by
  have h := two_wholes_cannot_each_exhaust_the_same_matter_if_material_wholes_are_determined_by_their_parts Person Kind contains whole exhausts extensional
  exact ⟨h,fun e => division.2 (e ▸ division.1)⟩

/-- ST I. 68.4, ad 3 A common description. -/
theorem shared_height_and_luminosity_in_act_or_potency_supply_a_common_description_without_requiring_actual_light_everywhere
    (Kind : Type)
    (bright clearSky : Kind)
    (high actuallyLit canReceive : Kind → Prop)
    (first : high bright ∧ actuallyLit bright)
    (second : high clearSky ∧ canReceive clearSky ∧ ¬ actuallyLit clearSky)
    : ((high bright ∧ (actuallyLit bright ∨ canReceive bright)) ∧ (high clearSky ∧ (actuallyLit clearSky ∨ canReceive clearSky))) ∧ ¬ (∀ x, high x → (actuallyLit x ∨ canReceive x) → actuallyLit x) := by
  exact ⟨⟨⟨first.1,Or.inl first.2⟩,⟨second.1,Or.inr second.2.1⟩⟩,fun law => second.2.2 (law _ second.1 (Or.inr second.2.1))⟩

end Aquinas.Prima
