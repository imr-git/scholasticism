import Scholasticism.Aquinas.WhatOneSubstantialFormGivesAndWhatRemainsInAMixture
import Scholasticism.Aquinas.TheMaterialConditionTheGiftOfIntegrityAndTheLossOfLifeDisputed

namespace Aquinas.Prima

/-- ST I. 76.5, arg. 1 Proportion and duration. -/
theorem proportion_of_matter_to_form_would_exclude_a_mortal_body_only_if_it_required_matching_natural_incorruptibility
    (Kind : Type)
    (soul body : Kind)
    (mortal : Kind → Prop)
    (suited : Kind → Kind → Prop)
    (soulLives : ¬ mortal soul)
    (matter : mortal body)
    (sameDuration : ∀ f m, suited f m → (mortal f ↔ mortal m))
    : ¬ suited soul body ∧ soul ≠ body := by
  exact ⟨fun h => soulLives ((sameDuration _ _ h).2 matter),fun e => soulLives (e ▸ matter)⟩

/-- ST I. 76.5, arg. 2 The proposed body of fire. -/
theorem choosing_the_most_subtle_element_would_follow_if_bodily_fitness_were_ranked_solely_by_subtlety
    (Kind : Type)
    (fire mixture : Kind)
    (subtlety : Kind → Nat)
    (best : Kind → Prop)
    (comparison : subtlety mixture < subtlety fire)
    (rule : ∀ x, best x → (∀ y, subtlety y ≤ subtlety x))
    : ¬ best mixture ∧ fire ≠ mixture := by
  exact ⟨fun h => Nat.not_le_of_lt comparison (rule _ h fire),fun e => (Nat.ne_of_lt comparison) (congrArg subtlety e.symm)⟩

/-- ST I. 76.5, arg. 3 The eye and the hand. -/
theorem different_kinds_of_organs_would_exclude_one_form_if_the_parts_were_subjects_of_the_species_determined_by_that_form
    (Kind : Type)
    (eye hand : Kind)
    (typeOf : Kind → Kind)
    (oneForm : Prop)
    (organs : typeOf eye ≠ typeOf hand)
    (uniform : oneForm → (∀ x y, typeOf x = typeOf y))
    : ¬ oneForm ∧ eye ≠ hand := by
  exact ⟨fun h => organs (uniform h _ _),fun e => organs (congrArg typeOf e)⟩

/-- ST I. 76.5, arg. 4 The comparison with animal equipment. -/
theorem lacking_fixed_covering_and_armament_counts_as_unfitness_only_if_each_perfect_receiver_needs_those_particular_endowments
    (Kind : Type)
    (human horned : Kind)
    (builtInProtection equipmentOfBest : Kind → Prop)
    (contrast : ¬ builtInProtection human ∧ builtInProtection horned)
    (fixed : ∀ x, equipmentOfBest x → builtInProtection x)
    : ¬ equipmentOfBest human ∧ human ≠ horned := by
  exact ⟨fun h => contrast.1 (fixed _ h),fun e => contrast.1 (e ▸ contrast.2)⟩

/-- ST I. 76.5, s. c. What the definition specifies. -/
theorem aristotles_living_body_is_organic_so_a_merely_physical_body_does_not_yet_satisfy_the_definition
    (Kind : Type)
    (animal fire : Kind)
    (bodily organic qualifies : Kind → Prop)
    (living : qualifies animal)
    (definition : ∀ x, qualifies x → bodily x ∧ organic x)
    (element : bodily fire ∧ ¬ organic fire)
    : (bodily animal ∧ organic animal) ∧ ¬ (∀ x, bodily x → qualifies x) := by
  exact ⟨definition _ living,fun all => element.2 (definition _ (all _ element.1)).2⟩

/-- ST I. 76.5, co. From human intellectual activity to an organ of touch. -/
theorem human_understanding_that_depends_on_learning_through_sense_requires_a_bodily_organ_with_a_mode_of_reception_suitable_for_touch
    (Kind : Type)
    (body : Kind)
    (learnsFromSense requiresTouch needsMean : Kind → Prop)
    (manner : learnsFromSense body)
    (organic : ∀ x, learnsFromSense x → requiresTouch x)
    (receptive : ∀ x, requiresTouch x → needsMean x)
    : requiresTouch body ∧ needsMean body := by
  exact ⟨organic _ manner,the_human_body_is_fitted_to_knowledge_through_sense Kind body learnsFromSense requiresTouch needsMean manner organic receptive⟩

/-- ST I. 76.5, co. A mean between tangible contraries. -/
theorem a_tactile_organ_that_must_register_both_directions_of_change_cannot_be_fixed_at_either_extreme
    (Kind : Type)
    (organ : Kind)
    (level : Kind → Nat)
    (upper : Nat)
    (sensesColder sensesHotter : Kind → Prop)
    (bidirectional : sensesColder organ ∧ sensesHotter organ)
    (lower : ∀ part, sensesColder part → (∃ n, n < level part))
    (higher : ∀ part, sensesHotter part → (∃ n, level part < n ∧ n ≤ upper))
    : 0 < level organ ∧ level organ < upper := by
  obtain ⟨m,hm⟩ := lower _ bidirectional.1
  obtain ⟨n,hn,hu⟩ := higher _ bidirectional.2
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le m) hm,Nat.lt_of_lt_of_le hn hu⟩

/-- ST I. 76.5, co. Aristotle’s claim about tactile discrimination. -/
theorem a_claim_about_soft_flesh_and_aptitude_is_not_derived_from_the_requirements_of_tactile_reception_alone
    (Person : Type)
    (first second : Person)
    (softness touch aptitude : Person → Nat)
    (contrast : softness first < softness second)
    (historicalTouch : ∀ x y, softness x < softness y → touch x < touch y)
    (historicalSign : ∀ x y, touch x < touch y → aptitude x < aptitude y)
    : touch first < touch second ∧ aptitude first < aptitude second := by
  have h := historicalTouch _ _ contrast
  exact ⟨h,historicalSign _ _ h⟩

/-- ST I. 76.5, ad 1 The human gift and the fallen spirit. -/
theorem the_loss_of_human_bodily_immunity_at_the_fall_excludes_treating_it_as_inalienable_natural_immortality
    (Kind : Type)
    (adam fallenSpirit : Kind)
    (sinned retainedImmortality naturalImmortality : Kind → Prop)
    (fall : sinned adam ∧ ¬ retainedImmortality adam)
    (spirit : sinned fallenSpirit ∧ retainedImmortality fallenSpirit)
    (inalienable : ∀ x, naturalImmortality x → retainedImmortality x)
    : (¬ naturalImmortality adam ∧ sinned fallenSpirit ∧ retainedImmortality fallenSpirit) ∧ ¬ (∀ x, sinned x → ¬ retainedImmortality x) := by
  exact ⟨⟨fun h => fall.2 (inalienable _ h),spirit⟩,fun all => all _ spirit.1 spirit.2⟩

/-- ST I. 76.5, ad 1 The iron saw. -/
theorem iron_is_selected_to_cut_though_its_liability_to_rust_and_blunting_is_a_material_consequence_of_that_selection
    (Kind : Type)
    (hardness rust : Kind)
    (property selected : Kind → Prop)
    (iron : property hardness ∧ property rust)
    (purpose : selected hardness)
    (incidental : ¬ selected rust)
    : (∃ f, property f ∧ selected f) ∧ ¬ (∀ f, property f → selected f) ∧ hardness ≠ rust := by
  have h := Aquinas.TheMaterialConditionTheGiftOfIntegrityAndTheLossOfLifeDisputed.an_iron_saws_suitability_for_cutting_does_not_make_its_susceptibility_to_rust_the_purpose_for_which_its_matter_was_chosen property selected hardness rust iron purpose incidental
  exact ⟨h.1,h.2,fun e => incidental (e ▸ purpose)⟩

/-- ST I. 76.5, ad 1 The scope of a natural explanation. -/
theorem augustines_oil_beneath_water_distinguishes_a_divinely_possible_configuration_from_the_course_set_by_the_material_natures
    (Kind : Type)
    (oilAbove oilBelow : Kind)
    (possible ordinary bothFluids : Kind → Prop)
    (normal : ordinary oilAbove ∧ bothFluids oilAbove)
    (special : possible oilBelow ∧ bothFluids oilBelow ∧ ¬ ordinary oilBelow)
    (power : ∀ x, ordinary x → possible x)
    : (possible oilAbove ∧ possible oilBelow ∧ oilAbove ≠ oilBelow) ∧ ¬ (∀ x, possible x → ordinary x) := by
  have h := the_power_to_suspend_heavy_water_by_miracle_does_not_identify_its_natural_mode_of_support Kind oilBelow oilAbove possible ordinary bothFluids special normal
  exact ⟨⟨power _ h.1.2,special.1,fun e => h.2.1.2 (e ▸ h.1.2)⟩,h.2.2⟩

/-- ST I. 76.5, ad 2 Why the bodily condition follows sensation. -/
theorem extreme_fiery_activity_would_block_a_balance_required_for_touch_even_if_fire_were_the_subtlest_element
    (Kind : Type)
    (fire balanced : Kind)
    (subtle fiery balancedForTouch suitable : Kind → Prop)
    (element : subtle fire ∧ fiery fire)
    (extreme : ∀ x, fiery x → ¬ balancedForTouch x)
    (physical : balancedForTouch balanced)
    (condition : ∀ x, suitable x → balancedForTouch x)
    : (subtle fire ∧ ¬ suitable fire) ∧ fire ≠ balanced := by
  have n := extreme _ element.2
  exact ⟨⟨element.1,fun h => n (condition _ h)⟩,fun e => n (e ▸ physical)⟩

/-- ST I. 76.5, ad 3 The several operations of one living form. -/
theorem one_living_whole_can_have_distinctly_disposed_parts_for_acts_one_part_cannot_perform_for_the_other
    (Person Kind : Type)
    (human : Person)
    (eye hand sight : Kind)
    (partOf : Kind → Person → Prop)
    (can : Kind → Kind → Prop)
    (organs : partOf eye human ∧ partOf hand human)
    (contrast : can eye sight ∧ ¬ can hand sight)
    : (partOf eye human ∧ partOf hand human ∧ eye ≠ hand) ∧ ¬ (∀ x y, partOf x human → partOf y human → (can x sight ↔ can y sight)) := by
  exact ⟨⟨organs.1,organs.2,fun e => contrast.2 (e ▸ contrast.1)⟩,fun all => contrast.2 ((all _ _ organs.1 organs.2).1 contrast.1)⟩

/-- ST I. 76.5, ad 4 The instrument of instruments. -/
theorem a_hand_able_to_make_instruments_for_further_ends_need_not_come_equipped_with_one_inborn_instrument_for_every_end
    (upper : Nat)
    (canMake equipped : Nat → Prop)
    (craft : ∀ n, canMake n)
    (fixed : ∀ n, equipped n → n ≤ upper)
    : (∃ n, canMake n ∧ ¬ equipped n) ∧ ¬ (∀ n, canMake n → equipped n) := by
  have h : ¬ equipped (upper+1) := fun e => (Nat.not_succ_le_self upper) (fixed _ e)
  exact ⟨⟨_,craft _,h⟩,fun all => h (all _ (craft _))⟩

end Aquinas.Prima
