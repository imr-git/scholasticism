import Scholasticism.Aquinas.SupplementCompassionAndTheObjectOfJoy

namespace Aquinas.Supplement

/-- ST Suppl. 95.1, arg. 1 Civil use and the nuptial image. -/
theorem a_rule_directing_the_use_of_a_dowry_to_the_groom_excludes_the_bride_only_if_all_receipt_is_receipt_for_use
    (Kind : Type)
    (bride groom : Kind)
    (receives : Kind → Prop)
    (roles : bride ≠ groom)
    (soleRecipient : ∀ k, receives k → k = groom)
    : ¬ receives bride := fun h => roles (soleRecipient _ h)

/-- ST Suppl. 95.1, arg. 2 The donor in James 1.17. -/
theorem identifying_the_donor_solely_as_the_grooms_father_would_exclude_the_gift_if_the_two_father_roles_were_disjoint
    (Kind : Type)
    (donor : Kind)
    (bridesFather groomsFather givesDowry : Kind → Prop)
    (james : groomsFather donor)
    (exclusivity : ∀ k, groomsFather k → ¬ bridesFather k)
    (civil : ∀ k, givesDowry k → bridesFather k)
    : ¬ givesDowry donor := fun h => exclusivity _ james (civil _ h)

/-- ST Suppl. 95.1, arg. 3 The burden of marriage. -/
theorem absence_of_burdens_excludes_an_endowment_only_if_burden_relief_is_its_essential_function
    (gift burden : Prop)
    (peace : ¬ burden)
    (prerequisite : gift → burden)
    : ¬ gift := fun h => peace (prerequisite h)

/-- ST Suppl. 95.1, arg. 4 Faith on the way and the future marriage. -/
theorem parity_between_betrothal_and_homecoming_would_transfer_the_absence_of_endowments_to_the_later_stage
    (betrothal homecoming : Nat)
    (endowed : Nat → Prop)
    (present : ¬ endowed betrothal)
    (sameStage : endowed homecoming → endowed betrothal)
    : ¬ endowed homecoming := fun h => present (sameStage h)

/-- ST Suppl. 95.1, arg. 5 Goods of fortune and goods of the soul. -/
theorem an_exclusively_external_definition_would_exclude_the_internal_honors_of_the_blessed
    (Kind : Type)
    (gift : Kind)
    (external dowry : Kind → Prop)
    (interior : ¬ external gift)
    (only : ∀ k, dowry k → external k)
    : ¬ dowry gift := fun h => interior (only _ h)

/-- ST Suppl. 95.1, s. c. 1 Ephesians 5.32. -/
theorem the_ecclesial_marriage_image_supports_an_endowment_at_the_entry_into_the_bridegrooms_house
    (Kind : Type)
    (saints : Kind)
    (entersBridally endowed : Kind → Prop)
    (entry : entersBridally saints)
    (analogy : ∀ k, entersBridally k → endowed k)
    : endowed saints := analogy _ entry

/-- ST Suppl. 95.1, s. c. 2 The solace of union. -/
theorem using_greater_delight_to_argue_for_a_dowry_requires_the_relevant_gift_to_follow_that_comparison
    (Kind : Type)
    (earthly spiritual : Kind)
    (delight : Kind → Nat)
    (endowed : Kind → Prop)
    (civil : endowed earthly)
    (greater : delight earthly < delight spiritual)
    (fittingness : ∀ x y, delight x < delight y → endowed x → endowed y)
    : endowed spiritual := fittingness _ _ greater civil

/-- ST Suppl. 95.1, s. c. 3 Isaiah 61.10. -/
theorem isaiahs_bridal_ornament_falls_under_the_figurative_dowry_on_the_reading_adopted
    (Kind : Type)
    (garment : Kind)
    (bridalAdornment endowment : Kind → Prop)
    (isaiah : bridalAdornment garment)
    (marriage : ∀ k, bridalAdornment k → endowment k)
    : ∃ k, bridalAdornment k ∧ endowment k := ⟨garment,isaiah,marriage _ isaiah⟩

/-- ST Suppl. 95.1, co. Three proposals about the name. -/
theorem a_permanent_adornment_of_bride_and_household_supplies_a_ground_for_the_transferred_name
    (Kind : Type)
    (glory : Kind)
    (adorns retained supports analogous : Kind → Prop)
    (qualities : adorns glory ∧ retained glory ∧ supports glory)
    (grounds : ∀ k, adorns k → retained k → supports k → analogous k)
    : analogous glory := grounds _ qualities.1 qualities.2.1 qualities.2.2

/-- ST Suppl. 95.1, co. Two proposed exceptions in the biblical cases. -/
theorem a_person_substituting_for_the_brides_side_can_supply_a_dowry_without_reversing_its_legal_direction
    (Kind : Type)
    (groom : Kind)
    (brideSide donorNormallyOnGroomSide : Kind → Prop)
    (substitution : brideSide groom ∧ donorNormallyOnGroomSide groom)
    : ¬ (∀ k, donorNormallyOnGroomSide k → ¬ brideSide k) := fun h => h _ substitution.2 substitution.1

/-- ST Suppl. 95.1, ad 1 Use, reversion and adornment. -/
theorem the_groom_can_have_use_of_an_item_while_the_bride_retains_ownership
    (Person : Type)
    (bride groom : Person)
    (user owner : Person → Prop)
    (useRight : user groom)
    (property : owner bride)
    (exclusive : ∀ x y, owner x → owner y → x = y)
    (persons : groom ≠ bride)
    : owner bride ∧ ¬ owner groom := ⟨property,fun h => persons (exclusive _ _ h property)⟩

/-- ST Suppl. 95.1, ad 2 The Father of the bride and the Father of the Son. -/
theorem the_common_divine_principle_of_external_action_allows_distinct_personal_appropriations_of_one_gift
    (Person Kind : Type)
    (father son spirit : Person)
    (nature : Person → Kind)
    (powerFrom : Kind → Kind)
    (externalPower : Person → Kind)
    (unity : nature father = nature son ∧ nature son = nature spirit)
    (operation : ∀ p, externalPower p = powerFrom (nature p))
    : externalPower father = externalPower son ∧ externalPower son = externalPower spirit := Aquinas.Prima.one_creative_principle_common_to_the_persons _ _ _ _ _ _ _ _ unity operation

/-- ST Suppl. 95.1, ad 3 The positive function of the gift. -/
theorem providing_solace_does_not_require_a_burden_to_have_preceded_it
    (Kind : Type)
    (glory : Kind)
    (bringsJoy removesBurden : Kind → Prop)
    (gift : bringsJoy glory ∧ ¬ removesBurden glory)
    : ¬ (∀ k, bringsJoy k → removesBurden k) := fun h => gift.2 (h _ gift.1)

/-- ST Suppl. 95.1, ad 4 Presence in the house of the bridegroom. -/
theorem the_timing_of_the_endowment_tracks_homecoming_and_can_differ_from_the_time_of_betrothal
    (betrothal arrival : Nat)
    (presentWith endowed : Nat → Prop)
    (stages : ¬ presentWith betrothal ∧ presentWith arrival)
    (gift : ∀ n, endowed n ↔ presentWith n)
    : ¬ endowed betrothal ∧ endowed arrival := ⟨fun h => stages.1 ((gift _).mp h),(gift _).mpr stages.2⟩

/-- ST Suppl. 95.1, ad 5 The glory of the royal daughter. -/
theorem a_shared_function_of_adornment_need_not_preserve_whether_the_ornament_is_interior
    (Kind : Type)
    (glory : Kind)
    (adorns external : Kind → Prop)
    (psalm : adorns glory ∧ ¬ external glory)
    : ¬ (∀ k, adorns k → external k) := fun h => psalm.2 (h _ psalm.1)

/-- ST Suppl. 95.2, arg. 1 A shared description. -/
theorem calling_both_happiness_and_endowment_ornaments_requires_a_converse_before_identifying_them
    (Kind : Type)
    (beatitude : Kind)
    (ornament dowry : Kind → Prop)
    (adornment : ornament beatitude)
    (converse : ∀ k, ornament k → dowry k)
    : dowry beatitude := converse _ adornment

/-- ST Suppl. 95.2, arg. 2 Through what the bride is delightfully joined. -/
theorem what_joins_bride_and_groom_counts_as_an_endowment_only_if_the_connection_covers_the_act_itself
    (Kind : Type)
    (act : Kind)
    (joins endowment : Kind → Prop)
    (exercise : joins act)
    (unrestricted : ∀ k, joins k → endowment k)
    : endowment act := unrestricted _ exercise

/-- ST Suppl. 95.2, arg. 3 Augustine on vision. -/
theorem calling_vision_an_endowment_identifies_beatitude_with_it_only_if_vision_has_the_same_referent
    (Kind : Type)
    (vision beatitude : Kind)
    (endowment : Kind → Prop)
    (augustine : vision = beatitude)
    (list : endowment vision)
    : endowment beatitude := augustine ▸ list

/-- ST Suppl. 95.2, arg. 4 Fruition. -/
theorem a_cause_of_enjoyment_is_identical_to_happiness_only_under_a_stronger_identity_rule
    (Kind : Type)
    (fruition beatitude : Kind)
    (makesHappy endowed : Kind → Prop)
    (gift : makesHappy fruition ∧ endowed fruition)
    (identity : ∀ k, makesHappy k → k = beatitude)
    : endowed beatitude := (identity _ gift.1) ▸ gift.2

/-- ST Suppl. 95.2, arg. 5 Boethius’s definition. -/
theorem perfecting_a_state_makes_an_endowment_a_part_only_under_a_part_whole_reading_of_the_collection
    (Kind : Type)
    (gift : Kind)
    (contributes part : Kind → Prop)
    (ornament : contributes gift)
    (collection : ∀ k, contributes k → part k)
    : part gift := collection _ ornament

/-- ST Suppl. 95.2, s. c. 1 Gift and recompense. -/
theorem a_gratuitous_title_and_a_title_of_recompense_distinguish_the_objects_only_if_the_two_titles_are_exclusive_here
    (Kind : Type)
    (gift beatitude : Kind)
    (gratuitous : Kind → Prop)
    (dowry : gratuitous gift)
    (contrast : ¬ gratuitous beatitude)
    : gift ≠ beatitude := fun h => contrast (h ▸ dowry)

/-- ST Suppl. 95.2, s. c. 2 One beatitude and many gifts. -/
theorem two_distinct_endowments_cannot_both_be_identical_with_one_and_the_same_beatitude
    (Kind : Type)
    (first second beatitude : Kind)
    (distinct : first ≠ second)
    : ¬ (first = beatitude ∧ second = beatitude) := fun h => distinct (h.1.trans h.2.symm)

/-- ST Suppl. 95.2, s. c. 3 A bodily gift and the principal act. -/
theorem a_body_oriented_gift_falls_outside_beatitude_classed_only_by_the_highest_facultys_act
    (Kind : Type)
    (bodilyGift : Kind)
    (endowment highestAct : Kind → Prop)
    (location : endowment bodilyGift ∧ ¬ highestAct bodilyGift)
    : ¬ (∀ k, endowment k → highestAct k) := fun h => location.2 (h _ location.1)

/-- ST Suppl. 95.2, co. The two opinions about endowment. -/
theorem the_disposition_and_the_perfect_exercise_are_distinct_under_the_articles_account_of_their_categories
    (Kind : Type)
    (gift beatitude : Kind)
    (habit operation : Kind → Prop)
    (classification : habit gift ∧ operation beatitude)
    (distinctCategories : ∀ k, habit k → ¬ operation k)
    : gift ≠ beatitude := fun h => distinctCategories _ classification.1 (h ▸ classification.2)

/-- ST Suppl. 95.2, ad 1 What comes from adornment. -/
theorem a_beauty_produced_by_an_ornament_can_be_distinguished_from_the_ornament_which_enables_it
    (Kind : Type)
    (ornament fruit : Kind)
    (operation : Kind → Prop)
    (modes : ¬ operation ornament ∧ operation fruit)
    : ornament ≠ fruit := fun h => modes.1 (h ▸ modes.2)

/-- ST Suppl. 95.2, ad 2 Achieved union. -/
theorem disposing_toward_a_union_and_being_that_union_in_act_do_not_have_the_same_order_to_the_end
    (Kind : Type)
    (gift union : Kind)
    (prepares : Kind → Kind → Prop)
    (disposition : prepares gift union)
    (strictOrder : ∀ k, ¬ prepares k k)
    : gift ≠ union := fun h => strictOrder _ (h ▸ disposition)

/-- ST Suppl. 95.2, ad 3 Habitual and actual vision. -/
theorem light_as_a_stable_principle_of_sight_can_remain_distinct_from_the_actual_seeing
    (Kind : Type)
    (light sight : Kind)
    (endowed act : Kind → Prop)
    (habitual : endowed light ∧ ¬ act light)
    (actual : act sight)
    : light ≠ sight ∧ endowed light := ⟨fun h => habitual.2 (h ▸ actual),habitual.1⟩

/-- ST Suppl. 95.2, ad 4 Fruition by analogy with vision. -/
theorem the_same_act_and_disposition_distinction_applies_to_fruition
    (Kind : Type)
    (habitual actual : Kind)
    (endowed act : Kind → Prop)
    (habit : endowed habitual ∧ ¬ act habitual)
    (exercise : act actual)
    : habitual ≠ actual := (light_as_a_stable_principle_of_sight_can_remain_distinct_from_the_actual_seeing _ _ _ _ _ habit exercise).1

/-- ST Suppl. 95.2, ad 5 Goods gathered into beatitude. -/
theorem ordination_to_a_common_end_is_a_wider_relation_than_essential_constituency
    (Kind : Type)
    (disposition : Kind)
    (orderedTo partOf : Kind → Prop)
    (instrument : orderedTo disposition ∧ ¬ partOf disposition)
    : ¬ (∀ k, orderedTo k → partOf k) := fun h => instrument.2 (h _ instrument.1)

end Aquinas.Supplement
