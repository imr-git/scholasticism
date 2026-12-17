import Scholasticism.Aquinas.ThePhysicalGardenItsFourRiversAndTheOrderOfNarration

namespace Aquinas.Prima

/-- ST I. 102.2, arg. 1 An argument from a common destiny. -/
theorem sharing_a_final_dwelling_does_not_require_humans_and_angels_to_share_an_initial_dwelling
    (Person Site : Type)
    (angel human : Person)
    (heaven garden : Site)
    (initial finalPlace : Person → Site)
    (angelAt : initial angel = heaven)
    (humanAt : initial human = garden)
    (endOfBoth : finalPlace angel = heaven ∧ finalPlace human = heaven)
    (difference : heaven ≠ garden)
    : finalPlace angel = finalPlace human ∧ initial angel ≠ initial human ∧ ¬ (∀ p q, finalPlace p = finalPlace q → initial p = initial q) := by
  have same := endOfBoth.1.trans endOfBoth.2.symm
  have d : initial angel ≠ initial human := fun h => difference (angelAt.symm.trans (h.trans humanAt))
  exact ⟨same,d,fun all => d (all _ _ same)⟩

/-- ST I. 102.2, arg. 2 What the exclusive division overlooks. -/
theorem a_condition_of_the_embodied_person_can_supply_a_fitness_not_given_by_soul_or_animal_body_considered_separately
    (Person : Type)
    (human animal : Person)
    (embodied preservation gardenFits : Person → Prop)
    (bodies : embodied human ∧ embodied animal)
    (gift : preservation human ∧ ¬ preservation animal)
    (provision : ∀ p, embodied p → preservation p → gardenFits p)
    : gardenFits human ∧ ¬ (∀ x y, embodied x → embodied y → (preservation x ↔ preservation y)) := by
  exact ⟨provision _ bodies.1 gift.1,fun all => gift.2 ((all _ _ bodies.1 bodies.2).1 gift.1)⟩

/-- ST I. 102.2, arg. 3 A change in occupancy. -/
theorem later_loss_of_a_dwelling_does_not_make_its_earlier_service_to_its_inhabitant_empty
    (Stage : Type)
    (first later : Stage)
    (occupied served : Stage → Prop)
    (history : occupied first ∧ ¬ occupied later)
    (benefit : ∀ s, occupied s → served s)
    : (∃ s, served s) ∧ first ≠ later ∧ ¬ (∀ s, ¬ occupied s → (∀ t, ¬ served t)) := by
  have h := benefit _ history.1
  exact ⟨⟨first,h⟩,fun e => history.2 (e ▸ history.1),fun all => all _ history.2 _ h⟩

/-- ST I. 102.2, arg. 4 What the proposed equatorial location would imply. -/
theorem two_solar_zenith_passages_do_not_by_count_alone_determine_the_cumulative_exposure_or_temperature
    (first second : Nat)
    (difference : first < second)
    : first + first < second + second ∧ ¬ (first + first = second + second) := by omega

/-- ST I. 102.2, s. c. John of Damascus on a fitting dwelling. -/
theorem damascenes_description_of_a_dwelling_for_the_divine_image_reaches_the_human_inhabitant_by_a_premise_about_who_bears_the_image
    (Living : Type)
    (human other : Living)
    (image appointed : Living → Prop)
    (humanImage : image human)
    (purpose : ∀ p, image p → appointed p)
    (boundary : ¬ appointed other)
    : appointed human ∧ ¬ image other ∧ ¬ (∀ p, appointed p) := by
  exact ⟨purpose _ humanImage,fun h => boundary (purpose _ h),fun all => boundary (all _)⟩

/-- ST I. 102.2, co. Internal depletion and an external environment. -/
theorem the_two_remedies_of_food_and_temperate_air_answer_different_sources_of_corruption_within_the_original_dispensation
    (Site : Type)
    (garden : Site)
    (food mild replenishes protects fits : Site → Prop)
    (trees : food garden)
    (air : mild garden)
    (supply : ∀ p, food p → replenishes p)
    (temper : ∀ p, mild p → protects p)
    (suitability : ∀ p, replenishes p → protects p → fits p)
    : fits garden ∧ replenishes garden ∧ protects garden := by
  have h := paradise_supplies_food_and_a_temperate_environment Site garden food mild replenishes protects fits trees air supply temper suitability
  exact ⟨h,supply _ trees,temper _ air⟩

/-- ST I. 102.2, ad 1 Two respects in which heaven fits. -/
theorem the_highest_place_can_fit_angelic_governance_at_creation_and_human_beatitude_only_at_a_later_stage
    (Person Site : Type)
    (angel human : Person)
    (heaven : Site)
    (governs : Person → Prop)
    (initialFit finalFit : Person → Site → Prop)
    (signifies : Site → Prop)
    (rank : governs angel)
    (high : signifies heaven)
    (fitness : ∀ p s, governs p → signifies s → initialFit p s)
    (beatitude : finalFit human heaven)
    (original : ¬ initialFit human heaven)
    : (initialFit angel heaven ∧ finalFit human heaven) ∧ ¬ (∀ p s, finalFit p s → initialFit p s) := by
  have h := the_spirits_governance_can_explain_the_fitness_of_the_highest_place_independently_of_its_name Person Site angel heaven heaven governs initialFit signifies rank high fitness rfl
  exact ⟨⟨h.1,beatitude⟩,fun all => original (all _ _ beatitude)⟩

/-- ST I. 102.2, ad 2 Fitness and exceptions for an occasion. -/
theorem a_temporary_arrival_of_an_animal_does_not_contradict_the_claim_that_the_garden_was_not_its_dwelling
    (Living : Type)
    (human animal serpent : Living)
    (enters dwelling : Living → Prop)
    (home : dwelling human)
    (arrivals : enters animal ∧ enters serpent)
    (temporary : ¬ dwelling animal ∧ ¬ dwelling serpent)
    : (dwelling human ∧ enters animal ∧ enters serpent) ∧ ¬ (∀ x, enters x → dwelling x) := by
  exact ⟨⟨home,arrivals⟩,fun all => temporary.1 (all _ arrivals.1)⟩

/-- ST I. 102.2, ad 3 The gift recalled after its loss. -/
theorem a_gift_can_make_the_givers_kindness_and_the_recipients_loss_manifest_after_ordinary_occupancy_ceases
    (Gift : Type)
    (place life : Gift)
    (offered lost showsKindness revealsLoss : Gift → Prop)
    (gifts : offered place ∧ offered life)
    (losses : lost place ∧ lost life)
    (generosity : ∀ g, offered g → showsKindness g)
    (memoryOfLoss : ∀ g, offered g → lost g → revealsLoss g)
    : (showsKindness place ∧ revealsLoss place) ∧ (showsKindness life ∧ revealsLoss life) := by
  exact ⟨⟨generosity _ gifts.1,memoryOfLoss _ gifts.1 losses.1⟩,⟨generosity _ gifts.2,memoryOfLoss _ gifts.2 losses.2⟩⟩

/-- ST I. 102.2, ad 4 An open location and a determinate requirement. -/
theorem the_conclusion_about_a_temperate_habitation_survives_either_historical_hypothesis_about_the_equator
    (Site : Type)
    (equator elsewhere : Site)
    (mild : Site → Prop)
    (alternative : mild elsewhere)
    : (mild equator → (∃ p, mild p ∧ p = equator)) ∧ (¬ mild equator → (∃ p, mild p ∧ p ≠ equator)) ∧ (∃ p, mild p) := by
  exact ⟨fun h => ⟨equator,h,rfl⟩,fun n => ⟨elsewhere,alternative,fun e => n (e ▸ alternative)⟩,⟨elsewhere,alternative⟩⟩

end Aquinas.Prima
