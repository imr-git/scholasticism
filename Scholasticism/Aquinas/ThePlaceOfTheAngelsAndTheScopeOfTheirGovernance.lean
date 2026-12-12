import Scholasticism.Aquinas.AngelicAndBodilyOriginsAndTheLimitsOfDoctrinalAgreement
import Scholasticism.Lombard.CreationAndAngelicTime

namespace Aquinas.Prima

/-- ST I. 61.4, arg. 1 Place and dependence. -/
theorem independence_from_a_bodily_cause_excludes_creation_in_a_bodily_place_only_if_location_requires_that_kind_of_dependence
    (Person Kind : Type)
    (angel : Person)
    (heaven : Kind)
    (dependsInBeing dependsInBecoming locatedAt : Person → Kind → Prop)
    (independence : ¬ dependsInBeing angel heaven)
    (requirement : ∀ a p, dependsInBecoming a p → dependsInBeing a p)
    (localization : ∀ a p, locatedAt a p → dependsInBecoming a p)
    : ¬ dependsInBecoming angel heaven ∧ ¬ locatedAt angel heaven := by
  have n : ¬ dependsInBecoming angel heaven := fun h => independence (requirement _ _ h)
  exact ⟨n,fun h => n (localization _ _ h)⟩

/-- ST I. 61.4, arg. 2 Whose place Augustine discusses. -/
theorem augustines_conditional_about_the_transgressors_in_the_upper_air_does_not_locate_every_angel_there_at_creation
    (Person : Type)
    (fallen other : Person)
    (angel transgressor upperAir : Person → Prop)
    (angels : angel fallen ∧ angel other)
    (caseOfFall : transgressor fallen)
    (proposal : ∀ x, transgressor x → upperAir x)
    (elsewhere : ¬ upperAir other)
    : (upperAir fallen ∧ ¬ upperAir other) ∧ ¬ (∀ x, angel x → upperAir x) := by
  exact ⟨⟨proposal _ caseOfFall,elsewhere⟩,fun all => elsewhere (all _ angels.2)⟩

/-- ST I. 61.4, arg. 3 What ascent would require. -/
theorem an_ascent_from_the_highest_bodily_heaven_is_impossible_when_the_ascent_and_the_height_belong_to_the_same_spatial_order
    (Kind : Type)
    (highest : Kind)
    (higher : Kind → Kind → Prop)
    (spatialAscent : Kind → Kind → Prop)
    (top : ∀ q, ¬ higher q highest)
    (rising : ∀ p q, spatialAscent p q → higher q p)
    : ¬ (∃ q, spatialAscent highest q) := by
  rintro ⟨q,h⟩
  exact top _ (rising _ _ h)

/-- ST I. 61.4, s. c. The gloss on heaven in the beginning. -/
theorem the_empyrean_of_the_initial_gloss_and_the_firmament_of_the_second_day_are_distinguished_by_their_different_beginnings
    (Person Kind : Type)
    (upper firmament : Person)
    (first second : Kind)
    (starts : Person → Kind)
    (filled : Person → Prop)
    (different : first ≠ second)
    (opening : starts upper = first)
    (next : starts firmament = second)
    (angels : filled upper)
    : (upper ≠ firmament ∧ filled upper) ∧ starts upper ≠ starts firmament := by
  have d := Lombard.CreationAndAngelicTime.the_heaven_at_the_beginning_is_distinct_from_the_second_day_firmament first second upper firmament starts different opening next
  exact ⟨⟨d,angels⟩,fun e => different (opening.symm.trans (e.trans next))⟩

/-- ST I. 61.4, co. The highest place as a sign of governance. -/
theorem the_spirits_governance_can_explain_the_fitness_of_the_highest_place_independently_of_its_name
    (Person Kind : Type)
    (angel : Person)
    (summit namedPlace : Kind)
    (presides : Person → Prop)
    (appropriate : Person → Kind → Prop)
    (signifies : Kind → Prop)
    (rule : presides angel)
    (sign : signifies summit)
    (connection : ∀ a p, presides a → signifies p → appropriate a p)
    (name : namedPlace = summit)
    : appropriate angel summit ∧ appropriate angel namedPlace := by
  have h := the_highest_place_as_a_sign_of_governance Person Kind angel summit presides appropriate signifies rule sign connection
  exact ⟨h,name.symm ▸ h⟩

/-- ST I. 61.4, co. The heaven of heavens. -/
theorem the_seventh_heaven_belongs_to_the_angelic_heavens_under_the_sevenfold_gloss_without_making_seven_a_consequence_of_deuteronomys_wording
    (Kind : Type)
    (threefold sevenfold : Kind)
    (count : Kind → Nat)
    (readsVerse angelsHighest : Kind → Prop)
    (alternatives : readsVerse threefold ∧ readsVerse sevenfold)
    (sizes : count threefold = 3 ∧ count sevenfold = 7)
    (angelic : angelsHighest sevenfold)
    : (readsVerse sevenfold ∧ angelsHighest sevenfold) ∧ ¬ (∀ scheme, readsVerse scheme → count scheme = 7) := by
  refine ⟨⟨alternatives.2,angelic⟩,?_⟩
  intro all
  have h := all _ alternatives.1
  omega

/-- ST I. 61.4, ad 1 Power reaches a place without depending on its body. -/
theorem presence_by_application_of_power_and_independence_in_being_are_compatible_for_the_same_created_angel
    (Person Kind : Type)
    (angel : Person)
    (place : Kind)
    (applies presentAt measured depends : Person → Kind → Prop)
    (magnitude : Person → Prop)
    (act : applies angel place)
    (location : ∀ a l, applies a l → presentAt a l)
    (measure : ∀ a l, measured a l → magnitude a)
    (spiritual : ¬ magnitude angel)
    (independence : ¬ depends angel place)
    : (presentAt angel place ∧ ¬ measured angel place) ∧ ¬ (∀ a l, presentAt a l → depends a l) := by
  have p := presence_by_power_without_dimensional_contact Person Kind angel place applies presentAt measured magnitude act location measure spiritual
  exact ⟨p,fun all => independence (all _ _ p.1)⟩

/-- ST I. 61.4, ad 2 Two proposals concerning the upper air. -/
theorem two_names_may_pick_out_one_upper_region_and_two_grades_of_spirits_may_instead_have_different_fields
    (Person Kind : Type)
    (high lesser : Person)
    (air heaven upper lower : Kind)
    (assigned : Person → Kind)
    (sameRegion : air = heaven)
    (ranks : assigned high = upper ∧ assigned lesser = lower)
    (twoRegions : upper ≠ lower)
    : (air = heaven ∧ assigned high ≠ assigned lesser) ∧ ¬ (∀ x y, assigned x = assigned y) := by
  have d : assigned high ≠ assigned lesser := fun e => twoRegions (ranks.1.symm.trans (e.trans ranks.2))
  exact ⟨⟨sameRegion,d⟩,fun all => d (all _ _)⟩

/-- ST I. 61.4, ad 3 Ascent to the heaven of the Trinity. -/
theorem the_aspiration_to_divine_likeness_in_isaiah_can_be_attributed_to_the_angel_without_raising_its_bodily_location
    (Person Kind : Type)
    (angel : Person)
    (summit : Kind)
    (seeksLikeness : Person → Prop)
    (higher : Kind → Kind → Prop)
    (rises : Person → Kind → Prop)
    (desire : seeksLikeness angel)
    (highest : ∀ p, ¬ higher p summit)
    (bodily : ∀ p, rises angel p → higher p summit)
    : seeksLikeness angel ∧ ¬ (∃ p, rises angel p) := by
  exact ⟨desire,fun ⟨p,h⟩ => highest _ (bodily _ h)⟩

end Aquinas.Prima
