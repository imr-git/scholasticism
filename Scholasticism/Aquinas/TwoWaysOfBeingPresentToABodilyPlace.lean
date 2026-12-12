import Scholasticism.Aquinas.HowAnOutwardActCanSignifyLife

namespace Aquinas.Prima

/-- ST I. 52.1, arg. 1 The extension of the learned maxim. -/
theorem boethiuss_maxim_excludes_circumscription_of_an_incorporeal_subject_but_an_unqualified_denial_requires_every_presence_to_be_circumscriptive
    (Kind : Type)
    (angel : Kind)
    (corporeal circumscribed present : Kind → Prop)
    (subject : ¬ corporeal angel)
    (boundary : ∀ x, circumscribed x → corporeal x)
    (univocal : ∀ x, present x → circumscribed x)
    : ¬ circumscribed angel ∧ ¬ present angel := by
  have no := fun c => subject (boundary _ c)
  exact ⟨no,fun p => no (univocal _ p)⟩

/-- ST I. 52.1, arg. 2 The position proper to quantities. -/
theorem from_position_in_a_continuum_to_quantitative_extension_the_objection_requires_every_located_subject_to_have_such_position
    (Kind : Type)
    (angel : Kind)
    (localized situated extended : Kind → Prop)
    (position : ∀ x, localized x → situated x)
    (quantity : ∀ x, situated x → extended x)
    (incorporeal : ¬ extended angel)
    : ¬ situated angel ∧ ¬ localized angel := by
  have no := fun s => incorporeal (quantity _ s)
  exact ⟨no,fun l => no (position _ l)⟩

/-- ST I. 52.1, arg. 3 The containing surface and what it measures. -/
theorem measurement_and_formal_containment_rule_out_the_angel_only_under_the_corporeal_account_of_being_in_a_place
    (Person Kind : Type)
    (angel : Person)
    (place : Kind)
    (located measured enclosed moreFormal : Person → Kind → Prop)
    (reading : ∀ x p, located x p → measured x p ∧ enclosed x p)
    (containerRule : ∀ x p, enclosed x p → moreFormal x p)
    (order : ¬ moreFormal angel place)
    : ¬ enclosed angel place ∧ ¬ located angel place := by
  have no := fun h => order (containerRule _ _ h)
  exact ⟨no,fun h => no ((reading _ _ h).2)⟩

/-- ST I. 52.1, s. c. What the petition at Compline asks. -/
theorem a_petition_for_guardians_in_a_particular_house_presupposes_the_possibility_of_place_specific_guardianship_under_the_liturgical_principle
    (Kind : Type)
    (house : Kind)
    (petition possibleGuard possiblePresence : Kind → Prop)
    (collect : petition house)
    (liturgy : ∀ p, petition p → possibleGuard p)
    (office : ∀ p, possibleGuard p → possiblePresence p)
    : possibleGuard house ∧ (∃ p, possiblePresence p) := by
  have g := liturgy _ collect
  exact ⟨g,⟨house,office _ g⟩⟩

/-- ST I. 52.1, co. Two subjects of local predication. -/
theorem the_contact_of_an_extended_body_and_the_reach_of_an_angelic_power_do_not_supply_the_same_measure
    (Person Kind : Type)
    (angel body : Person)
    (place : Kind)
    (acts present measured : Person → Kind → Prop)
    (extended : Person → Prop)
    (act : acts angel place)
    (application : ∀ x p, acts x p → present x p)
    (measure : ∀ x p, measured x p → extended x)
    (spirit : ¬ extended angel)
    (occupant : present body place ∧ measured body place)
    : (present angel place ∧ ¬ measured angel place) ∧ (angel ≠ body ∧ ¬ (∀ x, present x place → measured x place)) := by
  have h := presence_by_power_without_dimensional_contact Person Kind angel place acts present measured extended act application measure spirit
  exact ⟨h,fun e => h.2 (e ▸ occupant.2),fun all => h.2 (all _ h.1)⟩

/-- ST I. 52.1, co. A local limit without a bodily boundary. -/
theorem local_definition_where_the_messenger_acts_leaves_its_nature_dimensionless_in_lombards_distinction
    (Person Kind : Type)
    (angel : Person)
    (here elsewhere : Kind)
    (present : Person → Kind → Prop)
    (extended : Person → Prop)
    (mission : present angel here)
    (absence : ¬ present angel elsewhere)
    (incorporeal : ¬ extended angel)
    : ((∃ p q, present angel p ∧ ¬ present angel q) ∧ ¬ extended angel) ∧ ¬ (∀ p, present angel p) := by
  have h := Lombard.a_created_spirit_can_be_locally_limited_without_bodily_dimensions angel here elsewhere present extended mission absence incorporeal
  exact ⟨h,fun all => absence (all _)⟩

/-- ST I. 52.1, co. In which direction does containment run. -/
theorem the_form_that_holds_a_body_together_and_the_surface_that_encloses_it_express_oppositely_directed_relations
    (Kind : Type)
    (soul body : Kind)
    (holdsTogether bodilyEncloses : Kind → Kind → Prop)
    (extended : Kind → Prop)
    (form : holdsTogether soul body)
    (dimension : ∀ x y, bodilyEncloses x y → extended y)
    (soulNature : ¬ extended soul)
    : (holdsTogether soul body ∧ ¬ bodilyEncloses body soul) ∧ ¬ (∀ x y, holdsTogether x y → bodilyEncloses y x) := by
  have no : ¬ bodilyEncloses body soul := fun s => soulNature (dimension _ _ s)
  exact ⟨⟨form,no⟩,fun all => no (all _ _ form)⟩

end Aquinas.Prima
