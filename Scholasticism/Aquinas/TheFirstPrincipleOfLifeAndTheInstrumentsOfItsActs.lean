import Scholasticism.Aquinas.TheSpiritOfGodTheOrderOfSpeechAndTheMeasureOfADay
import Scholasticism.Lombard.SimplicityArguments

namespace Aquinas.Prima

/-- ST I. 75.1, arg. 1 What variable motion proves about its mover. -/
theorem the_variability_of_an_animals_motion_implies_a_bodily_mover_only_if_both_steps_about_motion_hold
    (Kind : Type)
    (soul : Kind)
    (moves moved uniform bodily : Kind → Prop)
    (animal : moves soul ∧ ¬ uniform soul)
    (constancy : ∀ x, moves x → ¬ moved x → uniform x)
    (classification : ∀ x, moved x → bodily x)
    : moved soul ∧ bodily soul := by
  classical
  have changing : moved soul := by
    by_contra h
    exact animal.2 (constancy _ animal.1 h)
  exact ⟨changing,classification _ changing⟩

/-- ST I. 75.1, arg. 2 The objector’s account of likeness. -/
theorem knowledge_of_a_body_requires_a_bodily_knower_if_cognitive_likeness_can_belong_only_to_something_bodily
    (Person Kind : Type)
    (knower : Person)
    (stone : Kind)
    (bodily : Person → Prop)
    (material : Kind → Prop)
    (knows resembles : Person → Kind → Prop)
    (fact : knows knower stone ∧ material stone)
    (likeness : ∀ x y, knows x y → resembles x y)
    (restriction : ∀ x y, material y → resembles x y → bodily x)
    : resembles knower stone ∧ bodily knower := by
  have h := likeness _ _ fact.1
  exact ⟨h,restriction _ _ fact.2 h⟩

/-- ST I. 75.1, arg. 3 Whether motion requires bodily touch. -/
theorem the_objection_from_contact_requires_the_major_premise_that_every_moving_contact_is_bodily
    (Kind : Type)
    (soul organ : Kind)
    (moves touches : Kind → Kind → Prop)
    (body : Kind → Prop)
    (motion : moves soul organ)
    (contact : ∀ x y, moves x y → touches x y)
    (physical : ∀ x y, touches x y → body x ∧ body y)
    : touches soul organ ∧ body soul ∧ body organ := by
  have h := contact _ _ motion
  exact ⟨h,physical _ _ h⟩

/-- ST I. 75.1, s. c. Augustine’s restricted comparison. -/
theorem augustines_comparative_simplicity_of_the_unextended_soul_is_compatible_with_varied_affections_and_change
    (Kind : Type)
    (soul : Kind)
    (created mutable absolutelySimple unextended : Kind → Prop)
    (creature : created soul)
    (withoutBulk : unextended soul)
    (change : ∀ x, created x → mutable x)
    (divineRule : ∀ x, absolutelySimple x → ¬ mutable x)
    : (unextended soul ∧ mutable soul ∧ ¬ absolutelySimple soul) ∧ ¬ (∀ x, unextended x → absolutelySimple x) := by
  have h := Lombard.the_universal_mutability_of_creatures_excludes_absolute_simplicity_even_in_an_unextended_creature soul created mutable absolutelySimple unextended creature withoutBulk change divineRule
  exact ⟨⟨h.2.1,change _ creature,h.2.2⟩,fun all => h.2.2 (all _ h.2.1)⟩

/-- ST I. 75.1, s. c. An impression in a small part. -/
theorem awareness_of_an_impression_in_one_part_can_belong_to_the_entire_soul_while_the_impression_remains_local
    (Kind Person : Type)
    (point elsewhere : Kind)
    (impression : Person)
    (wholeHere : Kind → Prop)
    (occurs : Kind → Person → Prop)
    (aware : Person → Prop)
    (whole : ∀ p, wholeHere p)
    (sensed : occurs point impression)
    (localOnly : ¬ occurs elsewhere impression)
    (perceiving : ∀ p x, wholeHere p → occurs p x → aware x)
    : (aware impression ∧ point ≠ elsewhere) ∧ ¬ (∀ x, aware x → (∀ p, occurs p x)) := by
  have h := Lombard.the_whole_souls_awareness_of_a_local_impression_need_not_extend_the_impression_to_every_bodily_part point elsewhere impression wholeHere occurs aware whole sensed localOnly perceiving
  exact ⟨⟨h.1,h.2.2⟩,fun all => h.2.1 (all _ h.1)⟩

/-- ST I. 75.1, co. An instrument of life and what makes it living. -/
theorem the_eye_and_heart_can_be_principles_of_living_operations_without_either_being_the_first_principle_of_life
    (Kind : Type)
    (eye heart soul : Kind)
    (instrument first : Kind → Prop)
    (organs : instrument eye ∧ instrument heart)
    (derivative : ∀ x, instrument x → ¬ first x)
    (origin : first soul)
    : (eye ≠ soul ∧ heart ≠ soul) ∧ ¬ (∀ x, instrument x → first x) := by
  have n := derivative _ organs.1
  exact ⟨⟨fun e => n (e ▸ origin),fun e => derivative _ organs.2 (e ▸ origin)⟩,fun all => n (all _ organs.1)⟩

/-- ST I. 75.1, co. A body as such and a body of a given kind. -/
theorem an_inanimate_body_tests_the_claim_that_body_as_such_can_be_the_first_actuality_making_bodies_live
    (Kind : Type)
    (soul stone livingBody : Kind)
    (bodily lives first actualizedBySoul : Kind → Prop)
    (origin : first soul)
    (inanimate : bodily stone ∧ ¬ lives stone)
    (asBody : ∀ x, first x → bodily x → (∀ y, bodily y → lives y))
    (organism : bodily livingBody ∧ actualizedBySoul livingBody)
    (actual : ∀ x, actualizedBySoul x → lives x)
    : (¬ bodily soul ∧ lives livingBody ∧ ¬ lives stone) ∧ ¬ (∀ x, bodily x → lives x) := by
  have nonbody := a_body_is_not_the_first_principle_of_life_as_body Kind soul stone bodily lives first origin inanimate.1 inanimate.2 asBody
  exact ⟨⟨nonbody,actual _ organism.2,inanimate.2⟩,fun all => inanimate.2 (all _ inanimate.1)⟩

/-- ST I. 75.1, ad 1 Three ways of being a mover. -/
theorem being_moved_incidentally_distinguishes_the_animal_soul_from_an_unmoved_source_and_a_body_moved_in_itself
    (Kind : Type)
    (source soul body : Kind)
    (perSe incidentally : Kind → Prop)
    (unmoved : ¬ perSe source ∧ ¬ incidentally source)
    (carried : ¬ perSe soul ∧ incidentally soul)
    (mobile : perSe body)
    : (source ≠ soul ∧ soul ≠ body ∧ source ≠ body) ∧ ¬ (∀ x, incidentally x → perSe x) := by
  exact ⟨⟨fun e => unmoved.2 (e ▸ carried.2),fun e => carried.1 (e ▸ mobile),fun e => unmoved.1 (e ▸ mobile)⟩,fun all => carried.1 (all _ carried.2)⟩

/-- ST I. 75.1, ad 2 A likeness in potency. -/
theorem the_pupil_can_receive_a_colour_with_no_such_colour_actual_in_it_before_seeing
    (Kind : Type)
    (hue : Kind)
    (canReceive actualBefore perceived : Kind → Prop)
    (clear : ¬ actualBefore hue)
    (reception : canReceive hue)
    (vision : perceived hue)
    : (canReceive hue ∧ perceived hue ∧ ¬ actualBefore hue) ∧ ¬ (∀ x, canReceive x → actualBefore x) := by
  exact ⟨⟨reception,vision,clear⟩,fun all => clear (all _ reception)⟩

/-- ST I. 75.1, ad 3 Contact of quantity and contact of power. -/
theorem contact_by_a_power_moving_a_body_does_not_require_the_mover_to_share_its_dimensions
    (Kind : Type)
    (organ : Kind)
    (moves effective geometric : Kind → Prop)
    (activity : moves organ)
    (reaches : ∀ x, moves x → effective x)
    (noSurface : ¬ geometric organ)
    : (effective organ ∧ ¬ geometric organ) ∧ ¬ (∀ x, effective x → geometric x) := by
  have touch := reaches _ activity
  exact ⟨⟨touch,noSurface⟩,effective_contact_with_a_place_can_obtain_without_dimensional_contact Kind organ effective geometric touch noSurface⟩

end Aquinas.Prima
