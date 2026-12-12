import Scholasticism.Aquinas.TheAncestralConditionAndTheTitheOfLevi
import Scholasticism.Aquinas.TheLivingAtTheComingAndTheTwoBirths

namespace Aquinas.MaterialDescentAndTheActiveLineOfGeneration

/-- I-II.81.4, arg. 1. The objection abstracts the time and place of separation from the formation by generation described in the ordinary gloss on Genesis 4:1. -/
theorem the_genesis_gloss_would_extend_to_every_formation_from_adams_flesh_if_separation_after_exile_were_sufficient_for_inherited_fault
    {P : Type}
    (formed : P)
    (separatedAfterExile inherited : P → Prop)
    (material : separatedAfterExile formed)
    (reading : ∀ p, separatedAfterExile p → inherited p) :
    inherited formed := reading _ material

/-- I-II.81.4, ad 1. Aquinas locates exile after the Fall and makes the active relation of generation a further requisite of transmission. The gloss gives the sequence of exile and generation. -/
theorem a_location_that_follows_adams_fault_cannot_alone_account_for_transmission_where_the_active_line_is_absent
    {P : Type}
    (formed : P)
    (afterExile activeLine inherited : P → Prop)
    (place : afterExile formed)
    (formation : ¬ activeLine formed)
    (condition : ∀ p, inherited p → activeLine p) :
    (afterExile formed ∧ ¬ inherited formed) ∧ ¬ (∀ p, afterExile p → inherited p) := by
  have n := fun h => formation (condition _ h)
  exact ⟨⟨place,n⟩,fun all => n (all _ place)⟩

/-- I-II.81.4, arg. 2. The objection takes the origin of the flesh and the transmission of the disorder as sufficient even under the stipulated alternative cause of formation. -/
theorem universal_disorder_of_the_available_flesh_entails_inheritance_in_the_person_formed_only_if_every_material_use_transmits_that_disorder
    {F P : Type}
    (flesh : F)
    (child : P)
    (disordered : F → Prop)
    (formedFrom : P → F → Prop)
    (contracts : P → Prop)
    (material : formedFrom child flesh)
    (condition : ∀ f, disordered f)
    (transfer : ∀ p f, formedFrom p f → disordered f → contracts p) :
    contracts child := transfer _ _ material (condition _)

/-- I-II.81.4, ad 2. The reply distinguishes being used as the material from being the active principle in generation. The hypothetical case has the first property. -/
theorem flesh_that_only_supplies_matter_does_not_supply_the_active_relation_required_by_the_proposed_account
    {P : Type}
    (child : P)
    (suppliesMatter activeLine transmits : P → Prop)
    (matter : suppliesMatter child)
    (exception : ¬ activeLine child)
    (cause : ∀ p, transmits p → activeLine p) :
    (suppliesMatter child ∧ ¬ transmits child) ∧ ¬ (∀ p, suppliesMatter p → transmits p) := by
  have r := Aquinas.MoralOriginalTransmission.material_derivation_alone_is_insufficient_for_transmission suppliesMatter activeLine transmits child matter exception cause
  exact ⟨r,fun all => r.2 (all _ r.1)⟩

/-- I-II.81.4, arg. 3. The objection transfers the sense of having been in Adam from ordinary descendants to someone assumed merely to be made from human material. -/
theorem being_in_adam_can_entail_inheritance_for_the_hypothetical_person_only_if_the_relevant_kind_of_presence_is_already_established
    {P : Type}
    (person : P)
    (fromFlesh inAdam inherits : P → Prop)
    (formation : fromFlesh person)
    (inclusion : ∀ p, fromFlesh p → inAdam p)
    (transfer : ∀ p, inAdam p → inherits p) :
    inherits person := transfer _ (inclusion _ formation)

/-- I-II.81.4, ad 3. The reply uses Aquinas’s distinction of corpulent substance from seminal principle without implying that all flesh derived from an ancestor transmits fault. -/
theorem sharing_corporeal_substance_and_sharing_a_seminal_principle_are_two_distinguishable_senses_of_presence_in_an_ancestor
    {P : Type}
    (ordinary formed : P)
    (material seminal : P → Prop)
    (descent : material ordinary ∧ material formed)
    (principle : seminal ordinary ∧ ¬ seminal formed) :
    (material ordinary ∧ material formed ∧ ordinary ≠ formed) ∧ ¬ (∀ p, material p → seminal p) := ⟨⟨descent.1,descent.2,fun e => principle.2 (e ▸ principle.1)⟩,fun all => principle.2 (all _ descent.2)⟩

/-- I-II.81.4, s. c.. Augustine’s discussion of Hebrews 7 distinguishes the Levitical priest’s seminal presence from Christ’s material descent. Aquinas uses the latter distinction to test the case of a different active origin. -/
theorem the_augustinian_distinction_between_levis_and_christs_ancestral_presence_supplies_a_case_of_real_descent_without_seminal_inclusion
    {P : Type}
    (levi christ : P)
    (lineage seminal tithed subordinate : P → Prop)
    (common : lineage levi ∧ lineage christ)
    (levite : seminal levi)
    (exception : ¬ seminal christ)
    (need : ∀ p, tithed p → seminal p)
    (attribution : ∀ p, lineage p → seminal p → tithed p)
    (priestly : ∀ p, tithed p → subordinate p) :
    (subordinate levi ∧ lineage christ ∧ ¬ seminal christ) ∧ ¬ (∀ p, lineage p → tithed p) := by
  have r := Aquinas.TheAncestralConditionAndTheTitheOfLevi.the_levitical_tithe_and_the_priesthood_of_melchizedek_require_more_than_christs_descent_from_abraham levi christ lineage seminal tithed subordinate common levite exception need attribution priestly
  exact ⟨⟨r.1.1,common.2,exception⟩,r.2⟩

/-- I-II.81.4, co.. Aquinas uses the hand moved from without to test the role of the mover in the preceding member analogy. He applies the same condition of determination by the appropriate source to an assumed extraordinary formation. -/
theorem a_hand_moved_by_an_external_source_and_human_material_formed_through_a_different_active_origin_test_the_scope_of_attribution
    {E : Type}
    (hand formation : E)
    (material dependsOnRelevantMover attributed : E → Prop)
    (cases : (material hand ∧ ¬ dependsOnRelevantMover hand) ∧ (material formation ∧ ¬ dependsOnRelevantMover formation))
    (scope : ∀ e, attributed e → dependsOnRelevantMover e) :
    (¬ attributed hand ∧ ¬ attributed formation) ∧ ¬ (∀ e, material e → attributed e) := by
  have h := fun a => cases.1.2 (scope _ a)
  have f := fun a => cases.2.2 (scope _ a)
  exact ⟨⟨h,f⟩,fun all => f (all _ cases.2.1)⟩

end Aquinas.MaterialDescentAndTheActiveLineOfGeneration
