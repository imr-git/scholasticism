import Scholasticism.Aquinas.SupplementSubtletyAndDimension
import Scholasticism.Aquinas.TertiaEucharisticAccidents

namespace Aquinas.Supplement

/-- ST Suppl. 83.3, arg. 1 The proposed contradiction in colocation. -/
theorem two_identifications_with_one_dimensional_token_force_identity_under_the_objections_individuation_rule
    (Person Kind : Type)
    (first second : Person)
    (placeDimension : Kind)
    (own : Person → Kind)
    (commonFirst : own first = placeDimension)
    (commonSecond : own second = placeDimension)
    (uniqueSubject : ∀ x y, own x = own y → x = y)
    : first = second := uniqueSubject _ _ (commonFirst.trans commonSecond.symm)

/-- ST Suppl. 83.3, arg. 2 Two straight lines between the same endpoints?. -/
theorem uniqueness_of_a_geometric_segment_reaches_material_lines_only_if_the_endpoint_map_is_injective_on_them
    (Person Kind : Type)
    (first second : Person)
    (endpoints : Person → Kind)
    (geometricReading : ∀ x y, endpoints x = endpoints y → x = y)
    : ¬ (endpoints first = endpoints second ∧ first ≠ second) := fun h => h.2 (geometricReading _ _ h.1)

/-- ST Suppl. 83.3, arg. 3 The smaller body inside the larger. -/
theorem failure_of_a_proper_place_follows_only_if_no_bounding_surface_can_be_designated
    (Kind : Type)
    (small : Kind)
    (marked hasProperPlace : Kind → Prop)
    (unmarked : ¬ marked small)
    (requirement : ∀ b, hasProperPlace b → marked b)
    : ¬ hasProperPlace small := fun h => unmarked (requirement _ h)

/-- ST Suppl. 83.3, arg. 4 Can the roles of bodies and places be interchanged?. -/
theorem transferring_impossibility_from_bilocation_to_colocation_requires_a_symmetry_principle
    (bilocation colocation : Prop)
    (singleSite : ¬ bilocation)
    (symmetry : colocation → bilocation)
    : ¬ colocation := fun h => singleSite (symmetry h)

/-- ST Suppl. 83.3, s. c. 1 The contrary from the virginal birth. -/
theorem an_unbroken_enclosure_and_a_passage_within_it_supply_the_nativity_argument_only_with_the_route_premise
    (intact passage coincides : Prop)
    (nativity : intact ∧ passage)
    (route : intact → passage → coincides)
    : coincides := route nativity.1 nativity.2

/-- ST Suppl. 83.3, s. c. 2 The contrary from the closed doors. -/
theorem the_closed_doors_account_furnishes_the_same_modal_witness_under_its_reading_of_the_route
    (Kind : Type)
    (event : Kind)
    (shut appears sharesSite : Kind → Prop)
    (john : shut event ∧ appears event)
    (interpretation : ∀ e, shut e → appears e → sharesSite e)
    : ∃ e, sharesSite e := ⟨event,interpretation _ john.1 john.2⟩

/-- ST Suppl. 83.3, co. First and secondary causes. -/
theorem preservation_of_being_without_its_ordinary_secondary_support_has_the_eucharistic_example_as_a_witness
    (Kind : Type)
    (species : Kind)
    (sustained hasBeing inheres : Kind → Prop)
    (divine : sustained species)
    (efficacy : ∀ k, sustained k → hasBeing k)
    (change : ¬ inheres species)
    : (∃ k, hasBeing k ∧ ¬ inheres k) ∧ ¬ (∀ k, hasBeing k → inheres k) := by
  have h := Aquinas.Tertia.preservation_by_a_first_cause_need_not_require_the_ordinary_secondary_subject Kind species sustained hasBeing inheres divine efficacy change
  exact ⟨⟨species,h⟩,fun universal => h.2 (universal _ h.1)⟩

/-- A material subject and its site are distinct coordinates in the model of 83.3. -/
def subjectAtSite (subject site : Nat) : Nat × Nat := (subject, site)

def siteOfOccurrence (occurrence : Nat × Nat) : Nat := occurrence.2

/-- ST Suppl. 83.3, co. What the miracle must preserve. -/
theorem distinct_preserved_subjects_can_share_a_site_in_a_model_that_separates_subject_from_position
    (a b site : Nat)
    (distinct : a ≠ b)
    : subjectAtSite a site ≠ subjectAtSite b site ∧ siteOfOccurrence (subjectAtSite a site) = siteOfOccurrence (subjectAtSite b site) := ⟨fun h => distinct (congrArg Prod.fst h),rfl⟩

/-- ST Suppl. 83.3, ad 1 The alleged extra dimensions of the place. -/
theorem congruence_with_one_measure_gives_equal_extents_without_identifying_the_material_subjects
    (a b site : Nat)
    (subjects : a ≠ b)
    : siteOfOccurrence (subjectAtSite a site) = siteOfOccurrence (subjectAtSite b site) ∧ subjectAtSite a site ≠ subjectAtSite b site := by
  have h := distinct_preserved_subjects_can_share_a_site_in_a_model_that_separates_subject_from_position a b site subjects
  exact ⟨h.2,h.1⟩

/-- A geometric mark on a particular body, retaining its carrier as well as its geometric trace. -/
def materialMark (carrier startPoint endPoint : Nat) : Nat × (Nat × Nat) :=
  (carrier, startPoint, endPoint)
def geometricTrace (mark : Nat × (Nat × Nat)) : Nat × Nat := mark.2

/-- ST Suppl. 83.3, ad 2 Abstract geometry and its material occurrences. -/
theorem one_geometric_trace_can_have_two_material_carriers_without_two_different_geometric_segments
    (first second startPoint endPoint : Nat)
    (carriers : first ≠ second)
    : geometricTrace (materialMark first startPoint endPoint) = geometricTrace (materialMark second startPoint endPoint) ∧ materialMark first startPoint endPoint ≠ materialMark second startPoint endPoint := ⟨rfl,fun h => carriers (congrArg Prod.fst h)⟩

/-- ST Suppl. 83.3, ad 3 A surface designated by contact. -/
theorem contact_with_the_smaller_bodys_limits_can_mark_a_proper_boundary_in_the_larger
    (Kind : Type)
    (small large : Kind)
    (boundsByContact proper : Kind → Kind → Prop)
    (contact : boundsByContact large small)
    (place : ∀ l s, boundsByContact l s → proper l s)
    : ∃ l, proper l small := ⟨large,place _ _ contact⟩

/-- ST Suppl. 83.3, ad 4 Indivision in itself and distinction from another. -/
theorem a_single_valued_site_for_each_body_is_compatible_with_two_distinct_bodies_at_one_site
    (a b site otherSite : Nat)
    (differentBodies : a ≠ b)
    (differentSites : site ≠ otherSite)
    : subjectAtSite a site ≠ subjectAtSite b site ∧ siteOfOccurrence (subjectAtSite a site) = siteOfOccurrence (subjectAtSite b site) ∧ ¬ (siteOfOccurrence (subjectAtSite a site) = site ∧ siteOfOccurrence (subjectAtSite a site) = otherSite) := by
  have h := distinct_preserved_subjects_can_share_a_site_in_a_model_that_separates_subject_from_position a b site differentBodies
  exact ⟨h.1,h.2,fun p => differentSites (p.1.symm.trans p.2)⟩

/-- ST Suppl. 83.3, ad 4 The Eucharistic qualification. -/
theorem sacramental_presence_cannot_supply_the_counterexample_of_a_second_local_site
    (Kind : Type)
    (christ : Kind)
    (underSpecies locallyCircumscribed throughOwnDimensions : Kind → Prop)
    (sacrament : underSpecies christ)
    (mode : ∀ k, underSpecies k → ¬ throughOwnDimensions k)
    (circumscription : ∀ k, locallyCircumscribed k → throughOwnDimensions k)
    : underSpecies christ ∧ ¬ locallyCircumscribed christ := ⟨sacrament,Aquinas.Tertia.substantial_presence_under_anothers_dimensions_is_distinct_from_local_circumscription Kind christ underSpecies locallyCircumscribed throughOwnDimensions sacrament mode circumscription⟩

/-- ST Suppl. 83.4, arg. 1 From an ordinary body to a glorious body. -/
theorem the_resistance_argument_needs_a_threshold_rule_linking_easier_passage_to_actual_colocation
    (lesserResistance greaterResistance force : Nat)
    (ordering : lesserResistance ≤ greaterResistance)
    (passesHarder : greaterResistance ≤ force)
    : lesserResistance ≤ force := Nat.le_trans ordering passesHarder

/-- ST Suppl. 83.4, arg. 2 Greater and lesser subtlety within glory. -/
theorem ranking_two_glorious_bodies_does_not_alone_establish_the_premise_that_their_sites_can_coincide
    (higher lower : Nat)
    (crossing : Nat → Nat → Prop)
    (subtler : lower < higher)
    (proposedCriterion : ∀ a b, b < a → crossing a b)
    : crossing higher lower := proposedCriterion _ _ subtler

/-- ST Suppl. 83.4, arg. 3 Travel through the glorified heavens. -/
theorem the_heavens_example_requires_the_same_sense_of_glorified_for_the_sky_and_for_a_saint
    (Kind : Type)
    (heaven saint : Kind)
    (partakes endowed : Kind → Prop)
    (sharesSite : Kind → Kind → Prop)
    (sky : partakes heaven ∧ sharesSite saint heaven)
    (assimilation : ∀ k, partakes k → endowed k)
    (person : endowed saint)
    : ∃ a b, endowed a ∧ endowed b ∧ sharesSite a b := ⟨saint,heaven,person,assimilation _ sky.1,sky.2⟩

/-- ST Suppl. 83.4, s. c. 1 How far does resemblance to spirit extend?. -/
theorem the_contrarys_comparison_with_angels_requires_a_common_location_rule
    (Kind : Type)
    (first second : Kind)
    (likeSpirit : Kind → Prop)
    (shares : Kind → Kind → Prop)
    (similar : likeSpirit first ∧ likeSpirit second)
    (comparison : ∀ a b, likeSpirit a → likeSpirit b → ¬ shares a b)
    : ¬ shares first second := comparison _ _ similar.1 similar.2

/-- ST Suppl. 83.4, s. c. 2 Penetration as an alleged indignity. -/
theorem the_dignity_argument_depends_on_counting_penetration_as_a_defect
    (Kind : Type)
    (first : Kind)
    (shared penetrated undignified : Kind → Prop)
    (purity : ¬ undignified first)
    (penetration : ∀ k, shared k → penetrated k)
    (indignity : ∀ k, penetrated k → undignified k)
    : ¬ shared first := fun h => purity (indignity _ (penetration _ h))

/-- ST Suppl. 83.4, co. Possibility, fitting order and actual occurrence. -/
theorem the_possibility_of_colocation_by_divine_power_does_not_imply_its_actual_occurrence_between_the_blessed
    (possible actual preservesOrder willsConflict : Prop)
    (power : possible)
    (order : preservesOrder)
    (requirement : actual → ¬ preservesOrder)
    (peace : ¬ willsConflict)
    (opposed : actual → willsConflict)
    : possible ∧ (preservesOrder ∧ ¬ actual) ∧ (¬ willsConflict ∧ ¬ actual) := ⟨power,⟨order,fun h => requirement h order⟩,⟨peace,fun h => peace (opposed h)⟩⟩

/-- ST Suppl. 83.4, ad 1 Why the ranking cannot be applied. -/
theorem a_divine_cause_for_passing_an_ordinary_body_leaves_the_objections_intrinsic_premise_false
    (intrinsicPower keepsDimension ordinarySharing divineAssistance passage : Prop)
    (integrity : keepsDimension)
    (exclusion : keepsDimension → ¬ ordinarySharing)
    (attribution : intrinsicPower → ordinarySharing)
    (witness : divineAssistance ∧ (divineAssistance → passage))
    : ¬ intrinsicPower ∧ passage := preservation_of_dimensional_exclusion_does_not_assign_an_extraordinary_colocation_to_the_gift_of_subtlety _ _ _ _ _ integrity exclusion attribution witness

/-- ST Suppl. 83.4, ad 2 The second objection receives the same reply. -/
theorem comparing_two_degrees_does_not_restore_the_intrinsic_premise_rejected_in_the_first_reply
    (lower higher : Nat)
    (intrinsicPower keepsDimension ordinarySharing divineAssistance passage : Prop)
    (degrees : lower < higher)
    (integrity : keepsDimension)
    (exclusion : keepsDimension → ¬ ordinarySharing)
    (attribution : intrinsicPower → ordinarySharing)
    (witness : divineAssistance ∧ (divineAssistance → passage))
    : lower < higher ∧ ¬ intrinsicPower := ⟨degrees,(a_divine_cause_for_passing_an_ordinary_body_leaves_the_objections_intrinsic_premise_false _ _ _ _ _ integrity exclusion attribution witness).1⟩

/-- ST Suppl. 83.4, ad 3 Equivocation on glorious. -/
theorem the_renewed_sky_can_participate_in_glory_without_the_gifts_of_a_glorified_human_body
    (Kind : Type)
    (sky : Kind)
    (participates humanGift : Kind → Prop)
    (exampleSky : participates sky ∧ ¬ humanGift sky)
    : ¬ (∀ k, participates k → humanGift k) := fun h => exampleSky.2 (h _ exampleSky.1)

end Aquinas.Supplement
