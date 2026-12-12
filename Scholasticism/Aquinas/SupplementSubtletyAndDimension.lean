import Scholasticism.Aquinas.SupplementObjectsOfSense
import Scholasticism.Aquinas.Genesis

namespace Aquinas.Supplement

/-- ST Suppl. 83.1, arg. 1 The condemned comparison with wind. -/
theorem exceeding_every_natural_rarity_would_place_a_glorious_body_beyond_air_if_the_gift_were_rarefaction
    (glorious air naturalMaximum : Nat)
    (natural : air ≤ naturalMaximum)
    (surpasses : naturalMaximum < glorious)
    : air < glorious := Nat.lt_of_le_of_lt natural surpasses

/-- ST Suppl. 83.1, arg. 2 Subtlety as an elemental quality. -/
theorem moderation_in_elemental_qualities_restricts_subtlety_only_under_the_elemental_reading
    (Kind : Type)
    (subtlety : Kind)
    (elemental : Kind → Prop)
    (now later : Kind → Nat)
    (classed : elemental subtlety)
    (moderation : ∀ k, elemental k → later k ≤ now k)
    : ¬ now subtlety < later subtlety := Nat.not_lt_of_ge (moderation _ classed)

/-- ST Suppl. 83.1, arg. 3 The measure of rarefaction. -/
theorem an_unchanged_amount_of_material_in_an_unchanged_volume_gives_an_unchanged_density_comparison
    (oldMatter newMatter oldVolume newVolume : Nat)
    (material : newMatter = oldMatter)
    (dimensions : newVolume = oldVolume)
    : ¬ newMatter * oldVolume < oldMatter * newVolume := by rw [material,dimensions]; exact Nat.lt_irrefl _

/-- ST Suppl. 83.1, s. c. 1 The sense of spiritual in 1 Corinthians. -/
theorem pauls_spiritual_body_can_receive_a_spiritual_predication_through_its_relation_to_spirit
    (Kind : Type)
    (body : Kind)
    (spiritual likeSpirit participates : Kind → Prop)
    (paul : spiritual body)
    (likeness : ∀ k, spiritual k → likeSpirit k)
    (attribution : ∀ k, likeSpirit k → participates k)
    : likeSpirit body ∧ participates body := ⟨likeness _ paul,attribution _ (likeness _ paul)⟩

/-- ST Suppl. 83.1, s. c. 2 An ordered argument from excellence. -/
theorem maximal_nobility_forbids_a_strictly_subtler_rival_if_greater_subtlety_strictly_increases_nobility
    (Kind : Type)
    (body : Kind)
    (subtle noble : Kind → Nat)
    (maximal : ∀ x, noble x ≤ noble body)
    (order : ∀ x y, subtle x < subtle y → noble x < noble y)
    : ∀ x, ¬ subtle body < subtle x := fun x h => Nat.not_lt_of_ge (maximal x) (order _ _ h)

/-- Passage along an opening, considering only the two transverse extents. -/
def fitsCrossSection (_longitudinal width depth apertureWidth apertureDepth : Nat) : Prop :=
  width ≤ apertureWidth ∧ depth ≤ apertureDepth

/-- ST Suppl. 83.1, co. From penetration to other senses of subtlety. -/
theorem a_common_cross_section_allows_different_lengths_under_the_articles_geometric_example
    (firstLength secondLength width depth openingWidth openingDepth : Nat)
    (narrow : width ≤ openingWidth ∧ depth ≤ openingDepth)
    (longer : firstLength < secondLength)
    : fitsCrossSection firstLength width depth openingWidth openingDepth ∧ fitsCrossSection secondLength width depth openingWidth openingDepth ∧ firstLength ≠ secondLength := ⟨narrow,narrow,Nat.ne_of_lt longer⟩

/-- ST Suppl. 83.1, co. Why body cannot turn into spirit. -/
theorem the_absence_of_shared_matter_excludes_a_substantial_conversion_under_the_sources_conversion_principle
    (Kind : Type)
    (body spirit : Kind)
    (sharedMatter convertible : Kind → Kind → Prop)
    (distinctOrders : ¬ sharedMatter body spirit)
    (change : ∀ x y, convertible x y → sharedMatter x y)
    : ¬ convertible body spirit := fun h => distinctOrders (change _ _ h)

/-- ST Suppl. 83.1, co. Resurrection of a human subject. -/
theorem elimination_of_the_body_would_fail_the_human_composite_condition_for_resurrection
    (returnsHuman retainsBody converted : Prop)
    (identity : returnsHuman → retainsBody)
    (conversion : converted → ¬ retainsBody)
    : ¬ (returnsHuman ∧ converted) := fun h => conversion h.2 (identity h.1)

/-- ST Suppl. 83.1, co. The parallel Pauline expressions. -/
theorem the_same_literal_conversion_rule_for_both_of_pauls_adjectives_yields_an_unaccepted_conversion_into_soul
    (animalBody uniformReading convertedToSoul : Prop)
    (wording : animalBody)
    (parallel : uniformReading → animalBody → convertedToSoul)
    (remainsBody : ¬ convertedToSoul)
    : ¬ uniformReading := fun h => remainsBody (parallel h wording)

/-- ST Suppl. 83.1, co. Christ’s palpable flesh and bones. -/
theorem the_palpable_flesh_of_the_exemplar_conflicts_with_the_windlike_condition
    (Kind : Type)
    (christ : Kind)
    (risen fleshed windlike : Kind → Prop)
    (gospel : risen christ ∧ fleshed christ)
    (rarity : ∀ x, windlike x → ¬ fleshed x)
    : ¬ (∀ x, risen x → windlike x) := fun h => rarity _ (h _ gospel.1) gospel.2

/-- ST Suppl. 83.1, co. Applying the preceding treatment of a fifth body. -/
theorem the_earlier_exclusion_of_a_celestial_constituent_also_blocks_a_celestial_source_of_subtlety
    (celestial dominant sourceOfGift : Prop)
    (composition : ¬ celestial)
    (causation : sourceOfGift → dominant)
    (condition : dominant → celestial)
    : ¬ sourceOfGift := the_fifth_body_explanation_requires_a_constituent_excluded_by_the_authors_account_of_human_composition celestial dominant sourceOfGift composition causation condition

/-- ST Suppl. 83.1, co. A supposed fifth element and the measure of the whole. -/
theorem increasing_celestial_matter_at_fixed_total_requires_a_decrease_in_elemental_matter
    (oldCelestial newCelestial oldElements newElements : Nat)
    (moreCelestial : oldCelestial < newCelestial)
    (sameTotal : oldCelestial + oldElements = newCelestial + newElements)
    : newElements < oldElements := by omega

/-- ST Suppl. 83.1, co. Subtlety as the perfection of a body under its form. -/
theorem spiritual_subjection_as_to_being_precedes_the_souls_use_of_the_body_as_mover
    (Kind : Type)
    (body : Kind)
    (actsAsInstrument formedBySoul corporeal : Kind → Prop)
    (instrument : actsAsInstrument body)
    (order : ∀ x, actsAsInstrument x → formedBySoul x)
    (formalBeing : ∀ x, formedBySoul x → corporeal x)
    : formedBySoul body ∧ corporeal body := ⟨order _ instrument,formalBeing _ (order _ instrument)⟩

/-- ST Suppl. 83.1, ad 1 One response to the three objections. -/
theorem unchanged_physical_density_does_not_imply_unchanged_perfection_under_the_form
    (first later : Nat)
    (density formalPerfection : Nat → Nat)
    (sameDensity : density first = density later)
    (completed : formalPerfection first < formalPerfection later)
    : ¬ (∀ x y, density x = density y → formalPerfection x = formalPerfection y) := fun h => Nat.ne_of_lt completed (h _ _ sameDensity)

/-- ST Suppl. 83.2, arg. 1 An inference from conformity to Christ. -/
theorem the_closed_doors_example_requires_an_attribution_of_the_miracle_to_an_intrinsic_gift
    (Kind : Type)
    (christ : Kind)
    (passes hasPower : Kind → Prop)
    (event : passes christ)
    (intrinsic : passes christ → hasPower christ)
    (conformity : ∀ x, hasPower christ → hasPower x)
    : ∀ x, hasPower x := fun x => conformity x (intrinsic event)

/-- ST Suppl. 83.2, arg. 2 The sunbeam comparison. -/
theorem the_comparison_with_solar_rays_depends_on_classifying_the_ray_as_a_body
    (Kind : Type)
    (ray glorious : Kind)
    (body canShare : Kind → Prop)
    (noble : Kind → Nat)
    (solar : body ray ∧ canShare ray)
    (rank : noble ray ≤ noble glorious)
    (transfer : ∀ x y, body x → canShare x → noble x ≤ noble y → canShare y)
    : canShare glorious := transfer _ _ solar.1 solar.2 rank

/-- ST Suppl. 83.2, arg. 3 The firm heaven in Job. -/
theorem ascending_past_an_indivisible_sphere_requires_more_than_the_absence_of_a_natural_route
    (ascends divides intrinsicPassage : Prop)
    (ascent : ascends)
    (alternatives : ascends → divides ∨ intrinsicPassage)
    (firmness : ¬ divides)
    : intrinsicPassage := (alternatives ascent).resolve_left firmness

/-- ST Suppl. 83.2, arg. 4 An argument from freedom of motion. -/
theorem freedom_from_imprisonment_yields_intrinsic_passage_only_if_a_natural_barrier_can_otherwise_confine
    (barrier lacksPower confined : Prop)
    (obstacle : barrier)
    (enclosure : barrier → lacksPower → confined)
    (free : ¬ confined)
    : ¬ lacksPower := fun h => free (enclosure obstacle h)

/-- ST Suppl. 83.2, arg. 5 Points of contact and extended bodies. -/
theorem sharing_a_boundary_does_not_by_itself_give_a_shared_interior_point
    (left joint right x : Nat)
    (first : left ≤ x ∧ x ≤ joint)
    (second : joint ≤ x ∧ x ≤ right)
    : x = joint := by omega

/-- ST Suppl. 83.2, s. c. 1 Boethius on number and accidents. -/
theorem individuating_by_place_would_make_bodily_colocation_incompatible_with_numerical_distinction
    (Kind : Type)
    (first second : Kind)
    (site : Kind → Nat)
    (body : Kind → Prop)
    (bodies : body first ∧ body second)
    (uniqueness : ∀ a b, body a → body b → site a = site b → a = b)
    (different : first ≠ second)
    : site first ≠ site second := fun h => different (uniqueness _ _ bodies.1 bodies.2 h)

/-- ST Suppl. 83.2, s. c. 2 A claim attributed to certain authors. -/
theorem the_angelic_argument_is_conditional_on_a_disputed_account_of_individuation_by_place
    (angelicRequirement bodilyRequirement distinct colocal : Prop)
    (opinion : angelicRequirement)
    (stronger : angelicRequirement → bodilyRequirement)
    (location : bodilyRequirement → distinct → ¬ colocal)
    : distinct → ¬ colocal := location (stronger opinion)

/-- ST Suppl. 83.2, co. Filling a place belongs to bodily integrity. -/
theorem a_sensible_body_still_fills_its_place_after_the_defect_in_its_subjection_to_form_is_removed
    (Kind : Type)
    (body : Kind)
    (palpable sensible : Kind → Prop)
    (emptyPlace : Prop)
    (luke : palpable body)
    (sensation : ∀ x, palpable x → sensible x)
    (voidRule : emptyPlace → (∀ x, ¬ sensible x))
    : sensible body ∧ ¬ emptyPlace := ⟨sensation _ luke,fun h => voidRule h body (sensation _ luke)⟩

/-- ST Suppl. 83.2, co. Why the two predicates have different extensions. -/
theorem absence_of_filling_does_not_entail_absence_of_spatial_exclusion_if_separated_dimensions_supply_a_counterexample
    (Kind : Type)
    (dimension : Kind)
    (fills distinguishesSites : Kind → Prop)
    (abstraction : ¬ fills dimension ∧ distinguishesSites dimension)
    : ¬ (∀ k, ¬ fills k → ¬ distinguishesSites k) := fun h => h _ abstraction.1 abstraction.2

/-- ST Suppl. 83.2, co. Dimensional quantity and the position of parts. -/
theorem placing_two_positive_lengths_end_to_end_gives_strictly_more_length_than_identifying_their_positions
    (first nextLength : Nat)
    (positive : 0 < nextLength)
    : first < first + nextLength ∧ first + nextLength ≠ first := by omega

/-- ST Suppl. 83.2, co. Natural dimensions and an extraordinary divine act. -/
theorem preservation_of_dimensional_exclusion_does_not_assign_an_extraordinary_colocation_to_the_gift_of_subtlety
    (intrinsicPower keepsDimension ordinarySharing divineAssistance passage : Prop)
    (integrity : keepsDimension)
    (exclusion : keepsDimension → ¬ ordinarySharing)
    (attribution : intrinsicPower → ordinarySharing)
    (gift : divineAssistance ∧ (divineAssistance → passage))
    : ¬ intrinsicPower ∧ passage := ⟨fun h => exclusion integrity (attribution h),gift.2 gift.1⟩

/-- ST Suppl. 83.2, ad 1 The closed doors and the virginal birth. -/
theorem miraculous_passage_despite_ordinary_exclusion_does_not_make_it_an_intrinsic_effect_of_the_body
    (intrinsicPower keepsDimension ordinarySharing divineAssistance passage : Prop)
    (integrity : keepsDimension)
    (exclusion : keepsDimension → ¬ ordinarySharing)
    (attribution : intrinsicPower → ordinarySharing)
    (witness : divineAssistance ∧ (divineAssistance → passage))
    : passage ∧ ¬ intrinsicPower := by
  have h := preservation_of_dimensional_exclusion_does_not_assign_an_extraordinary_colocation_to_the_gift_of_subtlety _ _ _ _ _ integrity exclusion attribution witness
  exact ⟨h.2,h.1⟩

/-- ST Suppl. 83.2, ad 2 The reply’s cross-reference to light. -/
theorem the_treatment_of_light_in_the_first_part_rules_out_the_solar_ray_as_the_required_second_body
    (Person Kind : Type)
    (light air : Person)
    (region : Kind)
    (occupies : Person → Kind → Prop)
    (body : Person → Prop)
    (medium : body air)
    (distinct : light ≠ air)
    (coexistence : occupies light region ∧ occupies air region)
    (exclusion : ∀ a b r, body a → body b → occupies a r → occupies b r → a = b)
    : body air ∧ ¬ body light := ⟨medium,Aquinas.Prima.light_and_air_in_a_common_place Person Kind light air region occupies body medium distinct coexistence exclusion⟩

/-- ST Suppl. 83.2, ad 3 The intact sphere and the assisted ascent. -/
theorem divine_assistance_supplies_a_route_through_an_undivided_heaven_without_intrinsic_interpenetration
    (sphereDivided aided crosses intrinsic : Prop)
    (sphere : ¬ sphereDivided)
    (assistance : aided ∧ (aided → crosses))
    (ordinaryLimit : ¬ intrinsic)
    : crosses ∧ ¬ (sphereDivided ∨ intrinsic) := ⟨assistance.2 assistance.1,fun h => h.elim sphere ordinaryLimit⟩

/-- ST Suppl. 83.2, ad 4 Freedom from confinement. -/
theorem an_available_divine_means_of_exit_blocks_confinement_without_supposing_a_natural_passage
    (Kind : Type)
    (willExit aid exit confined : Kind → Prop)
    (divine : ∀ k, willExit k → aid k)
    (effect : ∀ k, aid k → exit k)
    (confinement : ∀ k, confined k → ¬ exit k)
    : ∀ k, willExit k → ¬ confined k := fun k h v => confinement k v (effect k (divine k h))

/-- ST Suppl. 83.2, ad 5 The common terminus of contiguous places. -/
theorem distinct_adjacent_bodies_can_have_one_common_boundary_without_sharing_their_interiors
    (left joint right : Nat)
    (order : left < joint ∧ joint < right)
    : (left ≤ joint ∧ joint ≤ right) ∧ (∀ x, (left ≤ x ∧ x < joint) → ¬ (joint ≤ x ∧ x ≤ right)) := by
  refine ⟨⟨Nat.le_of_lt order.1,Nat.le_of_lt order.2⟩,?_⟩
  intro x hx both
  have edge := sharing_a_boundary_does_not_by_itself_give_a_shared_interior_point left joint right x ⟨hx.1,Nat.le_of_lt hx.2⟩ both
  exact Nat.ne_of_lt hx.2 edge

end Aquinas.Supplement
