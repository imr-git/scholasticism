import Scholasticism.Aquinas.Names
import Scholasticism.Aquinas.ActualDivisionAndThePresenceOfBodilyDimensions

namespace Aquinas.PlaceMovementAndTheCessationOfARelation

/-- III.76.5, arg. 1. The objection moves from a boundary on the altar to being definitively or circumscriptively in place. Each technical mode would support the objection if the first step were granted. -/
theorem a_boundary_delimited_by_the_sign_would_give_local_presence_if_it_entailed_either_exclusive_location_or_circumscription
    {B : Type}
    (body : B)
    (boundedBySign exclusivelyHere circumscribed localPresence : B → Prop)
    (surfaceGiven : boundedBySign body)
    (alternatives : ∀ b, boundedBySign b → exclusivelyHere b ∨ circumscribed b)
    (first : ∀ b, exclusivelyHere b → localPresence b)
    (second : ∀ b, circumscribed b → localPresence b) :
    localPresence body := (alternatives _ surfaceGiven).elim (first _) (second _)

/-- III.76.5, ad 1. Aquinas rules out definitive presence by another altar and circumscriptive presence because the body is not measured there by its own dimensions. The limits of the consecrated species specify a distinct relation. -/
theorem multiple_altars_and_presence_under_anothers_dimensions_exclude_both_exclusive_and_circumscribed_location
    {P : Type}
    (altar secondAltar : P)
    (reallyPresent exclusivelyHere underForeign circumscribed throughOwn : P → Prop)
    (first : reallyPresent altar)
    (second : reallyPresent secondAltar)
    (different : secondAltar ≠ altar)
    (uniquePlace : exclusivelyHere altar → ∀ p, reallyPresent p → p = altar)
    (foreign : underForeign altar)
    (mode : ∀ p, underForeign p → ¬ throughOwn p)
    (localRule : ∀ p, circumscribed p → throughOwn p) :
    reallyPresent altar ∧ ¬ exclusivelyHere altar ∧ ¬ circumscribed altar := ⟨first,fun h => different (uniquePlace h _ second),Aquinas.Tertia.substantial_presence_under_anothers_dimensions_is_distinct_from_local_circumscription P altar underForeign circumscribed throughOwn foreign mode localRule⟩

/-- III.76.5, arg. 2. The objection combines occupied space with absence of bread substance. Its alternatives omit the proposal that the subsisting dimensions of the signs fill space. -/
theorem the_no_vacuum_argument_identifies_the_body_as_spatial_filler_only_if_the_species_cannot_fill_the_space
    {L : Type}
    (site : L)
    (emptyHere breadFills bodyFills : L → Prop)
    (occupied : ¬ emptyHere site)
    (change : ¬ breadFills site)
    (onlyOptions : ∀ l, ¬ emptyHere l → breadFills l ∨ bodyFills l) :
    bodyFills site := (onlyOptions _ occupied).resolve_left change

/-- III.76.5, ad 2. Aquinas attributes occupation of space to the species, either by dimensional nature or by the same exceptional condition that lets them subsist. This supplies a third term to the no-vacuum argument. -/
theorem the_dimensions_of_the_species_can_fill_the_place_without_making_the_body_its_spatial_filler
    {L : Type}
    (site : L)
    (speciesFill emptyHere bodyFills : L → Prop)
    (dimensions : speciesFill site)
    (occupied : ∀ l, speciesFill l → ¬ emptyHere l)
    (bodyMode : ¬ bodyFills site) :
    (¬ emptyHere site ∧ ¬ bodyFills site) ∧ ¬ (∀ l, ¬ emptyHere l → bodyFills l) := by
  have nonempty := occupied _ dimensions
  exact ⟨⟨nonempty,bodyMode⟩,fun h => bodyMode (h _ nonempty)⟩

/-- III.76.5, arg. 3. The objection treats the Aristotelian category where as covered by the earlier argument for the presence of bodily accidents. It assumes an unrestricted transfer of all such predicates. -/
theorem counting_where_as_an_accident_would_imply_local_presence_only_if_every_accident_were_transferred_to_the_sign
    {F : Type}
    (whereGiven : F)
    (accidental transferred : F → Prop)
    (category : accidental whereGiven)
    (unrestricted : ∀ f, accidental f → transferred f) :
    transferred whereGiven := unrestricted _ category

/-- III.76.5, ad 3. The earlier argument transfers intrinsic accidents by concomitance. Where depends on the containing place. This shows why that argument cannot directly transfer the external relation. -/
theorem a_relation_to_an_extrinsic_container_is_outside_the_rule_for_intrinsic_bodily_accidents
    {F : Type}
    (whereGiven : F)
    (accident intrinsic directlyCovered : F → Prop)
    (category : accident whereGiven)
    (extrinsic : ¬ intrinsic whereGiven)
    (scope : ∀ f, directlyCovered f → intrinsic f) :
    (accident whereGiven ∧ ¬ directlyCovered whereGiven) ∧ ¬ (∀ f, accident f → directlyCovered f) := by
  have outside : ¬ directlyCovered whereGiven := fun h => extrinsic (scope _ h)
  exact ⟨⟨category,outside⟩,fun h => outside (h _ category)⟩

/-- III.76.5, s. c.. The counterauthority appeals to Aristotle’s condition of equality between what is locally contained and its containing place. Inequality therefore excludes this local mode. -/
theorem a_body_larger_than_the_sign_cannot_be_spatially_commensurate_with_that_sign_on_the_physical_definition_of_place
    {Q : Type}
    (bodyMeasure placeMeasure : Q)
    (locallyContained : Prop)
    (unequal : bodyMeasure ≠ placeMeasure)
    (commensuration : locallyContained → bodyMeasure = placeMeasure) :
    ¬ locallyContained := fun h => unequal (commensuration h)

/-- III.76.6, arg. 1. The objection cites Aristotle’s Topics and the motion ascribed to the soul when the person moves. The conclusion does not yet distinguish motion by itself from motion incidentally attributed. -/
theorem movement_of_what_contains_something_implies_motion_of_the_contained_only_under_a_rule_of_participation_in_that_motion
    {R : Type}
    (rite : R)
    (carrierMoved giftMoved : R → Prop)
    (motion : carrierMoved rite)
    (transfer : ∀ r, carrierMoved r → giftMoved r) :
    giftMoved rite := transfer _ motion

/-- III.76.6, ad 1. Aquinas distinguishes things naturally capable of local occupation and things moved through the motion of that in which they are. He assigns this second description to Christ as sacramentally present. -/
theorem incidental_motion_with_a_carrier_can_be_attributed_without_self_local_motion
    {R : Type}
    (carrying : R)
    (movedSigns attributedMotion movedLocally : R → Prop)
    (carrier : movedSigns carrying)
    (derivative : ∀ r, movedSigns r → attributedMotion r)
    (immobile : ¬ movedLocally carrying) :
    attributedMotion carrying ∧ ¬ (∀ r, attributedMotion r → movedLocally r) := by
  have attribution := derivative _ carrier
  exact ⟨attribution,fun all => immobile (all _ attribution)⟩

/-- III.76.6, arg. 2. Exodus 12:10 gives the rule about the Paschal lamb. The objection treats that feature of the figure as an upper limit on the truth it represents. -/
theorem the_passover_rule_for_the_morning_would_limit_reservation_only_if_every_temporal_feature_of_a_figure_transferred
    {D : Type}
    (morning : D)
    (lambRemains sacramentRemains : D → Prop)
    (oldRule : ¬ lambRemains morning)
    (exactMatch : ∀ d, sacramentRemains d → lambRemains d) :
    ¬ sacramentRemains morning := fun h => oldRule (exactMatch _ h)

/-- III.76.6, ad 2. Cyril’s answer about the continuing power of the mystical blessing supplies the case of the following day. Aquinas argues that the figure need not equal its fulfillment in every respect. -/
theorem reservation_until_the_next_day_distinguishes_the_duration_of_the_gift_from_the_time_limit_of_its_figure
    {D : Type}
    (morning : D)
    (speciesRemain blessingEffective lambKept : D → Prop)
    (reserve : speciesRemain morning)
    (continues : ∀ d, speciesRemain d → blessingEffective d)
    (exodus : ¬ lambKept morning) :
    blessingEffective morning ∧ ¬ (∀ d, blessingEffective d → lambKept d) := by
  have enduring := continues _ reserve
  exact ⟨enduring,fun h => exodus (h _ enduring)⟩

/-- III.76.6, arg. 3. The objection infers indefinite sacramental presence from the body’s continuing being. Taken universally, that rule and an admitted later absence would deny the body’s persistence itself. -/
theorem independence_of_the_body_does_not_alone_make_every_relation_to_a_perishable_sign_everlasting
    {T : Type}
    (later : T)
    (bodyExists underSign : T → Prop)
    (laterAbsence : ¬ underSign later)
    (dependenceRule : ∀ t, bodyExists t → underSign t) :
    ¬ bodyExists later := fun h => laterAbsence (dependenceRule _ h)

/-- III.76.6, ad 3. Aquinas compares cessation of sacramental presence under the species with cessation of lordship over a creature that no longer exists. The temporal-predication proof of I.13.7 can be applied in the reverse temporal direction, pairing loss of the term with constancy in the subject. -/
theorem a_title_can_cease_with_its_correlative_while_the_subject_undergoing_no_intrinsic_change_abides
    {T : Type}
    (prior later : T)
    (remaining titleApplies : T → Prop)
    (intrinsic : T → T)
    (loss : ¬ remaining later)
    (before : remaining prior)
    (predication : ∀ t, titleApplies t ↔ remaining t)
    (sameness : intrinsic prior = intrinsic later) :
    titleApplies prior ∧ ¬ titleApplies later ∧ intrinsic prior = intrinsic later := by
  have relation := Aquinas.Prima.temporal_predication_from_a_changed_correlative T later prior remaining titleApplies intrinsic loss before predication sameness.symm
  exact ⟨relation.2.1,relation.1,relation.2.2.symm⟩

/-- III.76.6, s. c.. The counterauthority argues from rest in heaven to the exclusion of motion. The determination specifies the per se local motion at issue while permitting an incidental predication. -/
theorem rest_in_heaven_excludes_motion_in_the_same_respect_under_the_principle_of_noncontradiction
    {B : Type}
    (christ : B)
    (atRest intrinsicallyMoving : B → Prop)
    (rest : atRest christ)
    (incompatibility : ∀ b, atRest b → ¬ intrinsicallyMoving b) :
    ¬ intrinsicallyMoving christ := incompatibility _ rest

end Aquinas.PlaceMovementAndTheCessationOfARelation
