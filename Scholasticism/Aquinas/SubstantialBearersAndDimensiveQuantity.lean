import Scholasticism.Aquinas.SeeingTheGiftAndJudgingExtraordinaryAppearances

namespace Aquinas.SubstantialBearersAndDimensiveQuantity

/-- III.77.1, arg. 1. The objection infers disorder and deception from sensible signs of a substance that is gone. The inference requires every true instance of the sign to be accompanied by its ordinary substantial bearer. -/
theorem a_customary_sensible_sign_makes_the_sacrament_deceptive_only_if_its_substantial_inference_is_unrestricted
    {S : Type}
    (sign : S)
    (perceptible ordinaryBearer veridical : S → Prop)
    (sensed : perceptible sign)
    (absent : ¬ ordinaryBearer sign)
    (inferenceRule : ∀ s, perceptible s → veridical s → ordinaryBearer s) :
    ¬ veridical sign := fun h => absent (inferenceRule _ sensed h)

/-- III.77.1, ad 1. Aquinas compares natural regularity and the special order of grace with the common law and a particular privilege. A case outside the common rule can still fall within a wider order. -/
theorem a_common_law_and_a_privileged_case_can_belong_to_one_order_if_the_common_law_has_a_restricted_scope
    {C : Type}
    (rite : C)
    (ordinary special ordered : C → Prop)
    (privilege : special rite)
    (exceptionCase : ¬ ordinary rite)
    (scope : ∀ c, ordinary c ∨ special c → ordered c) :
    ordered rite ∧ ¬ (∀ c, ordered c → ordinary c) := ⟨scope _ (Or.inr privilege), fun h => exceptionCase (h _ (scope _ (Or.inr privilege)))⟩

/-- III.77.1, arg. 2. The Aristotelian prohibition on contradictory definitions requires identifying actual inherence with part of the defining essence. Aquinas contests this identification. -/
theorem removing_actual_inherence_would_remove_the_definition_of_an_accident_if_actual_inherence_were_part_of_that_definition
    {E : Type}
    (quality : E)
    (accident inheres : E → Prop)
    (kind : accident quality)
    (definitionRule : ∀ x, accident x → inheres x) :
    ¬ (accident quality ∧ ¬ inheres quality) := fun h => h.2 (definitionRule _ kind)

/-- III.77.1, ad 2. On Aquinas’s account the quiddity accounts for the aptitude to have being in a subject. In the exceptional case the accident has being through another’s power and acquires no natural aptitude to subsist by itself. -/
theorem preserving_an_accidents_aptitude_for_inherence_need_not_preserve_actual_inherence_or_make_it_a_substance
    {E : Type}
    (quality : E)
    (aptToInhere actuallyInheres selfSubsistingByNature isSubstance : E → Prop)
    (nature : aptToInhere quality)
    (condition : ¬ actuallyInheres quality)
    (kinds : ∀ x, aptToInhere x → ¬ selfSubsistingByNature x)
    (substanceRule : ∀ x, isSubstance x → selfSubsistingByNature x) :
    (aptToInhere quality ∧ ¬ actuallyInheres quality) ∧ ¬ isSubstance quality := ⟨⟨nature,condition⟩,fun h => kinds _ nature (substanceRule _ h)⟩

/-- III.77.1, arg. 3. The objection transfers dependence on a subject in acquiring individual being to all later possession of it. Sensibility is then excluded as a consequence. -/
theorem loss_of_the_subject_would_make_a_quality_unavailable_to_sense_if_no_acquired_individuation_could_persist
    {E : Type}
    (quality : E)
    (hasSubject individual sensible : E → Prop)
    (loss : ¬ hasSubject quality)
    (exclusive : ∀ x, individual x → hasSubject x)
    (sensory : ∀ x, sensible x → individual x) :
    ¬ sensible quality := fun h => loss (exclusive _ (sensory _ h))

/-- III.77.1, ad 3. The individual being acquired in the former subject persists on the stated premise of divine preservation. Acquisition from a subject therefore need not imply continued inherence in it. -/
theorem the_numerical_identity_acquired_before_conversion_can_persist_and_ground_particular_sensible_access_after_it
    {T I : Type}
    (before after : T)
    (identity : T → I)
    (individual : I → Prop)
    (inheres sensible : T → Prop)
    (acquired : individual (identity before))
    (preserved : identity before = identity after)
    (converted : ¬ inheres after)
    (sensation : ∀ t, individual (identity t) → sensible t) :
    (individual (identity after) ∧ sensible after) ∧ ¬ (∀ t, individual (identity t) → inheres t) := by
  have remaining := preserved ▸ acquired
  exact ⟨⟨remaining,sensation _ remaining⟩,fun h => converted (h _ remaining)⟩

/-- III.77.1, arg. 4. The objector assumes that no additional composition can follow consecration. Together with the supposed absence of both kinds of composition before it, this would make the species simpler than angels. -/
theorem the_objection_from_angelic_simplicity_combines_an_invariance_of_composition_with_the_rank_assigned_to_sensible_beings
    (materialBefore existentialBefore materialAfter existentialAfter simplerThanAngels : Prop)
    (first : ¬ materialBefore ∧ ¬ existentialBefore)
    (noAddition : (materialAfter → materialBefore) ∧ (existentialAfter → existentialBefore))
    (comparison : ¬ materialAfter → ¬ existentialAfter → simplerThanAngels) :
    simplerThanAngels := comparison (fun h => first.1 (noAddition.1 h)) (fun h => first.2 (noAddition.2 h))

/-- III.77.1, ad 4. Before consecration Aquinas predicates being of the substance through the quality, as snow is white through whiteness. Afterwards he predicates being of the remaining accidents. He adds quantitative parts as a further ground of composition. -/
theorem a_change_in_who_has_being_allows_existential_composition_alongside_the_existing_quantitative_parts
    {E : Type}
    (species : E)
    (hasBeing distinctFromBeing hasParts absolutelySimple : E → Prop)
    (subsistence : hasBeing species)
    (participated : ∀ x, hasBeing x → distinctFromBeing x)
    (dimensional : hasParts species)
    (simpleTest : ∀ x, absolutelySimple x → ¬ hasParts x) :
    (distinctFromBeing species ∧ hasParts species) ∧ ¬ absolutelySimple species := ⟨⟨participated _ subsistence,dimensional⟩,fun h => simpleTest _ h dimensional⟩

/-- III.77.1, s. c.. The Latin attributes the wording to Gregory. Lanfranc uses the formula after quoting Gregory. The historical origin of the name explains why the remaining species still bear it without implying the substantial presence of bread. -/
theorem the_name_of_the_former_substance_can_remain_with_the_species_even_after_the_substance_has_ceased
    {T N : Type}
    (before after : T)
    (nameOfSign : T → N)
    (breadName : N)
    (breadPresent : T → Prop)
    (naming : nameOfSign before = breadName)
    (retained : nameOfSign after = nameOfSign before)
    (ceased : ¬ breadPresent after) :
    nameOfSign after = breadName ∧ ¬ (∀ t, nameOfSign t = breadName → breadPresent t) := ⟨retained.trans naming,fun h => ceased (h _ (retained.trans naming))⟩

/-- III.77.1, co.. Lombard IV.12 c.1 excludes a substantial bearer at the altar once only Christ is there and cannot be affected. Aquinas additionally considers ambient air. Its different location and displacement prevent its serving as the bearer in this model. -/
theorem excluding_surrounding_air_as_a_bearer_and_christ_as_the_subject_leaves_no_substantial_bearer_for_the_remaining_accidents
    {S : Type}
    (body air : S)
    (atAltar bears sharesPosition : S → Prop)
    (alternatives : ∀ s, bears s → atAltar s ∨ s = air)
    (onlyBody : ∀ s, atAltar s → s = body)
    (impassible : ¬ bears body)
    (locationRule : ∀ s, bears s → sharesPosition s)
    (displaced : ¬ sharesPosition air) :
    ¬ (∃ s, bears s) := by
  apply Lombard.the_remaining_accidents_have_no_substantial_subject_among_the_substances_at_the_altar body atAltar bears _ onlyBody impassible
  intro s h
  rcases alternatives _ h with atPlace | rfl
  · exact atPlace
  · exact (displaced (locationRule _ h)).elim

/-- III.77.2, arg. 1. The objection assimilates every way of receiving a quality to matter’s role as first subject. -/
theorem a_material_subject_requirement_for_every_kind_of_bearing_would_exclude_a_dimensional_accident_as_bearer_of_color
    {E : Type}
    (quantity color : E)
    (material : E → Prop)
    (bears : E → E → Prop)
    (quantityIsForm : ¬ material quantity)
    (condition : ∀ x y, bears x y → material x) :
    ¬ bears quantity color := fun h => quantityIsForm (condition _ _ h)

/-- III.77.2, ad 1. The surface mediates the reception of color while a substance exists. Aquinas says that when the intermediate recipient is sustained, the relation of dependence of color upon it can continue. -/
theorem receiving_color_through_a_surface_allows_the_surface_to_be_an_intermediate_subject
    {E : Type}
    (surface color : E)
    (sustained : E → Prop)
    (receivedThrough bears : E → E → Prop)
    (mediation : receivedThrough color surface)
    (remains : sustained surface)
    (support : ∀ q c, sustained q → receivedThrough c q → bears q c) :
    ∃ q, sustained q ∧ bears q color := ⟨surface,remains,support _ _ remains mediation⟩

/-- III.77.2, arg. 2. Both the quantity and other accidents were individuated in the bread. The objector must also deny that this can occur through an intermediate cause. -/
theorem a_shared_ultimate_source_of_individuality_would_exclude_mediation_only_under_an_exclusive_source_rule
    {E : Type}
    (quality dimensions bread : E)
    (fromSource : E → E → Prop)
    (ultimate : fromSource quality bread)
    (distinctSource : bread ≠ dimensions)
    (exclusivity : ∀ x y z, fromSource x y → fromSource x z → y = z) :
    ¬ fromSource quality dimensions := fun h => distinctSource (exclusivity _ _ _ ultimate h)

/-- III.77.2, ad 2. Aquinas makes quantity intermediate in the individuation of other qualities. Equal kinds of color can be numerically distinct because they occupy quantitatively distinct parts. -/
theorem a_quantitative_difference_of_position_can_individuate_two_instances_of_one_visible_quality
    {Q K P : Type}
    (first second : Q)
    (kind : Q → K)
    (position : Q → P)
    (sameKind : kind first = kind second)
    (separate : position first ≠ position second) :
    first ≠ second ∧ kind first = kind second := ⟨fun h => separate (congrArg position h),sameKind⟩

/-- III.77.2, arg. 3. The objector defines density and rarity by differing amounts of matter relative to dimensions and infers the absence of those qualities when the matter has ceased. -/
theorem the_aristotelian_measure_of_density_would_require_remaining_matter_if_every_dense_quality_still_required_its_original_cause
    {E : Type}
    (sign : E)
    (dense matterPresent : E → Prop)
    (separation : ¬ matterPresent sign)
    (universal : ∀ x, dense x → matterPresent x) :
    ¬ dense sign := fun h => separation (universal _ h)

/-- III.77.2, ad 3. Aquinas applies the distinction drawn in III.75.5 to the received qualities of rare and dense. It is their being as qualities, rather than a remaining quantity of bread matter, which divine sustenance preserves. -/
theorem a_density_quality_normally_following_matter_can_persist_on_the_first_cause_principle_already_used_for_the_accidents
    {T : Type}
    (after : T)
    (sustained matterPresent densityQuality : T → Prop)
    (support : sustained after)
    (separated : ¬ matterPresent after)
    (power : ∀ t, sustained t → densityQuality t) :
    (densityQuality after ∧ ¬ matterPresent after) ∧ ¬ (∀ t, densityQuality t → matterPresent t) := Aquinas.AppearancesTheObjectOfSightAndTheSubstantialForm.the_first_cause_can_sustain_the_effect_after_a_secondary_prerequisite_is_removed_on_the_premises_of_the_book_of_causes after sustained matterPresent densityQuality support separated power

/-- III.77.2, arg. 4. The objection moves from separation from the former substance to the abstraction proper to mathematics. It then denies the presence of sensible qualities. -/
theorem reducing_every_quantity_without_material_subject_to_mathematical_abstraction_would_exclude_sensible_qualities
    {E : Type}
    (dimension : E)
    (separated mathematical sensibleBearer : E → Prop)
    (separation : separated dimension)
    (equation : ∀ x, separated x → mathematical x)
    (abstraction : ∀ x, mathematical x → ¬ sensibleBearer x) :
    ¬ sensibleBearer dimension := abstraction _ (equation _ separation)

/-- III.77.2, ad 4. Mathematics considers dimension apart from sensible matter. Being without a substantial subject does not have that effect in a quantity that still bears perceptible qualities. -/
theorem abstracting_from_sensible_matter_differs_from_losing_a_substantial_subject_while_remaining_sensibly_colored
    {E : Type}
    (dimension : E)
    (subjectless colored mathematicalAbstraction : E → Prop)
    (exceptionCase : subjectless dimension)
    (appearance : colored dimension)
    (abstraction : ∀ x, mathematicalAbstraction x → ¬ colored x) :
    subjectless dimension ∧ ¬ mathematicalAbstraction dimension ∧ ¬ (∀ x, subjectless x → mathematicalAbstraction x) := by
  have excluded := fun h => abstraction _ h appearance
  exact ⟨exceptionCase,excluded,fun h => excluded (h _ exceptionCase)⟩

/-- III.77.2, s. c.. Qualities divide incidentally through their subjects. The observed division of a single color with the underlying dimensions identifies those dimensions if this mode of division tracks the immediate subject. -/
theorem the_factor_that_divides_a_quality_can_identify_its_immediate_quantitative_subject_under_the_counterarguments_criterion
    {E : Type}
    (color dimensions : E)
    (dividesWith immediateSubject : E → E → Prop)
    (observation : dividesWith color dimensions)
    (criterion : ∀ x y, dividesWith x y → immediateSubject y x) :
    ∃ y, immediateSubject y color := ⟨dimensions,criterion _ _ observation⟩

/-- III.77.2, co.. Aquinas invokes two lines of the same species in distinct positions. Their numerical diversity blocks reduction of their identity to specific form and supplies his example for dimensional individuation. -/
theorem two_lines_can_agree_in_specific_form_and_differ_in_position_so_specific_form_does_not_determine_their_dimensional_individuality
    {L F P : Type}
    (first second : L)
    (form : L → F)
    (place : L → P)
    (sameSpecies : form first = form second)
    (positioned : place first ≠ place second) :
    first ≠ second ∧ ¬ (∀ x y, form x = form y → x = y) := by
  have different := fun h => positioned (congrArg place h)
  exact ⟨different,fun h => different (h _ _ sameSpecies)⟩

end Aquinas.SubstantialBearersAndDimensiveQuantity
