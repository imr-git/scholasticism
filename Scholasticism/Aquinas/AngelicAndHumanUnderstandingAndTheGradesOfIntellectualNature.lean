import Scholasticism.Aquinas.TheCorruptionOfACompositeAndTheContinuedLifeOfItsForm

namespace Aquinas.Prima

/-- ST I. 75.7, arg. 1 An inference from the common end. -/
theorem a_common_final_beatitude_yields_one_species_only_under_a_uniqueness_condition_on_the_kind_of_end_in_question
    (Person Kind : Type)
    (soul angel : Person)
    (species : Person → Kind)
    (endOf : Kind → Kind)
    (beatitude : Kind)
    (shared : endOf (species soul) = beatitude ∧ endOf (species angel) = beatitude)
    (uniqueEnd : ∀ x y, endOf x = endOf y → x = y)
    : endOf (species soul) = endOf (species angel) ∧ species soul = species angel := by
  have same := shared.1.trans shared.2.symm
  exact ⟨same,uniqueEnd _ _ same⟩

/-- ST I. 75.7, arg. 2 The most noble attribute and the last difference. -/
theorem the_shared_intellective_character_would_determine_one_species_if_it_supplied_the_last_specific_difference
    (Person Kind : Type)
    (soul angel : Person)
    (intellectual : Person → Prop)
    (lastDifference species : Person → Kind)
    (minds : intellectual soul ∧ intellectual angel)
    (finality : ∀ x y, intellectual x → intellectual y → lastDifference x = lastDifference y)
    (criterion : ∀ x y, lastDifference x = lastDifference y → species x = species y)
    : lastDifference soul = lastDifference angel ∧ species soul = species angel := by
  exact sharing_intellectuality_implies_sharing_a_species_only_if_it_is_the_ultimate_specific_difference Person Kind soul angel intellectual lastDifference species minds finality criterion

/-- ST I. 75.7, arg. 3 Union with a body. -/
theorem counting_bodily_union_as_the_only_difference_excludes_specific_diversity_only_if_the_difference_itself_is_wholly_extrinsic
    (Kind : Type)
    (bodilyUnion : Kind)
    (marksDifference extrinsic speciesBearing : Kind → Prop)
    (differentSpecies : Prop)
    (only : ∀ d, marksDifference d → d = bodilyUnion)
    (outside : extrinsic bodilyUnion)
    (rule : ∀ d, extrinsic d → ¬ speciesBearing d)
    (requiresMark : differentSpecies → (∃ d, marksDifference d ∧ speciesBearing d))
    : ¬ speciesBearing bodilyUnion ∧ ¬ differentSpecies := by
  have n := rule _ outside
  refine ⟨n,?_⟩
  intro h
  obtain ⟨d,mark,feature⟩ := requiresMark h
  exact n (only _ mark ▸ feature)

/-- ST I. 75.7, s. c. Dionysius on two modes of intellectual activity. -/
theorem discursive_understanding_and_simple_intuition_can_share_a_source_in_wisdom_while_distinguishing_the_natural_modes_of_angel_and_soul
    (Person Kind : Type)
    (angel soul : Person)
    (species mode : Person → Kind)
    (direct discursive : Kind)
    (canIntuit : Person → Prop)
    (angels : mode angel = direct)
    (souls : mode soul = discursive ∧ canIntuit soul)
    (difference : direct ≠ discursive)
    (nature : ∀ x y, species x = species y → mode x = mode y)
    : (species angel ≠ species soul ∧ mode angel ≠ mode soul) ∧ canIntuit soul := by
  have d : mode angel ≠ mode soul := fun e => difference (angels.symm.trans (e.trans souls.1))
  exact ⟨⟨fun e => d (nature _ _ e),d⟩,souls.2⟩

/-- ST I. 75.7, co. Origen’s proposed cause of differences. -/
theorem a_difference_in_the_history_of_willing_explains_different_assigned_conditions_under_origens_assumption_of_an_equal_beginning
    (Person Kind : Type)
    (first second : Person)
    (initial choice later : Person → Kind)
    (outcome : Kind → Kind)
    (start : initial first = initial second)
    (different : outcome (choice first) ≠ outcome (choice second))
    (assignment : ∀ p, later p = outcome (choice p))
    : (initial first = initial second ∧ later first ≠ later second) ∧ choice first ≠ choice second := by
  exact equal_initial_conditions_and_divergent_free_choices_can_produce_unequal_later_conditions_in_origens_account Person Kind first second initial choice later outcome start different assignment

/-- ST I. 75.7, co. A separated whiteness. -/
theorem the_unreceived_whiteness_cannot_be_multiplied_as_whiteness_in_two_distinct_subjects_is_multiplied
    (Kind : Type)
    (white : Kind)
    (individual subsists receivable designatedMatter doubledBySubjects : Kind → Prop)
    (alone : subsists white)
    (notReceived : ∀ f, subsists f → ¬ receivable f)
    (criterion : ∀ f, subsists f → ¬ receivable f → individual f)
    (matter : ∀ f, designatedMatter f → receivable f)
    (doubling : ∀ f, doubledBySubjects f → designatedMatter f)
    : (individual white ∧ ¬ designatedMatter white) ∧ ¬ doubledBySubjects white := by
  exact the_whitenesses_of_two_subjects_cannot_be_multiplied_by_the_same_rule_after_their_recipients_are_removed Kind white individual subsists receivable designatedMatter doubledBySubjects alone notReceived criterion matter doubling

/-- ST I. 75.7, co. The two offered principles of distinction. -/
theorem under_the_hypothesis_of_spiritual_matter_neither_formal_difference_nor_division_by_quantity_yields_two_incorporeal_members_of_one_species
    (Person Kind : Type)
    (soul angel : Person)
    (species aptitude : Person → Kind)
    (quantitative : Prop)
    (branches : aptitude soul ≠ aptitude angel ∨ quantitative)
    (noQuantity : ¬ quantitative)
    (form : ∀ x y, aptitude x ≠ aptitude y → species x ≠ species y)
    : (aptitude soul ≠ aptitude angel ∧ species soul ≠ species angel) ∧ ¬ quantitative := by
  have d := branches.resolve_right noQuantity
  exact ⟨⟨d,form _ _ d⟩,noQuantity⟩

/-- ST I. 75.7, co. The additional claim about natural rank. -/
theorem the_order_of_specific_perfections_if_granted_makes_the_difference_in_natural_grade_precede_comparison_of_moral_histories
    (Person Kind : Type)
    (soul angel : Person)
    (species : Person → Kind)
    (grade : Person → Nat)
    (specific : species soul ≠ species angel)
    (hierarchy : ∀ x y, species x ≠ species y → grade x < grade y ∨ grade y < grade x)
    : grade soul ≠ grade angel ∧ ¬ (∃ n, ∀ x, grade x = n) := by
  exact representing_distinct_species_by_distinct_ordered_grades_makes_one_uniform_grade_insufficient Person Kind soul angel species grade specific hierarchy

/-- ST I. 75.7, ad 1 Proximate natural ends and the final supernatural end. -/
theorem one_supernatural_end_shared_by_two_natures_does_not_identify_their_proximate_natural_ends
    (Person Kind : Type)
    (soul angel : Person)
    (ultimate proximate species : Person → Kind)
    (common : ultimate soul = ultimate angel)
    (natural : proximate soul ≠ proximate angel)
    (rule : ∀ x y, species x = species y → proximate x = proximate y)
    : (ultimate soul = ultimate angel ∧ species soul ≠ species angel) ∧ ¬ (∀ x y, ultimate x = ultimate y → species x = species y) := by
  have n := fun e => natural (rule _ _ e)
  exact ⟨⟨common,n⟩,fun all => n (all _ _ common)⟩

/-- ST I. 75.7, ad 2 The determinacy of the last difference. -/
theorem a_common_sensitive_or_intellectual_character_does_not_determine_every_members_specific_mode_of_life
    (Person Kind : Type)
    (left right : Person)
    (intellectual : Person → Prop)
    (mode species : Person → Kind)
    (common : intellectual left ∧ intellectual right)
    (distinction : mode left ≠ mode right)
    (determinate : ∀ x y, species x = species y → mode x = mode y)
    : (intellectual left ∧ intellectual right ∧ species left ≠ species right) ∧ ¬ (∀ x y, intellectual x → intellectual y → species x = species y) := by
  have n := fun e => distinction (determinate _ _ e)
  exact ⟨⟨common.1,common.2,n⟩,fun all => n (all _ _ common.1 common.2)⟩

/-- ST I. 75.7, ad 3 The form of a body and the complete human kind. -/
theorem the_body_can_be_external_to_the_souls_essence_while_an_intrinsic_aptitude_for_bodily_union_distinguishes_its_natural_mode
    (Kind : Type)
    (soul angel : Kind)
    (subsists fitted part complete : Kind → Prop)
    (alone : subsists soul)
    (forUnion : fitted soul)
    (status : ∀ x, fitted x → part x)
    (completion : ∀ x, part x → ¬ complete x)
    (angelic : ¬ fitted angel)
    : (subsists soul ∧ part soul ∧ ¬ complete soul) ∧ soul ≠ angel := by
  have h := a_part_with_its_own_subsistence_still_falls_short_of_completeness_in_the_human_species Kind soul subsists fitted part complete alone forUnion status completion
  exact ⟨h.1,fun e => angelic (e ▸ forUnion)⟩

end Aquinas.Prima
