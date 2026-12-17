import Scholasticism.Aquinas.NaturalPropertiesTheirSourceAndTheirRecipient

namespace Aquinas.Prima

/-- ST I. 77.7, arg. 1 Powers given together. -/
theorem a_temporal_condition_on_all_derivation_would_exclude_derivation_between_coeval_powers
    (Kind : Type)
    (sense intellect : Kind)
    (begins : Kind → Nat)
    (fromPower : Kind → Kind → Prop)
    (together : begins sense = begins intellect)
    (chronological : ∀ x y, fromPower x y → begins y < begins x)
    : ¬ fromPower sense intellect ∧ ¬ fromPower intellect sense := by
  exact ⟨fun h => Nat.lt_irrefl _ (together ▸ chronological _ _ h),fun h => Nat.lt_irrefl _ (together ▸ chronological _ _ h)⟩

/-- ST I. 77.7, arg. 2 An accident as the subject of an accident. -/
theorem the_impossibility_of_an_accident_as_ultimate_subject_blocks_only_a_derivation_interpreted_as_inherence
    (Kind : Type)
    (first second : Kind)
    (accident : Kind → Prop)
    (subject origin : Kind → Kind → Prop)
    (powers : accident first ∧ accident second)
    (limitation : ∀ x y, accident x → accident y → ¬ subject x y)
    (construal : ∀ x y, origin x y → subject x y)
    : ¬ subject first second ∧ ¬ origin first second := by
  have n := limitation _ _ powers.1 powers.2
  exact ⟨n,fun h => n (construal _ _ h)⟩

/-- ST I. 77.7, arg. 3 Derivation from like to like. -/
theorem requiring_each_source_to_share_its_effects_species_would_exclude_derivation_among_powers_divided_as_different_species
    (Person Kind : Type)
    (first second : Person)
    (species : Person → Kind)
    (fromPower : Person → Person → Prop)
    (distinct : species first ≠ species second)
    (likeness : ∀ x y, fromPower x y → species x = species y)
    : ¬ fromPower first second ∧ first ≠ second := by
  exact ⟨fun h => distinct (likeness _ _ h),fun e => distinct (congrArg species e)⟩

/-- ST I. 77.7, s. c. From perception to imagination. -/
theorem an_image_received_from_an_act_of_sense_supports_dependence_of_the_faculties_only_with_an_explanatory_bridge
    (Person Kind : Type)
    (sensing image : Kind)
    (sense imagination : Person)
    (exerciseOf : Kind → Person)
    (yields : Kind → Kind → Prop)
    (depends : Person → Person → Prop)
    (perception : exerciseOf sensing = sense)
    (imagining : exerciseOf image = imagination)
    (originated : yields sensing image)
    (transfer : ∀ x y, yields x y → depends (exerciseOf y) (exerciseOf x))
    : depends imagination sense ∧ (∃ x y, yields x y ∧ exerciseOf x = sense ∧ exerciseOf y = imagination) := by
  have h := transfer _ _ originated
  rw [perception,imagining] at h
  exact ⟨h,⟨sensing,image,originated,perception,imagining⟩⟩

/-- ST I. 77.7, co. A nearer and a more remote principle. -/
theorem a_common_first_source_can_account_for_a_later_power_through_an_antecedent_power_without_becoming_a_second_ultimate_source
    (Kind : Type)
    (soul near far : Kind)
    (immediately dependsOn : Kind → Kind → Prop)
    (first : immediately near soul)
    (next : immediately far near)
    (counts : ∀ x y, immediately x y → dependsOn x y)
    (chain : ∀ x y z, dependsOn x y → dependsOn y z → dependsOn x z)
    (strict : ∀ x, ¬ dependsOn x x)
    : (dependsOn far soul ∧ dependsOn near soul) ∧ near ≠ soul ∧ far ≠ near := by
  have n := counts _ _ first
  have f := counts _ _ next
  exact ⟨⟨chain _ _ _ f n,n⟩,fun e => strict _ (e ▸ n),fun e => strict _ (e ▸ f)⟩

/-- ST I. 77.7, co. Opposite directions under two kinds of cause. -/
theorem sense_prepares_the_subject_for_intellect_while_intellect_is_the_end_for_which_sense_serves
    (Kind : Type)
    (intellect sense : Kind)
    (forSakeOf prepares finalPrinciple receptivePrinciple : Kind → Kind → Prop)
    (endRelation : forSakeOf sense intellect)
    (developmental : prepares sense intellect)
    (endRule : ∀ x y, forSakeOf x y → finalPrinciple y x)
    (receptiveRule : ∀ x y, prepares x y → receptivePrinciple x y)
    (inverse : ¬ forSakeOf intellect sense)
    : (finalPrinciple intellect sense ∧ receptivePrinciple sense intellect) ∧ sense ≠ intellect ∧ ¬ (∀ x y, forSakeOf x y → forSakeOf y x) := by
  have h := a_higher_power_can_be_an_end_and_a_lower_one_a_preparation Kind intellect sense forSakeOf prepares finalPrinciple receptivePrinciple endRelation developmental endRule receptiveRule
  exact ⟨h,fun e => inverse (e ▸ endRelation),fun all => inverse (all _ _ endRelation)⟩

/-- ST I. 77.7, ad 1 Simultaneous dependence. -/
theorem the_dependence_of_a_power_on_another_can_have_no_temporal_gap_between_their_beginnings
    (Kind : Type)
    (earlier later : Kind)
    (begins : Kind → Nat)
    (results : Kind → Kind → Prop)
    (ordered : results later earlier)
    (concurrent : begins later = begins earlier)
    : (results later earlier ∧ begins later = begins earlier) ∧ ¬ (∀ x y, results x y → begins y < begins x) := by
  exact ⟨⟨ordered,concurrent⟩,fun all => Nat.lt_irrefl _ (concurrent ▸ all _ _ ordered)⟩

/-- ST I. 77.7, ad 2 How a surface bears color. -/
theorem surface_and_color_can_have_one_substantial_subject_while_the_surface_mediates_the_reception_of_color
    (Kind : Type)
    (body surface color : Kind)
    (bearer : Kind → Kind)
    (mediates : Kind → Kind → Prop)
    (quantity : bearer surface = body)
    (quality : bearer color = body)
    (extension : mediates surface color)
    (different : body ≠ surface)
    : (bearer color = bearer surface ∧ mediates surface color) ∧ bearer color ≠ surface ∧ ¬ (∀ x y, mediates x y → bearer y = x) := by
  have n := fun e => different (quality.symm.trans e)
  exact ⟨⟨quality.trans quantity.symm,extension⟩,n,fun all => n (all _ _ extension)⟩

/-- ST I. 77.7, ad 3 Opposition by grade. -/
theorem a_difference_between_more_and_less_perfect_powers_is_compatible_with_an_order_from_the_more_perfect_to_the_less
    (Kind : Type)
    (lower higher : Kind)
    (rank : Kind → Nat)
    (ordered : Kind → Kind → Prop)
    (unequal : rank lower < rank higher)
    (natural : ordered lower higher)
    : (lower ≠ higher ∧ ordered lower higher) ∧ ¬ (∀ x y, ordered x y → rank x = rank y) := by
  have d := Nat.ne_of_lt unequal
  exact ⟨⟨fun e => d (congrArg rank e),natural⟩,fun all => d (all _ _ natural)⟩

end Aquinas.Prima
