import Scholasticism.Aquinas.SupplementFormAndReplacement

namespace Aquinas.Supplement

/-- ST Suppl. 81.1, arg. 1 The ground of honour in old age. -/
theorem preserving_every_perfection_would_preserve_bodily_senescence_if_it_were_the_ground_of_honour
    (Person : Type)
    (elder : Person)
    (revered oldAfter : Person → Prop)
    (honour : revered elder)
    (bodilyReading : ∀ x, revered x → oldAfter x)
    : ∃ x, revered x ∧ oldAfter x := ⟨elder,honour,bodilyReading elder honour⟩

/-- ST Suppl. 81.1, arg. 2 Elapsed years are irreversible. -/
theorem later_chronological_age_cannot_return_to_a_smaller_number_by_adding_elapsed_years
    (youth past further : Nat)
    (alreadyOlder : youth < past)
    : past + further ≠ youth := by omega

/-- ST Suppl. 81.1, arg. 3 Earlier matter and its claim to restoration. -/
theorem prior_material_would_favour_childhood_if_antiquity_alone_ranked_the_claims_of_life_stages
    (child youth : Nat)
    (claim : Nat → Nat)
    (earlier : child < youth)
    (priority : ∀ i j, i < j → claim j < claim i)
    : ¬ claim child ≤ claim youth := Nat.not_le_of_lt (priority child youth earlier)

/-- ST Suppl. 81.1, s. c. 1 The measure of the fullness of Christ. -/
theorem conformity_to_christs_maturity_does_not_determine_a_persons_number_of_elapsed_years
    (Person : Type)
    (christ : Person)
    (phase : Person → Nat)
    (mature : Nat)
    (exemplar : phase christ = mature)
    (conformity : ∀ x, phase x = phase christ)
    : ∀ x, phase x = mature := fun x => (conformity x).trans exemplar

/-- ST Suppl. 81.1, s. c. 2 The contrary’s uniqueness premise. -/
theorem a_uniquely_perfect_stage_is_selected_by_the_maximal_perfection_premise
    (Person : Type)
    (state : Person → Nat)
    (mature : Nat)
    (mostPerfect : Nat → Prop)
    (restoration : ∀ x, mostPerfect (state x))
    (uniqueStage : ∀ s, mostPerfect s → s = mature)
    : ∀ x, state x = mature := fun x => uniqueStage _ (restoration x)

/-- ST Suppl. 81.1, co. Two ways to fall short of mature condition. -/
theorem absence_of_both_unfinished_growth_and_decline_determines_the_restored_condition
    (remaining decline : Nat)
    (noUnfinished : ¬ 0 < remaining)
    (noLoss : ¬ 0 < decline)
    : remaining = 0 ∧ decline = 0 := by omega

/-- ST Suppl. 81.1, ad 1 Wisdom and the honour of old age. -/
theorem wisdom_can_sustain_the_honour_of_old_age_while_bodily_decline_ceases
    (Person : Type)
    (elder : Person)
    (wise honoured impaired : Person → Prop)
    (glory : wise elder ∧ ¬ impaired elder)
    (ground : ∀ x, wise x → honoured x)
    : honoured elder ∧ ¬ impaired elder := ⟨ground elder glory.1,glory.2⟩

/-- ST Suppl. 81.1, ad 2 Adam’s first day as a test of the age predicate. -/
theorem equal_mature_condition_can_belong_to_persons_with_different_elapsed_lifetimes
    (firstYears laterYears firstGrowth firstDecline laterGrowth laterDecline : Nat)
    (distinctYears : firstYears ≠ laterYears)
    (firstFree : ¬ 0 < firstGrowth ∧ ¬ 0 < firstDecline)
    (laterFree : ¬ 0 < laterGrowth ∧ ¬ 0 < laterDecline)
    : firstGrowth = laterGrowth ∧ firstDecline = laterDecline ∧ firstYears ≠ laterYears := by
  obtain ⟨g,d⟩ := absence_of_both_unfinished_growth_and_decline_determines_the_restored_condition _ _ firstFree.1 firstFree.2
  obtain ⟨h,e⟩ := absence_of_both_unfinished_growth_and_decline_determines_the_restored_condition _ _ laterFree.1 laterFree.2
  exact ⟨g.trans h.symm,d.trans e.symm,distinctYears⟩

/-- ST Suppl. 81.1, ad 3 Power to assimilate and perfection attained. -/
theorem higher_assimilation_and_greater_attained_completion_can_run_in_opposite_orders
    (child youth : Nat)
    (assimilation completion : Nat → Nat)
    (active : assimilation youth < assimilation child)
    (attained : completion child < completion youth)
    : ¬ (∀ i j, assimilation i < assimilation j → completion i ≤ completion j) := fun h => Nat.not_le_of_lt attained (h youth child active)

/-- ST Suppl. 81.2, arg. 1 Can one common age determine a common height?. -/
theorem the_analogy_between_duration_and_dimension_needs_a_rule_linking_their_equalities
    (Person : Type)
    (first second : Person)
    (age heightAt : Person → Nat)
    (measure : Nat → Nat)
    (sameAge : age first = age second)
    (transfer : ∀ x, heightAt x = measure (age x))
    : heightAt first = heightAt second := (transfer first).trans ((congrArg measure sameAge).trans (transfer second).symm)

/-- ST Suppl. 81.2, arg. 2 The proposed specific limit on growth. -/
theorem a_single_measure_for_each_specific_form_would_make_conspecific_statures_equal
    (Person : Type)
    (first second : Person)
    (form heightAt : Person → Nat)
    (speciesMeasure : Nat → Nat)
    (species : form first = form second)
    (rule : ∀ x, heightAt x = speciesMeasure (form x))
    : heightAt first = heightAt second := (rule first).trans ((congrArg speciesMeasure species).trans (rule second).symm)

/-- ST Suppl. 81.2, arg. 3 Common agent and equal receptivity. -/
theorem a_deterministic_rule_depending_only_on_the_same_restoring_power_and_equal_receptivity_gives_one_height
    (Person : Type)
    (first second : Person)
    (power receptivity stature : Person → Nat)
    (measuredOutcome : Nat → Nat → Nat)
    (cause : power first = power second)
    (subject : receptivity first = receptivity second)
    (sufficiency : ∀ x, stature x = measuredOutcome (power x) (receptivity x))
    : stature first = stature second := by rw [sufficiency first,sufficiency second,cause,subject]

/-- ST Suppl. 81.2, s. c. 1 Individual nature and proper measure. -/
theorem preserving_each_individuals_own_attribute_precludes_uniformity_when_two_original_values_differ
    (Person Kind : Type)
    (first second : Person)
    (due stature : Person → Kind)
    (distinctDue : due first ≠ due second)
    (returned : ∀ x, stature x = due x)
    : ¬ (∀ x, stature x = stature first) := fun h => distinctDue ((returned first).symm.trans ((h second).symm.trans (returned second)))

/-- ST Suppl. 81.2, s. c. 2 The analogy with degrees of glory or punishment. -/
theorem diversity_of_reward_would_imply_diversity_of_height_only_if_an_equal_height_forced_equal_reward
    (Person : Type)
    (first second : Person)
    (reward stature : Person → Nat)
    (degrees : reward first ≠ reward second)
    (parallel : ∀ a b, stature a = stature b → reward a = reward b)
    : stature first ≠ stature second := fun h => degrees (parallel first second h)

/-- ST Suppl. 81.2, co. The species range and the individual measure. -/
theorem the_species_interval_can_contain_different_individual_measures_after_restoration
    (low high dueFirst dueSecond restoredFirst restoredSecond : Nat)
    (rangeFirst : low ≤ dueFirst ∧ dueFirst ≤ high)
    (rangeSecond : low ≤ dueSecond ∧ dueSecond ≤ high)
    (differ : dueFirst ≠ dueSecond)
    (standard : restoredFirst = dueFirst ∧ restoredSecond = dueSecond)
    : (low ≤ restoredFirst ∧ restoredFirst ≤ high) ∧ (low ≤ restoredSecond ∧ restoredSecond ≤ high) ∧ restoredFirst ≠ restoredSecond := by omega

/-- ST Suppl. 81.2, ad 1 Completed condition across unequal statures. -/
theorem sharing_a_completed_state_is_compatible_with_two_different_statures
    (r s d e small large youthYears elderYears : Nat)
    (different : small ≠ large)
    (distinctYears : youthYears ≠ elderYears)
    (firstFree : ¬ 0 < r ∧ ¬ 0 < d)
    (secondFree : ¬ 0 < s ∧ ¬ 0 < e)
    : r = s ∧ d = e ∧ youthYears ≠ elderYears ∧ small ≠ large := by
  have h := equal_mature_condition_can_belong_to_persons_with_different_elapsed_lifetimes youthYears elderYears r d s e distinctYears firstFree secondFree
  exact ⟨h.1,h.2.1,h.2.2,different⟩

/-- ST Suppl. 81.2, ad 2 The individual enters the specification. -/
theorem one_species_interval_cannot_force_every_pair_of_individuals_to_the_same_measure
    (low high first second : Nat)
    (one : low ≤ first ∧ first ≤ high)
    (two : low ≤ second ∧ second ≤ high)
    (distinctMeasures : first ≠ second)
    : ¬ (∀ x y, (low ≤ x ∧ x ≤ high) → (low ≤ y ∧ y ≤ high) → x = y) := fun h => distinctMeasures (h first second one two)

/-- ST Suppl. 81.2, ad 3 Supplying what falls short and removing excess. -/
theorem completion_at_the_proper_measure_can_add_a_deficiency_and_remove_an_excess
    (short dueShort dueTall tall : Nat)
    (below : short ≤ dueShort)
    (above : dueTall ≤ tall)
    : short + (dueShort - short) = dueShort ∧ tall - (tall - dueTall) = dueTall := by omega

end Aquinas.Supplement
