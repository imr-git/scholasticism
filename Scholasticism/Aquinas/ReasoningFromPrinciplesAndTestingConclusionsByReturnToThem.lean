import Scholasticism.Aquinas.MemoryUnderstandingAndWillAsPowersHabitsAndActs

namespace Aquinas.Prima

inductive ReasoningChain79 {Point : Type} (step : Point → Point → Prop) : Point → Point → Prop where
  | start (p : Point) : ReasoningChain79 step p p
  | extend {p q r : Point} : ReasoningChain79 step p q → step q r → ReasoningChain79 step p r

/-- ST I. 79.8, arg. 1 The enumeration in On Spirit and Soul. -/
theorem several_stages_in_an_ascent_of_cognition_require_several_powers_only_if_each_new_stage_has_a_new_bearer
    (Person Kind : Type)
    (reasoning understanding : Person)
    (stage : Person → Nat)
    (power : Person → Kind)
    (ascent : stage reasoning < stage understanding)
    (one : power reasoning = power understanding)
    : (reasoning ≠ understanding ∧ power reasoning = power understanding) ∧ ¬ (∀ a b, stage a < stage b → power a ≠ power b) := by
  have d : reasoning ≠ understanding := fun e => Nat.ne_of_lt ascent (congrArg stage e)
  exact ⟨⟨d,one⟩,fun all => all _ _ ascent one⟩

/-- ST I. 79.8, arg. 2 Boethius’s comparison. -/
theorem the_analogy_between_time_and_eternity_distinguishes_modes_without_already_apportioning_them_to_distinct_cognitive_powers
    (Person Kind : Type)
    (inquiry insight : Person)
    (mode faculty : Person → Kind)
    (analogy : mode inquiry ≠ mode insight)
    (one : faculty inquiry = faculty insight)
    : (inquiry ≠ insight ∧ mode inquiry ≠ mode insight) ∧ ¬ (∀ a b, mode a ≠ mode b → faculty a ≠ faculty b) := by
  exact ⟨⟨fun e => analogy (congrArg mode e),analogy⟩,fun all => all _ _ analogy one⟩

/-- ST I. 79.8, arg. 3 What humans share with other knowers. -/
theorem transferring_the_difference_between_animal_sense_and_reason_to_human_reason_and_angelic_understanding_requires_the_same_gap_in_reach
    (Person Kind : Type)
    (animal human angel : Person)
    (truth : Kind)
    (reaches : Person → Kind → Prop)
    (lower : ¬ reaches animal truth)
    (higher : reaches human truth ∧ reaches angel truth)
    : (human ≠ animal ∧ animal ≠ angel) ∧ (∃ x, reaches human x ∧ reaches angel x ∧ ¬ reaches animal x) := by
  exact ⟨⟨fun e => lower (e ▸ higher.1),fun e => lower (e ▸ higher.2)⟩,⟨truth,higher.1,higher.2,lower⟩⟩

/-- ST I. 79.8, s. c. Genesis and the rational principle. -/
theorem augustines_reading_of_genesis_locates_the_image_in_the_rational_principle_by_which_the_human_excels_other_animals
    (Person Kind : Type)
    (reason mind intelligence : Person)
    (power : Person → Kind)
    (excellence : Kind → Prop)
    (humanPrinciple : Kind)
    (reading : excellence (power reason) ∧ excellence (power mind) ∧ excellence (power intelligence))
    (unique : ∀ x, excellence x → x = humanPrinciple)
    : (power reason = power mind ∧ power mind = power intelligence) ∧ power intelligence = humanPrinciple := by
  have r := unique _ reading.1
  have m := unique _ reading.2.1
  have i := unique _ reading.2.2
  exact ⟨⟨r.trans m.symm,m.trans i.symm⟩,i⟩

/-- ST I. 79.8, co. Discovery and the examination of a conclusion. -/
theorem a_sequence_of_valid_steps_from_an_understood_principle_preserves_truth_at_the_conclusion
    (Person : Type)
    (principle conclusion : Person)
    (step : Person → Person → Prop)
    (holds : Person → Prop)
    (chain : ReasoningChain79 step principle conclusion)
    (first : holds principle)
    (sound : ∀ x y, step x y → holds x → holds y)
    : holds conclusion := by
  induction chain with
  | start => exact first
  | extend previous transition ih => exact sound _ _ transition ih

/-- ST I. 79.8, co. From movement to its term. -/
theorem simple_apprehension_at_the_start_and_judgment_at_the_end_can_be_acts_of_the_same_intellectual_power
    (Person Kind : Type)
    (reason understanding : Person)
    (principle conclusion : Kind)
    (powerAt : Kind → Person)
    (earlier : Kind → Kind → Prop)
    (start : powerAt principle = understanding)
    (finish : powerAt conclusion = reason)
    (continuous : powerAt principle = powerAt conclusion)
    (order : earlier principle conclusion)
    (strict : ∀ x, ¬ earlier x x)
    : (reason = understanding ∧ principle ≠ conclusion) ∧ earlier principle conclusion := by
  have e := reasoning_starts_and_ends_in_the_power_of_understanding Person Kind reason understanding principle conclusion powerAt start finish continuous
  exact ⟨⟨e,fun h => strict conclusion (h ▸ order)⟩,order⟩

/-- ST I. 79.8, co. What Dionysius compares. -/
theorem angelic_intuition_and_human_discourse_can_reach_intelligible_truth_with_different_natural_modes
    (Person Kind : Type)
    (angel soul : Person)
    (species mode : Person → Kind)
    (direct discursive : Kind)
    (canIntuit : Person → Prop)
    (angels : mode angel = direct)
    (souls : mode soul = discursive ∧ canIntuit soul)
    (difference : direct ≠ discursive)
    (nature : ∀ x y, species x = species y → mode x = mode y)
    : (mode angel ≠ mode soul ∧ canIntuit soul) ∧ species angel ≠ species soul := by
  have h := discursive_understanding_and_simple_intuition_can_share_a_source_in_wisdom_while_distinguishing_the_natural_modes_of_angel_and_soul Person Kind angel soul species mode direct discursive canIntuit angels souls difference nature
  exact ⟨⟨h.1.2,h.2⟩,h.1.1⟩

/-- ST I. 79.8, ad 1 Order of acts and weight of the witness. -/
theorem ordering_acts_by_their_stage_of_ascent_leaves_the_mapping_from_acts_to_powers_noninjective
    (Person Kind : Type)
    (reason intellect : Person)
    (order : Person → Nat)
    (faculty : Person → Kind)
    (successive : order reason < order intellect)
    (common : faculty reason = faculty intellect)
    : ∃ a b, a ≠ b ∧ order a < order b ∧ faculty a = faculty b := by
  exact ⟨reason,intellect,fun e => Nat.ne_of_lt successive (congrArg order e),successive,common⟩

/-- ST I. 79.8, ad 2 The point of the time analogy. -/
theorem the_temporal_order_of_a_reasoning_process_does_not_prevent_its_target_from_being_apprehended_in_one_judgment
    (Person Kind : Type)
    (first last : Person)
    (truth : Kind)
    (atTime : Person → Nat)
    (reaches : Person → Kind → Prop)
    (understandsTogether : Person → Kind → Prop)
    (elapsed : atTime first < atTime last)
    (arrival : reaches last truth)
    (atRest : ∀ t k, reaches t k → understandsTogether t k)
    : (first ≠ last ∧ understandsTogether last truth) ∧ (∃ t, atTime first < atTime t ∧ understandsTogether t truth) := by
  have c := atRest _ _ arrival
  exact ⟨⟨fun e => Nat.ne_of_lt elapsed (congrArg atTime e),c⟩,⟨last,elapsed,c⟩⟩

/-- ST I. 79.8, ad 3 A difference of perfection within a common genus. -/
theorem human_and_angelic_cognition_can_differ_in_perfection_without_falling_into_different_genera_of_apprehensible_objects
    (Person Kind : Type)
    (animal human angel : Person)
    (truth : Kind)
    (reaches : Person → Kind → Prop)
    (intellectual : Person → Prop)
    (grade : Person → Nat)
    (cases : ¬ reaches animal truth ∧ reaches human truth ∧ reaches angel truth)
    (proper : ∀ p, intellectual p ↔ reaches p truth)
    (perfection : grade human < grade angel)
    : (¬ intellectual animal ∧ intellectual human ∧ intellectual angel) ∧ human ≠ angel := by
  exact ⟨⟨fun h => cases.1 ((proper _).1 h),(proper _).2 cases.2.1,(proper _).2 cases.2.2⟩,fun e => Nat.ne_of_lt perfection (congrArg grade e)⟩

end Aquinas.Prima
