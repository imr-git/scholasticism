import Scholasticism.Aquinas.LogicalConsequenceAndTheTimeOfDiscovery

namespace Aquinas.Prima

/-- ST I. 58.4, arg. 1 Several conceptions. -/
theorem requiring_the_combination_of_every_distinct_pair_of_conceptions_would_require_composition_even_across_separate_acts
    (Kind : Type)
    (left right : Kind)
    (whenSeen : Kind → Nat)
    (combines : Kind → Kind → Prop)
    (successive : whenSeen left < whenSeen right)
    (principle : ∀ x y, x ≠ y → combines x y)
    : combines left right ∧ ¬ (∀ x y, combines x y → whenSeen x = whenSeen y) := by
  have d : left ≠ right := by intro e; subst right; omega
  exact ⟨principle _ _ d,fun all => (Nat.ne_of_lt successive) (all _ _ (principle _ _ d))⟩

/-- ST I. 58.4, arg. 2 From opposed natures to opposed judgments. -/
theorem ordering_pairs_by_opposition_only_imposes_different_species_on_a_contradictory_pair_if_the_need_for_two_species_is_monotone_in_that_order
    (Kind : Type)
    (natures contradictories : Kind)
    (distance : Kind → Nat)
    (requiresTwo : Kind → Prop)
    (given : requiresTwo natures)
    (ordered : distance natures < distance contradictories)
    (transfer : ∀ p q, distance p ≤ distance q → requiresTwo p → requiresTwo q)
    : requiresTwo contradictories ∧ natures ≠ contradictories := by
  refine ⟨transfer _ _ (Nat.le_of_lt ordered) given,?_⟩
  intro e
  subst contradictories
  omega

/-- ST I. 58.4, arg. 3 What the words said to Mary manifest. -/
theorem angelic_utterance_of_an_affirmation_and_a_negation_gives_evidence_of_both_contents_while_an_inference_to_two_intellectual_performances_needs_another_rule
    (Kind : Type)
    (affirmative negative : Kind)
    (utters knows composes : Kind → Prop)
    (speech : utters affirmative ∧ utters negative)
    (signification : ∀ p, utters p → knows p)
    : (knows affirmative ∧ knows negative) ∧ ((∀ p, utters p → composes p) → composes affirmative ∧ composes negative) := by
  exact ⟨⟨signification _ speech.1,signification _ speech.2⟩,fun mirrors => ⟨mirrors _ speech.1,mirrors _ speech.2⟩⟩

/-- ST I. 58.4, s. c. Dionysius and Aristotle. -/
theorem simple_apprehension_and_assembling_understood_terms_are_exclusive_descriptions_of_one_act_under_the_stated_division
    (Kind : Type)
    (gaze : Kind)
    (simple divides combines : Kind → Prop)
    (dionysius : simple gaze)
    (unity : ∀ a, simple a → ¬ divides a)
    (joining : ∀ a, combines a → divides a)
    : ¬ combines gaze ∧ ¬ (∀ a, simple a → combines a) := by
  have n := fun h => unity _ dionysius (joining _ h)
  exact ⟨n,fun all => n (all _ dionysius)⟩

/-- ST I. 58.4, co. What follows from the subject’s account. -/
theorem immediate_access_to_every_naturally_determined_predication_precludes_acquisition_by_later_composition_in_both_positive_and_negative_cases
    (Kind : Type)
    (belongs excluded seenAtFirst needsJoining : Kind → Prop)
    (positive : ∀ p, belongs p → seenAtFirst p)
    (negative : ∀ p, excluded p → seenAtFirst p)
    (learning : ∀ p, needsJoining p → ¬ seenAtFirst p)
    : ∀ p, belongs p ∨ excluded p → seenAtFirst p ∧ ¬ needsJoining p := by
  intro p h
  have k := h.elim (positive p) (negative p)
  exact ⟨k,fun j => learning p j k⟩

/-- ST I. 58.4, co. Composition as an object. -/
theorem the_complexity_of_what_is_understood_does_not_require_the_understanding_itself_to_be_composite
    (Person Kind : Type)
    (thing : Person)
    (account : Kind)
    (sees : Person → Kind → Prop)
    (presents : Kind → Person → Prop)
    (simple complexContent composedAct : Person → Prop)
    (grasp : sees thing account)
    (scope : presents account thing)
    (insight : ∀ x f, sees x f → presents f x → simple x)
    (object : complexContent thing)
    (unity : ∀ x, simple x → ¬ composedAct x)
    : simple thing ∧ ¬ (∀ x, complexContent x → composedAct x) := by
  have k := simple_intuition_of_complex_truths Person Kind thing account sees presents simple grasp scope insight
  exact ⟨k,fun all => unity _ k (all _ object)⟩

/-- ST I. 58.4, ad 1 Which plurality constitutes composition. -/
theorem a_plurality_of_terms_suffices_for_an_attribution_only_when_a_predicative_link_is_also_present
    (Kind : Type)
    (one other : Kind)
    (held : Kind → Prop)
    (attributes removes : Kind → Kind → Prop)
    (thoughts : held one ∧ held other)
    (two : one ≠ other)
    (separate : ¬ attributes one other ∧ ¬ removes one other)
    : (∃ x y, held x ∧ held y ∧ x ≠ y) ∧ ¬ (∀ x y, held x → held y → x ≠ y → attributes x y ∨ removes x y) := by
  refine ⟨⟨one,other,thoughts.1,thoughts.2,two⟩,?_⟩
  intro all
  exact (all _ _ thoughts.1 thoughts.2 two).elim separate.1 separate.2

/-- ST I. 58.4, ad 2 Contradiction and intelligibility. -/
theorem the_truth_of_an_affirmation_on_one_interpretation_determines_the_falsity_of_its_contradictory_on_that_same_interpretation
    (statement alternative : Prop)
    (sameVerdict : statement ↔ alternative)
    : (¬ statement ↔ ¬ alternative) ∧ (statement → ¬ (¬ alternative)) := by
  exact ⟨⟨fun n a => n (sameVerdict.mpr a),fun n s => n (sameVerdict.mp s)⟩,fun s n => n (sameVerdict.mp s)⟩

/-- ST I. 58.4, ad 3 Speech as the sign of understanding. -/
theorem affirmative_and_negative_speech_can_manifest_knowledge_of_both_contents_without_manifesting_a_compositional_mode_of_knowing
    (Kind : Type)
    (yes no : Kind)
    (utters knows simple builds : Kind → Prop)
    (speech : utters yes ∧ utters no)
    (signifies : ∀ p, utters p → knows p)
    (insight : simple yes ∧ simple no)
    (mode : ∀ p, simple p → ¬ builds p)
    : (knows yes ∧ knows no) ∧ (¬ builds yes ∧ ¬ builds no) ∧ ¬ (∀ p, utters p → builds p) := by
  have k := angelic_utterance_of_an_affirmation_and_a_negation_gives_evidence_of_both_contents_while_an_inference_to_two_intellectual_performances_needs_another_rule Kind yes no utters knows builds speech signifies
  exact ⟨k.1,⟨mode _ insight.1,mode _ insight.2⟩,fun all => mode _ insight.1 (all _ speech.1)⟩

end Aquinas.Prima
