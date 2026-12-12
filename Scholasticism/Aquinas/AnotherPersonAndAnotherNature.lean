import Scholasticism.Lombard.FractionSacrificeAndMinisterArguments
import Scholasticism.Lombard.EssenceAndOriginArguments
import Scholasticism.Lombard.PredicationArguments
import Scholasticism.Aquinas.AThreefoldPersonalCountWithinOneNature

namespace Aquinas.Prima

/-- ST I. 31.2, arg. 1 What the objection takes other to imply. -/
theorem augustines_exclusion_of_diversity_would_preclude_another_subject_if_other_always_signified_another_essence
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (other diverse : Person → Person → Prop)
    (lexical : ∀ p q, other p q → nature p ≠ nature q)
    (diversity : ∀ p q, nature p ≠ nature q → diverse p q)
    (authority : ¬ diverse son father)
    : ¬ other son father ∧ ¬ (∃ p, p = son ∧ other p father) := by
  have h : ¬ other son father := fun d => authority (diversity _ _ (lexical _ _ d))
  exact ⟨h,by rintro ⟨p,rfl,e⟩; exact h e⟩

/-- ST I. 31.2, arg. 2 The unstated scope of difference. -/
theorem a_difference_required_for_each_otherness_would_contradict_ambrose_only_if_it_were_a_substantial_difference
    (Person Kind : Type)
    (son father : Person)
    (other : Person → Person → Prop)
    (different : Kind → Person → Person → Prop)
    (nature : Person → Kind)
    (fromOther : ∀ p q, other p q → (∃ k, different k p q))
    (everyMode : ∀ k p q, different k p q → nature p ≠ nature q)
    (common : nature son = nature father)
    : (¬ (∃ k, different k son father)) ∧ ¬ other son father := by
  have n : ¬ ∃ k, different k son father := by
    rintro ⟨k,h⟩
    exact everyMode _ _ _ h common
  exact ⟨n,fun h => n (fromOther _ _ h)⟩

/-- ST I. 31.2, arg. 3 Hilary’s three exclusions. -/
theorem deriving_alien_from_other_would_preclude_personal_otherness_under_hilarys_exclusion
    (Kind : Type)
    (son father : Kind)
    (alien other : Kind → Kind → Prop)
    (exclusion : ¬ alien son father)
    (derivation : ∀ p q, other p q → alien p q)
    : ¬ other son father ∧ ¬ (other son father ∧ son ≠ father) := by
  have n : ¬ other son father := fun h => exclusion (derivation _ _ h)
  exact ⟨n,fun h => n h.1⟩

/-- ST I. 31.2, arg. 4 The two inflections. -/
theorem equating_the_truth_conditions_of_alius_and_aliud_would_transfer_a_personal_distinction_to_nature
    (Person Kind : Type)
    (son father : Person)
    (nature : Person → Kind)
    (masculine neuter : Person → Person → Prop)
    (affirm : masculine son father)
    (interchange : ∀ p q, masculine p q → neuter p q)
    (substantial : ∀ p q, neuter p q → nature p ≠ nature q)
    : neuter son father ∧ nature son ≠ nature father := ⟨interchange _ _ affirm,substantial _ _ (interchange _ _ affirm)⟩

/-- ST I. 31.2, s. c. Fulgentius in the two scholastic books. -/
theorem the_fulgentian_distinction_of_three_whos_and_one_what_supplies_no_second_essence
    (Person Kind : Type)
    (father son spirit : Person)
    (nature : Person → Kind)
    (distinct : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    (common : nature father = nature son ∧ nature father = nature spirit)
    : ∀ p, p = father ∨ p = son ∨ p = spirit → (∃ q, (q = father ∨ q = son ∨ q = spirit) ∧ q ≠ p ∧ nature q = nature p) := by
  intro p e
  rcases e with rfl|rfl|rfl
  · exact ⟨son,Or.inr (Or.inl rfl),Ne.symm distinct.1,common.1.symm⟩
  · exact ⟨father,Or.inl rfl,distinct.1,common.1⟩
  · exact ⟨father,Or.inl rfl,distinct.2.1,common.2⟩

/-- ST I. 31.2, co. Two possible losses of meaning. -/
theorem two_opposed_readings_of_other_are_excluded_by_the_same_case_of_generation_under_a_common_nature
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (generates separated namedOther : Person → Person → Prop)
    (origin : generates father son)
    (opposed : ∀ p, ¬ generates p p)
    (unity : nature father = nature son)
    (division : ∀ p q, separated p q → nature p ≠ nature q)
    (designation : ∀ p q, p ≠ q → namedOther p q)
    : (father ≠ son ∧ namedOther father son ∧ ¬ separated father son) ∧ ¬ (∀ p q, namedOther p q → nature p ≠ nature q) ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  have h := Lombard.distinction_by_generation_permits_other_personal_designations_without_either_separation_or_another_divinity father son nature generates separated namedOther origin opposed unity division designation
  have d : father ≠ son := fun e => opposed son (e ▸ origin)
  exact ⟨⟨d,h.1⟩,h.2,fun r => d (r _ _ unity)⟩

/-- ST I. 31.2, co. The premises behind three cautions. -/
theorem separation_disparity_and_alienation_would_each_remove_a_different_confessed_perfection
    (Kind : Type)
    (father son : Kind)
    (separate disparate alien : Kind → Kind → Prop)
    (parts : Kind → Prop)
    (equal alike : Kind → Kind → Prop)
    (unity : ¬ parts father)
    (degree : equal father son)
    (kinship : alike father son)
    (partition : ∀ p q, separate p q → parts p)
    (grades : ∀ p q, disparate p q → ¬ equal p q)
    (strangeness : ∀ p q, alien p q → ¬ alike p q)
    : ¬ separate father son ∧ ¬ disparate father son ∧ ¬ alien father son := ⟨fun t => unity (partition _ _ t),fun t => grades _ _ t degree,fun t => strangeness _ _ t kinship⟩

/-- ST I. 31.2, co. A unique Son and a communicated nature. -/
theorem one_son_does_not_make_the_divine_nature_private_to_one_bearer_or_remove_the_order_of_origin
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (filial divine : Person → Prop)
    (generates : Person → Person → Prop)
    (sonship : filial son ∧ (∀ p, filial p → p = son))
    (origin : generates father son)
    (direction : ∀ p q, generates p q → ¬ generates q p)
    (natureData : divine father ∧ divine son ∧ nature father = nature son)
    : (∀ p q, filial p → filial q → p = q) ∧ (∃ p q, divine p ∧ divine q ∧ p ≠ q ∧ nature p = nature q) ∧ ¬ generates son father := by
  have rev := direction _ _ origin
  have d : father ≠ son := by
    intro e
    subst son
    exact rev origin
  exact ⟨fun p q x y => (sonship.2 p x).trans (sonship.2 q y).symm,⟨father,son,natureData.1,natureData.2.1,d,natureData.2.2⟩,rev⟩

/-- ST I. 31.2, co. Why the choice of a word can matter. -/
theorem a_term_with_a_true_intended_referent_can_also_direct_a_hearer_to_a_rival_referent
    (Person Kind : Type)
    (speaker hearer : Person)
    (name lord idol : Kind)
    (intends hears : Person → Kind → Kind)
    (signifies : Kind → Kind → Prop)
    (meanings : signifies name lord ∧ signifies name idol)
    (different : lord ≠ idol)
    (speech : intends speaker name = lord)
    (reception : hears hearer name = idol)
    : (signifies name (intends speaker name) ∧ signifies name (hears hearer name)) ∧ intends speaker name ≠ hears hearer name ∧ ¬ (∀ p q, intends p name = hears q name) := by
  have d : intends speaker name ≠ hears hearer name := by simpa only [speech,reception] using different
  exact ⟨⟨speech ▸ meanings.1,reception ▸ meanings.2⟩,d,fun t => d (t _ _)⟩

/-- ST I. 31.2, co. The choice between two names in Hosea. -/
theorem the_gloss_on_hosea_tests_whether_having_a_sound_sense_is_enough_to_license_a_public_use
    (Kind : Type)
    (issi baali : Kind)
    (soundSense recallsIdol licensed : Kind → Prop)
    (good : soundSense issi ∧ soundSense baali)
    (usage : ¬ recallsIdol issi ∧ recallsIdol baali)
    (permitted : ∀ n, soundSense n → ¬ recallsIdol n → licensed n)
    (avoidance : ∀ n, recallsIdol n → ¬ licensed n)
    : (licensed issi ∧ ¬ licensed baali) ∧ (∃ n, soundSense n ∧ ¬ licensed n) ∧ ¬ (∀ n, soundSense n → licensed n) := by
  have h := Lombard.a_name_with_a_sound_marital_sense_can_still_be_unsuitable_in_worship_because_it_can_recall_an_idol issi baali soundSense recallsIdol licensed good usage permitted avoidance
  exact ⟨h.1,⟨baali,good.2,h.1.2⟩,h.2⟩

/-- ST I. 31.2, ad 1 Two uses of substance. -/
theorem distinction_of_hypostasis_suffices_for_personal_otherness_while_natural_diversity_requires_another_essence
    (Person Kind : Type)
    (son father : Person)
    (nature : Person → Kind)
    (opposed : Person → Person → Prop)
    (relation : opposed son father)
    (different : ∀ p, ¬ opposed p p)
    (same : nature son = nature father)
    : (son ≠ father ∧ nature son = nature father) ∧ ¬ (∀ p q, p ≠ q → nature p ≠ nature q) := by
  have h := another_person_with_the_same_nature Person Kind son father nature opposed relation different same
  exact ⟨⟨h.1,same⟩,fun r => h.2 (r _ _ h.1)⟩

/-- ST I. 31.2, ad 2 What kind of form is meant. -/
theorem a_relative_property_treated_as_a_form_can_distinguish_hypostases_with_one_substantial_form
    (Person Kind : Type)
    (father son : Person)
    (property form : Person → Kind)
    (relative : property father ≠ property son)
    (scripture : form father = form son)
    : father ≠ son ∧ ¬ (∀ p q, property p ≠ property q → form p ≠ form q) := by
  have d := Lombard.different_personal_properties_require_distinct_bearers father son property relative
  exact ⟨d,fun r => r _ _ relative scripture⟩

/-- ST I. 31.2, ad 3 Alien and other. -/
theorem the_sons_origin_from_the_father_gives_another_subject_without_supplying_a_stranger
    (Kind : Type)
    (son father : Kind)
    (fromSource alike alien : Kind → Kind → Prop)
    (birth : fromSource son father)
    (distinction : ∀ p, ¬ fromSource p p)
    (likeness : alike son father)
    (extrinsic : ∀ p q, alien p q → ¬ alike p q)
    : (son ≠ father ∧ ¬ alien son father) ∧ ¬ (∀ p q, p ≠ q → alien p q) := by
  have d : son ≠ father := fun e => distinction father (e ▸ birth)
  have n : ¬ alien son father := fun h => extrinsic _ _ h likeness
  exact ⟨⟨d,n⟩,fun r => n (r _ _ d)⟩

/-- ST I. 31.2, ad 4 Who and what. -/
theorem different_answers_to_who_and_the_same_answer_to_what_support_alius_and_unum_in_this_construction
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (generates : Person → Person → Prop)
    (origin : generates father son)
    (opposed : ∀ p, ¬ generates p p)
    (shared : nature son = nature father)
    : (son ≠ father ∧ nature son = nature father) ∧ (father ≠ son ∧ nature father = nature son) := by
  have h := Lombard.to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son father son nature generates origin opposed shared
  exact ⟨⟨h.2.1,h.1⟩,Ne.symm h.2.1,h.1.symm⟩

end Aquinas.Prima
