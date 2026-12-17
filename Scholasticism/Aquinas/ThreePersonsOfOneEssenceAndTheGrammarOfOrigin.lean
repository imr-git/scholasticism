import Scholasticism.Aquinas.OneEssenceAndTheOpposedPersonalRelations

namespace Aquinas.Prima

/-- ST I. 39.2, arg. 1 What Hilary is quoting. -/
theorem reading_the_synods_plural_substance_as_plural_divine_essences_would_conflict_with_one_essence
    (Kind : Type)
    (expression : Kind)
    (countedEssences : Kind → Nat)
    (objector : countedEssences expression = 3)
    : countedEssences expression ≠ 1 := by omega

/-- ST I. 39.2, arg. 2 The wording required by the objection. -/
theorem a_rule_requiring_the_exact_words_of_scripture_would_exclude_the_one_essence_formula
    (Kind : Type)
    (biblical formula : Kind)
    (literal asserted : Kind → Prop)
    (wording : literal biblical ∧ ¬ literal formula)
    (rule : ∀ x, asserted x → literal x)
    : ¬ asserted formula := by
  have h := requiring_explicit_scriptural_words_for_every_confession_would_exclude_an_uncited_formula Kind biblical formula literal asserted wording rule
  exact h.2

/-- ST I. 39.2, arg. 3 Is one nature sufficient. -/
theorem substituting_nature_for_essence_preserves_a_claim_if_the_two_expressions_enter_it_only_by_reference
    (Person Kind : Type)
    (father son : Person)
    (nature essence : Person → Kind)
    (identity : ∀ p, nature p = essence p)
    (unity : nature father = nature son)
    : essence father = essence son := (identity _).symm.trans (unity.trans (identity _))

/-- ST I. 39.2, arg. 4 The ordinary order of the genitive. -/
theorem an_unmodified_possessive_cannot_decide_the_acceptability_of_a_modified_genitive_without_a_grammar_rule
    (Kind : Type)
    (bare modified : Kind)
    (licensed : Kind → Prop)
    (usage : ¬ licensed bare)
    (transfer : licensed modified → licensed bare)
    : ¬ licensed modified := fun h => usage (transfer h)

/-- ST I. 39.2, arg. 5 The material model of the three statues. -/
theorem the_material_reading_of_from_one_essence_would_apply_to_of_one_essence_only_by_an_additional_transfer
    (Kind : Type)
    (fromOne ofOne : Kind)
    (externalMaterial permissible : Kind → Prop)
    (fromSense : externalMaterial fromOne)
    (transfer : externalMaterial fromOne → externalMaterial ofOne)
    (rule : ∀ x, externalMaterial x → ¬ permissible x)
    : ¬ permissible fromOne ∧ ¬ permissible ofOne := ⟨rule _ fromSense,rule _ (transfer fromSense)⟩

/-- ST I. 39.2, arg. 6 Three dangers of an isolated formula. -/
theorem hilarys_three_cautions_supply_distinct_possible_misreadings_of_the_same_words
    (Kind : Type)
    (names portion inheritance : Kind)
    (possible error : Kind → Prop)
    (forbidden : Prop)
    (readings : possible names ∧ possible portion ∧ possible inheritance)
    (excluded : error names ∧ error portion ∧ error inheritance)
    (ban : (∃ r, possible r ∧ error r) → forbidden)
    : (possible portion ∧ error inheritance) ∧ forbidden := ⟨⟨readings.2.1,excluded.2.2⟩,ban ⟨names,readings.1,excluded.1⟩⟩

/-- ST I. 39.2, s. c. The extent of the Nicene expression. -/
theorem the_nicene_relation_of_son_to_father_needs_a_pneumatological_premise_to_yield_the_three_person_formula
    (Person Kind : Type)
    (father son spirit : Person)
    (essence : Person → Kind)
    (nicene : essence son = essence father)
    (spiritDivine : essence spirit = essence son)
    : (essence father = essence son ∧ essence father = essence spirit) ∧ (∀ n, essence father = n → essence son = n ∧ essence spirit = n) := by
  exact ⟨⟨nicene.symm,(spiritDivine.trans nicene).symm⟩,fun n e => ⟨nicene.trans e,spiritDivine.trans (nicene.trans e)⟩⟩

/-- ST I. 39.2, s. c. A model of the two-person premise alone. -/
theorem a_two_person_consubstantiality_formula_alone_leaves_the_nature_of_a_third_subject_underdetermined

    : (∃ n : Nat, n = 0 ∧ n ≠ 1) ∧ ¬ (∀ f s t : Nat, s = f → t = f) := ⟨⟨0,rfl,by decide⟩,fun all => (by decide : (1 : Nat) ≠ 0) (all 0 0 1 rfl)⟩

/-- ST I. 39.2, co. Two grammatical directions. -/
theorem one_essence_of_three_and_three_persons_of_one_essence_can_record_the_same_distribution
    (Person Kind : Type)
    (father son spirit : Person)
    (deity : Kind)
    (essence : Person → Kind)
    (named : Person → Prop)
    (persons : named father ∧ named son ∧ named spirit)
    (shared : ∀ p, named p → essence p = deity)
    : (essence father = essence son ∧ essence son = essence spirit) ∧ (∃ n, ∀ p, named p → essence p = n) := by
  exact ⟨⟨(shared _ persons.1).trans (shared _ persons.2.1).symm,(shared _ persons.2.1).trans (shared _ persons.2.2).symm⟩,deity,shared⟩

/-- ST I. 39.2, ad 1 Which sense of substance occurs at Antioch. -/
theorem hilarys_explanation_counts_hypostases_and_leaves_the_count_of_natures_unchanged
    (Kind Person : Type)
    (persons hypostases substance : Kind)
    (subject nature : Person)
    (sense : Kind → Person)
    (greek : sense hypostases = subject)
    (translation : sense persons = sense hypostases)
    (latin : sense substance = nature)
    (distinction : subject ≠ nature)
    : (sense hypostases = sense persons ∧ sense hypostases ≠ sense substance) ∧ persons ≠ substance := by
  have h := Lombard.the_synods_three_substances_can_express_distinct_subsistences_without_three_natures persons hypostases substance subject nature sense greek translation latin distinction
  exact ⟨h,fun e => h.2 (h.1.trans (congrArg sense e))⟩

/-- ST I. 39.2, ad 2 The scriptural sense of the formula. -/
theorem the_neuter_one_and_the_plural_we_are_support_consubstantiality_without_losing_personal_distinction
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (accord : Person → Person → Prop)
    (one : nature father = nature son ∧ accord father son)
    (plural : ¬ (∃ x, father = x ∧ son = x))
    : (nature father = nature son ∧ father ≠ son) ∧ ¬ (∀ p q, p ≠ q → nature p ≠ nature q) := by
  have h := Lombard.augustines_two_clauses_in_john_exclude_both_divided_divinity_and_a_single_person father son nature accord one plural
  exact ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩

/-- ST I. 39.2, ad 3 The principle of operation and the act of being. -/
theorem two_heating_agents_exhibit_how_agreement_in_operation_can_fall_short_of_one_being
    (Kind : Type)
    (first second : Kind)
    (heats : Kind → Prop)
    (being : Kind → Kind)
    (sameAct : heats first ∧ heats second)
    (several : being first ≠ being second)
    : (∃ a b, heats a ∧ heats b ∧ being a ≠ being b) ∧ ¬ (∀ a b, heats a → heats b → being a = being b) := ⟨⟨first,second,sameAct.1,sameAct.2,several⟩,fun all => several (all _ _ sameAct.1 sameAct.2)⟩

/-- ST I. 39.2, ad 4 Peter’s virtue and a man of blood. -/
theorem a_modifier_can_license_the_genitive_of_description_which_the_bare_noun_lacks
    (Kind : Type)
    (bare modified plural : Kind)
    (specifies licensed : Kind → Prop)
    (data : ¬ specifies bare ∧ specifies modified ∧ specifies plural)
    (usageRule : ∀ x, licensed x ↔ specifies x)
    : (licensed modified ∧ licensed plural ∧ ¬ licensed bare) ∧ modified ≠ bare := by
  exact ⟨⟨(usageRule _).mpr data.2.1,(usageRule _).mpr data.2.2,fun h => data.1 ((usageRule _).mp h)⟩,fun e => data.1 (e ▸ data.2.1)⟩

/-- ST I. 39.2, ad 5 The force of the preposition from. -/
theorem the_genitive_of_form_admits_identity_where_an_expression_of_material_or_active_origin_requires_distinction
    (Kind : Type)
    (subject : Kind)
    (form source : Kind → Kind → Prop)
    (immaterial : form subject subject)
    (causality : ∀ x, ¬ source x x)
    : ¬ source subject subject ∧ ¬ (∀ x y, form x y → source x y) := ⟨causality subject,fun all => causality _ (all _ _ immaterial)⟩

/-- ST I. 39.2, ad 6 Hilary’s positive use of the formula. -/
theorem three_excluded_construals_of_consubstantiality_do_not_preclude_the_construal_by_natural_generation
    (Kind : Type)
    (birth division merged external : Kind)
    (correct admissible : Kind → Prop)
    (sound : correct birth)
    (exclusions : ¬ correct division ∧ ¬ correct merged ∧ ¬ correct external)
    (permission : ∀ x, correct x → admissible x)
    : (admissible birth ∧ birth ≠ division ∧ birth ≠ merged ∧ birth ≠ external) ∧ ¬ (∀ x, ¬ admissible x) := by
  have good := permission _ sound
  exact ⟨⟨good,fun e => exclusions.1 (e ▸ sound),fun e => exclusions.2.1 (e ▸ sound),fun e => exclusions.2.2 (e ▸ sound)⟩,fun all => all _ good⟩

end Aquinas.Prima
