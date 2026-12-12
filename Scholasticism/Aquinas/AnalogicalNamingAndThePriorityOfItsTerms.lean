import Scholasticism.Aquinas.ProperNamesUnderDistinctConceptions

namespace Aquinas.Prima

/-- ST I. 13.5, arg. 1 The barking dog and the sea dog. -/
theorem the_objectors_transfer_from_order_among_words_to_order_among_agents_requires_a_bridge
    (Kind : Type)
    (firstAgent : Kind)
    (primaryAgent univocalAgent : Kind → Prop)
    (lexicalPriority : Prop)
    (lexical : lexicalPriority)
    (first : primaryAgent firstAgent)
    (transfer : ∀ k, lexicalPriority → primaryAgent k → univocalAgent k)
    : univocalAgent firstAgent := transfer _ lexical first

/-- ST I. 13.5, arg. 2 Humanity in the divine image. -/
theorem the_image_in_genesis_excludes_equivocation_but_univocity_needs_a_binary_division
    (likeness pureEquivocation univocal : Prop)
    (genesis : likeness)
    (unrelated : pureEquivocation → ¬ likeness)
    (division : pureEquivocation ∨ univocal)
    : univocal := division.elim (fun h => False.elim (unrelated h genesis)) id

/-- ST I. 13.5, arg. 3 Measure and genus. -/
theorem the_measure_argument_assumes_the_first_measure_is_homogeneous_with_every_object_measured
    (Person : Type)
    (god creature : Person)
    (measures sameGenus commonPredicate : Person → Person → Prop)
    (first : measures god creature)
    (homogeneity : ∀ x y, measures x y → sameGenus x y)
    (predication : ∀ x y, sameGenus x y → commonPredicate x y)
    : commonPredicate god creature := predication _ _ (homogeneity _ _ first)

/-- ST I. 13.5, s. c. 1 Wisdom as a quality in a creature. -/
theorem a_difference_in_the_category_of_wisdom_excludes_identity_of_its_account
    (Kind : Type)
    (creaturely divine : Kind)
    (quality : Kind → Prop)
    (earthly : quality creaturely)
    (simplicity : ¬ quality divine)
    : creaturely ≠ divine := fun e => simplicity (e ▸ earthly)

/-- ST I. 13.5, s. c. 2 The greatest distance between giver and receiver. -/
theorem lack_of_a_common_genus_excludes_a_generic_univocal_predicate_without_deciding_whether_senses_are_related
    (Person : Type)
    (god creature : Person)
    (sameGenus univocal : Person → Person → Prop)
    (separation : ¬ sameGenus god creature)
    (condition : ∀ x y, univocal x y → sameGenus x y)
    : ¬ univocal god creature := fun h => separation (condition _ _ h)

/-- ST I. 13.5, co. The order to a first cause. -/
theorem ordered_but_unequal_senses_rule_out_both_pure_equivocation_and_univocity
    (Person Kind : Type)
    (god creature : Person)
    (divine creaturely : Kind)
    (causedBy adequate : Person → Person → Prop)
    (ordered : Kind → Kind → Prop)
    (univocal equivocal : Prop)
    (effect : causedBy creature god)
    (ordering : ∀ x y, causedBy x y → ordered creaturely divine)
    (limit : ¬ adequate creature god)
    (oneSense : divine = creaturely → adequate creature god)
    (univocity : univocal → divine = creaturely)
    (whollyUnrelated : equivocal → ¬ ordered creaturely divine)
    : ¬ univocal ∧ ¬ equivocal := by obtain ⟨o,d⟩ := analogy_has_a_common_ground_and_different_senses Person Kind god creature divine creaturely causedBy ordered adequate effect ordering limit oneSense; exact ⟨fun h => d (univocity h),fun h => whollyUnrelated h o⟩

/-- ST I. 13.5, co. Medicine, a sign of health and the healthy animal. -/
theorem a_common_focal_term_and_a_direct_relation_are_two_patterns_of_analogy
    (Kind : Type)
    (medicine urine animal : Kind)
    (causesHealth signifiesHealth ordered : Kind → Kind → Prop)
    (cases : causesHealth medicine animal ∧ signifiesHealth urine animal)
    (causalOrder : ∀ x y, causesHealth x y → ordered x y)
    (signOrder : ∀ x y, signifiesHealth x y → ordered x y)
    : (∃ k, ordered medicine k ∧ ordered urine k) ∧ ordered medicine animal := by have m := causalOrder _ _ cases.1; exact ⟨⟨animal,m,signOrder _ _ cases.2⟩,m⟩

/-- ST I. 13.5, ad 1 An agent of the species and a universal cause of it. -/
theorem a_member_of_a_species_cannot_be_the_efficient_source_of_every_member_if_self_causation_is_excluded
    (Person : Type)
    (parent : Person)
    (member : Person → Prop)
    (causes : Person → Person → Prop)
    (human : member parent)
    (priority : ¬ causes parent parent)
    : ¬ (∀ x, member x → causes parent x) := fun universalCause => priority (universalCause _ human)

/-- ST I. 13.5, ad 2 The mode of the image. -/
theorem creaturely_likeness_to_god_does_not_put_the_two_in_one_genus
    (Person : Type)
    (creature god : Person)
    (resembles sameGenus : Person → Person → Prop)
    (image : resembles creature god)
    (excess : ¬ sameGenus creature god)
    : ¬ (∀ x y, resembles x y → sameGenus x y) := fun all => excess (all _ _ image)

/-- ST I. 13.5, ad 3 The restricted rule about measures. -/
theorem the_homogeneity_rule_for_a_proportionate_measure_has_no_instance_for_the_first_measure_as_such
    (Person : Type)
    (god creature : Person)
    (measures proportionate homogeneous : Person → Person → Prop)
    (first : measures god creature)
    (outside : ¬ proportionate god creature)
    (rule : ∀ x y, proportionate x y → homogeneous x y)
    : (∃ x y, measures x y ∧ ¬ proportionate x y) ∧ (∀ x y, proportionate x y → homogeneous x y) := ⟨⟨god,creature,first,outside⟩,rule⟩

/-- ST I. 13.5, ad 4 What the two contrary arguments prove. -/
theorem both_contraries_can_exclude_univocity_while_analogy_excludes_pure_equivocation
    (differentAccount ordered univocal pureEquivocation : Prop)
    (contraries : differentAccount)
    (strict : univocal → ¬ differentAccount)
    (answer : ordered)
    (equivocation : pureEquivocation → ¬ ordered)
    : ¬ univocal ∧ ¬ pureEquivocation := ⟨fun h => strict h contraries,fun h => equivocation h answer⟩

/-- ST I. 13.6, arg. 1 What people learn to name first. -/
theorem priority_of_created_knowledge_yields_priority_of_naming_under_the_rule_that_names_follow_concepts
    (Person : Type)
    (creature god : Person)
    (knownBefore namedBefore : Person → Person → Prop)
    (experience : knownBefore creature god)
    (words : ∀ x y, knownBefore x y → namedBefore x y)
    : namedBefore creature god := words _ _ experience

/-- ST I. 13.6, arg. 2 Names drawn from creatures. -/
theorem the_metaphorical_priority_of_lion_and_stone_extends_to_all_names_only_by_an_extra_generalization
    (Kind : Type)
    (goodness : Kind)
    (drawnFromCreature metaphorical creatureFirst : Kind → Prop)
    (origin : drawnFromCreature goodness)
    (generalization : ∀ n, drawnFromCreature n → metaphorical n)
    (transfer : ∀ n, metaphorical n → creatureFirst n)
    : creatureFirst goodness := transfer _ (generalization _ origin)

/-- ST I. 13.6, arg. 3 Healthy medicine as a derivative use. -/
theorem the_medicine_analogy_yields_secondary_predication_only_for_a_purely_causal_name
    (Kind : Type)
    (good : Kind)
    (divineUse onlyCausal secondary : Kind → Prop)
    (attribution : divineUse good)
    (reduction : ∀ n, divineUse n → onlyCausal n)
    (medicine : ∀ n, onlyCausal n → secondary n)
    : secondary good := medicine _ (reduction _ attribution)

/-- ST I. 13.6, s. c. From whom every fatherhood is named. -/
theorem ephesians_orders_every_participated_fatherhood_to_the_father_on_the_reading_of_the_contrary
    (Person : Type)
    (father : Person)
    (participated : Person → Prop)
    (namedFrom prior : Person → Person → Prop)
    (paul : ∀ p, participated p → namedFrom p father)
    (sourceOrder : ∀ p q, namedFrom p q → prior q p)
    : ∀ p, participated p → prior father p := fun p h => sourceOrder _ _ (paul _ h)

/-- ST I. 13.6, co. The focal term in a definition. -/
theorem definitions_of_secondary_health_terms_refer_to_the_health_of_the_animal
    (Kind : Type)
    (medicine sign animal : Kind)
    (definitionUses prior : Kind → Kind → Prop)
    (health : definitionUses medicine animal ∧ definitionUses sign animal)
    (priority : ∀ x y, definitionUses x y → prior y x)
    : prior animal medicine ∧ prior animal sign := ⟨priority _ _ health.1,priority _ _ health.2⟩

/-- ST I. 13.6, co. The order of reality and the order of imposition. -/
theorem two_opposite_priorities_hold_together_for_the_same_name_of_a_pure_perfection
    (Person Kind : Type)
    (god creature : Person)
    (good : Kind)
    (proper : Kind → Prop)
    (flows learned priorReality priorNaming : Person → Person → Kind → Prop)
    (name : proper good)
    (source : ∀ n, proper n → flows creature god n)
    (learning : ∀ n, proper n → learned god creature n)
    (origin : ∀ x y n, flows x y n → priorReality y x n)
    (speech : ∀ x y n, learned x y n → priorNaming y x n)
    : priorReality god creature good ∧ priorNaming creature god good := opposed_priorities_of_reality_and_naming Person Kind god creature proper flows learned priorReality priorNaming source learning origin speech _ name

/-- ST I. 13.6, ad 1 What the first objection establishes. -/
theorem a_priority_in_imposition_can_be_conceded_together_with_reverse_priority_in_perfection
    (Kind : Type)
    (good : Kind)
    (creatureFirstNamed godFirstInReality : Kind → Prop)
    (order : creatureFirstNamed good ∧ godFirstInReality good)
    : ¬ (∀ n, creatureFirstNamed n → ¬ godFirstInReality n) := fun all => all _ order.1 order.2

/-- ST I. 13.6, ad 2 The restricted analogy of lion. -/
theorem a_metaphor_and_a_perfection_name_need_not_have_the_same_order_in_reality
    (Kind : Type)
    (lion good : Kind)
    (borrowed creatureFirst : Kind → Prop)
    (metaphor : borrowed lion ∧ creatureFirst lion)
    (perfection : borrowed good ∧ ¬ creatureFirst good)
    : (∃ n, borrowed n ∧ creatureFirst n) ∧ ¬ (∀ n, borrowed n → creatureFirst n) := ⟨⟨lion,metaphor⟩,fun all => perfection.2 (all _ perfection.1)⟩

/-- ST I. 13.6, ad 3 What the third objection would require. -/
theorem the_argument_from_healthy_medicine_needs_causation_to_exhaust_the_name
    (Kind : Type)
    (goodness : Kind)
    (causal intrinsic onlyCausal : Kind → Prop)
    (both : causal goodness ∧ intrinsic goodness)
    (meaning : ∀ n, onlyCausal n → ¬ intrinsic n)
    : causal goodness ∧ ¬ onlyCausal goodness := ⟨both.1,fun h => meaning _ h both.2⟩

end Aquinas.Prima
