import Scholasticism.Aquinas.TheAssentOfFaithAndRevealedSigns

namespace Aquinas.Prima

/-- ST I. 13.1, arg. 1 The nameless and the question in Proverbs. -/
theorem the_dionysian_denial_requires_all_reference_to_be_adequate_to_the_divine_essence
    (Kind : Type)
    (names adequatelyNames : Kind → Prop)
    (denial : ∀ n, ¬ adequatelyNames n)
    (identification : ∀ n, names n → adequatelyNames n)
    : ¬ (∃ n, names n) := fun ⟨n,h⟩ => denial n (identification _ h)

/-- ST I. 13.1, arg. 2 A simple and subsistent subject. -/
theorem the_abstract_concrete_dilemma_excludes_all_names_only_with_two_semantic_bridges
    (Kind : Type)
    (names concrete abstractName : Kind → Prop)
    (composite incomplete : Prop)
    (division : ∀ k, names k → concrete k ∨ abstractName k)
    (firstBridge : ∀ k, names k → concrete k → composite)
    (secondBridge : ∀ k, names k → abstractName k → incomplete)
    (divine : ¬ composite ∧ ¬ incomplete)
    : ¬ (∃ k, names k) := fun ⟨k,h⟩ => (division _ h).elim (fun c => divine.1 (firstBridge _ h c)) (fun s => divine.2 (secondBridge _ h s))

/-- ST I. 13.1, arg. 3 Noun, verb and pronoun. -/
theorem the_grammatical_objection_uses_an_exhaustive_division_and_reads_each_form_as_a_real_condition
    (noun verb demonstrative relative quality temporal sensible antecedent names : Prop)
    (forms : names → noun ∨ verb ∨ demonstrative ∨ relative)
    (nouns : noun → quality)
    (verbs : verb → temporal)
    (pointing : demonstrative → sensible)
    (anaphora : relative → antecedent)
    (source : antecedent → noun ∨ verb ∨ demonstrative)
    (divine : ¬ quality ∧ ¬ temporal ∧ ¬ sensible)
    : ¬ names := by intro h; have n : ¬ noun := fun t => divine.1 (nouns t); have v : ¬ verb := fun t => divine.2.1 (verbs t); have d : ¬ demonstrative := fun t => divine.2.2 (pointing t); have prior : ¬ antecedent := fun a => (source a).elim n (fun z => z.elim v d); exact (forms h).elim n (fun z => z.elim v (fun y => y.elim d (fun r => prior (anaphora r))))

/-- ST I. 13.1, s. c. Two witnesses to the Song of Moses. -/
theorem either_biblical_wording_of_exodus_fifteen_supplies_a_name_for_the_divine_subject
    (Kind Person : Type)
    (mighty divineName : Kind)
    (god : Person)
    (namedInLatin namedInHebrew refers : Kind → Person → Prop)
    (latin : namedInLatin mighty god)
    (hebrew : namedInHebrew divineName god)
    (latinUse : ∀ n p, namedInLatin n p → refers n p)
    (hebrewUse : ∀ n p, namedInHebrew n p → refers n p)
    : refers mighty god ∧ refers divineName god ∧ (∃ n, refers n god) := ⟨latinUse _ _ latin,hebrewUse _ _ hebrew,⟨mighty,latinUse _ _ latin⟩⟩

/-- ST I. 13.1, co. The path from effect to word. -/
theorem a_created_effect_can_supply_a_concept_and_then_a_word_referring_to_a_cause_it_does_not_define
    (Kind : Type)
    (effect concept word god : Kind)
    (knownEffect : Kind → Prop)
    (derivedFrom expresses refers definesNature : Kind → Kind → Prop)
    (observed : knownEffect effect ∧ derivedFrom concept effect)
    (reached : ∀ c e, knownEffect e → derivedFrom c e → refers c god)
    (speech : expresses word concept)
    (transfer : ∀ n c, expresses n c → refers c god → refers n god)
    (limitation : ¬ definesNature word god)
    : refers word god ∧ ¬ definesNature word god := ⟨transfer _ _ speech (reached _ _ observed.1 observed.2),limitation⟩

/-- ST I. 13.1, ad 1 What exceeds a name. -/
theorem a_name_can_reach_what_exceeds_its_concepts_adequacy
    (Kind Person : Type)
    (god : Person)
    (conceptOf : Kind → Kind)
    (refers comprehends : Kind → Person → Prop)
    (ourName : Kind → Prop)
    (exampleName : ∃ n, ourName n ∧ refers (conceptOf n) god)
    (excess : ∀ n, ourName n → ¬ comprehends (conceptOf n) god)
    : ¬ (∀ n, ourName n → refers (conceptOf n) god → comprehends (conceptOf n) god) := by obtain ⟨n,o,r,h⟩ := a_name_reaches_its_object_through_a_concept Person Kind Kind god conceptOf refers comprehends ourName exampleName excess; exact fun all => h (all _ o r)

/-- ST I. 13.1, ad 2 Whiteness, the white thing, and the difference of grammatical forms. -/
theorem the_abstract_and_the_concrete_can_mark_different_features_of_one_referent
    (Kind Person : Type)
    (abstractName concreteName : Kind)
    (god : Person)
    (denotes : Kind → Person)
    (marksForm marksSubsistent : Kind → Prop)
    (forms : marksForm abstractName ∧ marksSubsistent concreteName)
    (subject : denotes abstractName = god ∧ denotes concreteName = god)
    : denotes abstractName = denotes concreteName ∧ marksForm abstractName ∧ marksSubsistent concreteName := ⟨subject.1.trans subject.2.symm,forms⟩

/-- ST I. 13.1, ad 3 Tense without change in the subject. -/
theorem terms_with_temporal_grammar_can_refer_to_one_unchanging_divine_subject
    (Kind : Type)
    (past future : Kind)
    (included : Kind → Prop)
    (state : Kind → Nat)
    (both : included past ∧ included future)
    (references : past ≠ future)
    (eternal : state past = state future)
    : ¬ (∀ x y, included x → included y → x ≠ y → state x ≠ state y) := by obtain ⟨x,y,d,l,r,s⟩ := distinct_tenses_can_refer_to_different_times_included_in_one_unchanged_eternity Kind past future included state both references eternal; exact fun all => all _ _ l r d s

/-- ST I. 13.1, ad 3 A demonstrative that points to what is understood. -/
theorem intellectual_demonstration_can_supply_the_antecedent_of_a_relative_pronoun
    (Kind : Type)
    (god : Kind)
    (understood sensible pointedTo referable : Kind → Prop)
    (object : understood god ∧ ¬ sensible god)
    (demonstration : ∀ k, understood k → pointedTo k)
    (relativeUse : ∀ k, pointedTo k → referable k)
    : referable god ∧ ¬ sensible god := ⟨relativeUse _ (demonstration _ object.1),object.2⟩

end Aquinas.Prima
