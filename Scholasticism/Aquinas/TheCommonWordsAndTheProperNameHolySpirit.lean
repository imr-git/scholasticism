import Scholasticism.Aquinas.PerfectLikenessAndTheDistinctModesOfProcession

namespace Aquinas.Prima

/-- ST I. 36.1, arg. 1 Spiritual language in Hilary. -/
theorem three_different_referents_for_spirit_of_god_prevent_assigning_a_single_referent_to_every_occurrence
    (Kind Person : Type)
    (anointing exorcism outpouring : Kind)
    (father son spirit : Person)
    (referent : Kind → Person)
    (usesSpirit : Kind → Prop)
    (texts : usesSpirit anointing ∧ usesSpirit exorcism ∧ usesSpirit outpouring)
    (readings : referent anointing = father ∧ referent exorcism = son ∧ referent outpouring = spirit)
    (distinct : father ≠ son)
    : (∃ t, usesSpirit t ∧ referent t = spirit) ∧ ¬ (∀ t s, usesSpirit t → usesSpirit s → referent t = referent s) := by
  refine ⟨⟨outpouring,texts.2.2,readings.2.2⟩,?_⟩
  intro all
  exact distinct (readings.1.symm.trans ((all _ _ texts.1 texts.2.1).trans readings.2.1))

/-- ST I. 36.1, arg. 2 The missing grammatical correlative. -/
theorem requiring_every_personal_title_to_be_grammatically_relative_would_exclude_the_two_word_description
    (Kind : Type)
    (title : Kind)
    (personal relativeGrammar : Kind → Prop)
    (demand : ∀ n, personal n → relativeGrammar n)
    (grammar : ¬ relativeGrammar title)
    : ¬ personal title := fun h => grammar (demand _ h)

/-- ST I. 36.1, arg. 3 Moses and Elijah. -/
theorem transferring_the_constraint_on_our_son_to_every_personal_title_would_disqualify_the_spirit_of_moses_or_elijah
    (Kind : Type)
    (moses elijah : Kind)
    (assignedHuman : Kind → Prop)
    (proper : Prop)
    (readings : assignedHuman moses ∧ assignedHuman elijah)
    (exclusion : proper → (∀ p, ¬ assignedHuman p))
    : ¬ proper := fun h => exclusion h moses readings.1

/-- ST I. 36.1, s. c. The third heavenly witness. -/
theorem the_spirit_named_in_the_longer_latin_witness_list_can_be_a_person_without_being_identical_to_the_other_witness
    (Person Kind : Type)
    (father word spirit : Person)
    (testimony nature : Person → Kind)
    (godhead : Kind)
    (divine person : Person → Prop)
    (distinction : father ≠ word)
    (witness : testimony father = testimony word ∧ testimony word = testimony spirit)
    (three : divine father ∧ divine word ∧ divine spirit)
    (unity : ∀ p, divine p → nature p = godhead)
    (interpretation : person father ∧ person word ∧ person spirit)
    : (person spirit ∧ nature father = nature spirit) ∧ ¬ (∀ x y, testimony x = testimony y → x = y) := by
  have h := a_heavenly_witness_text_can_preserve_distinct_witnesses_while_speaking_of_one_godhead Person Kind father word spirit testimony nature godhead divine distinction witness three unity
  exact ⟨⟨interpretation.2.2,h.1.1⟩,h.2⟩

/-- ST I. 36.1, co. A name established by use. -/
theorem the_absence_of_an_underived_conventional_name_for_a_procession_does_not_prevent_a_scriptural_title_from_picking_out_its_person
    (Kind Person : Type)
    (designation : Kind)
    (spirit : Person)
    (byUsage : Kind → Person → Prop)
    (unborrowed : Kind → Prop)
    (text : byUsage designation spirit)
    (borrowed : ¬ unborrowed designation)
    (fixed : ∀ p, byUsage designation p → p = spirit)
    : (∃ n, ¬ unborrowed n ∧ byUsage n spirit) ∧ (∀ p q, byUsage designation p → byUsage designation q → p = q) := ⟨⟨designation,borrowed,text⟩,fun p q x y => (fixed p x).trans (fixed q y).symm⟩

/-- ST I. 36.1, co. Augustine’s explanation from what is common. -/
theorem a_name_composed_of_two_shared_terms_can_designate_what_father_and_son_have_in_common_personally
    (Person Kind : Type)
    (father spirit : Person)
    (deity : Kind)
    (nature : Person → Kind)
    (holy spiritual : Kind → Prop)
    (title : Person → Prop)
    (unity : ∀ p, nature p = deity)
    (sanctity : holy deity)
    (incorporeal : spiritual deity)
    (use : ∀ p, title p → p = spirit)
    (persons : father ≠ spirit)
    (naming : title spirit)
    : (holy (nature father) ∧ spiritual (nature father)) ∧ (title spirit ∧ ¬ title father) := by
  have h := Lombard.the_shared_essential_predicates_holy_and_spirit_do_not_distribute_the_proper_personal_designation father spirit deity nature holy spiritual title unity sanctity incorporeal use persons
  exact ⟨h.1 father,naming,h.2⟩

/-- ST I. 36.1, co. Breath, love and holiness. -/
theorem the_two_parts_of_the_title_fit_the_impulse_of_love_and_its_divine_object
    (Person : Type)
    (spirit : Person)
    (loving moves towardGod holy bodily : Person → Prop)
    (origin : loving spirit)
    (impulse : ∀ p, loving p → moves p)
    (objectRule : ∀ p, loving p → towardGod p)
    (sanctity : ∀ p, towardGod p → holy p)
    (immaterial : ¬ bodily spirit)
    : (moves spirit ∧ holy spirit) ∧ ¬ (∀ p, moves p → bodily p) := by
  have h := spirit_and_holiness_fit_the_procession_of_love Person spirit loving towardGod moves holy origin impulse objectRule sanctity
  exact ⟨h,fun all => immaterial (all _ h.1)⟩

/-- ST I. 36.1, ad 1 One designation and two words. -/
theorem the_two_predicates_taken_distributively_and_the_single_personal_title_have_different_extensions
    (Person : Type)
    (father son spirit : Person)
    (holy spiritual title : Person → Prop)
    (common : ∀ p, holy p ∧ spiritual p)
    (personal : ∀ p, title p ↔ p = spirit)
    (distinction : father ≠ spirit ∧ son ≠ spirit)
    : (holy father ∧ spiritual father ∧ ¬ title father) ∧ (holy son ∧ spiritual son ∧ ¬ title son) ∧ title spirit := ⟨⟨(common _).1,(common _).2,fun h => distinction.1 ((personal _).mp h)⟩,⟨(common _).1,(common _).2,fun h => distinction.2 ((personal _).mp h)⟩,(personal _).mpr rfl⟩

/-- ST I. 36.1, ad 2 The one breathed forth. -/
theorem a_title_without_a_grammatical_correlative_can_identify_its_bearer_by_a_relation_of_origin
    (Kind Person : Type)
    (fixed breathed : Kind)
    (spirit source : Person)
    (bearer : Kind → Person)
    (marked : Kind → Prop)
    (fromSource : Person → Person → Prop)
    (naming : bearer fixed = spirit ∧ bearer breathed = spirit)
    (grammar : ¬ marked fixed ∧ marked breathed)
    (origin : fromSource spirit source)
    : (fromSource (bearer fixed) source ∧ fromSource (bearer breathed) source) ∧ ¬ (∀ n, fromSource (bearer n) source → marked n) := by
  have f : fromSource (bearer fixed) source := naming.1.symm ▸ origin
  exact ⟨⟨f,naming.2.symm ▸ origin⟩,fun all => grammar.1 (all _ f)⟩

/-- ST I. 36.1, ad 3 Our Father and our Spirit. -/
theorem the_direction_of_origin_explains_why_our_spirit_does_not_make_the_creature_the_source_of_a_divine_person
    (Person : Type)
    (human father spirit : Person)
    (divine creature : Person → Prop)
    (moves : Person → Person → Prop)
    (subjects : creature human ∧ divine father ∧ divine spirit)
    (effects : moves father human ∧ moves spirit human)
    (source : ∀ p q, creature p → divine q → ¬ moves p q)
    : (moves spirit human ∧ ¬ moves human spirit) ∧ (moves father human ∧ ¬ moves human father) := ⟨⟨effects.2,source _ _ subjects.1 subjects.2.2⟩,effects.1,source _ _ subjects.1 subjects.2.1⟩

end Aquinas.Prima
