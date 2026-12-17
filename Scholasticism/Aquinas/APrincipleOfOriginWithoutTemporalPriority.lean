import Scholasticism.Aquinas.RevealedArticlesAndRecognizedConsequences

namespace Aquinas.Prima

/-- ST I. 33.1, arg. 1 Are principle and cause interchangeable. -/
theorem identifying_every_principle_with_a_cause_would_import_the_latin_restriction_on_cause_into_personal_origin
    (Kind : Type)
    (father son : Kind)
    (principle cause : Kind → Kind → Prop)
    (converse : ∀ p q, principle p q → cause p q)
    (usage : ¬ cause father son)
    : ¬ principle father son ∧ ¬ (principle father son ∧ ¬ cause father son) := by
  have h : ¬ principle father son := fun t => usage (converse _ _ t)
  exact ⟨h,fun t => h t.1⟩

/-- ST I. 33.1, arg. 2 What the correlative would add. -/
theorem a_principled_terminus_implies_a_created_son_only_if_every_derived_terminus_is_created
    (Kind : Type)
    (father son : Kind)
    (principle fromSource : Kind → Kind → Prop)
    (created : Kind → Prop)
    (paired : ∀ p q, principle p q → fromSource q p)
    (creatureRule : ∀ p q, fromSource q p → created q)
    (uncreatedSon : ¬ created son)
    : (principle father son → created son) ∧ ¬ principle father son := by
  have h : principle father son → created son := fun r => creatureRule _ _ (paired _ _ r)
  exact ⟨h,fun r => uncreatedSon (h r)⟩

/-- ST I. 33.1, arg. 3 Does the word require a before and after. -/
theorem a_priority_requirement_would_exclude_a_principle_among_coeternal_subjects
    (Kind : Type)
    (father son : Kind)
    (principle earlier : Kind → Kind → Prop)
    (nameOrigin : ∀ p q, principle p q → earlier p q)
    (creed : ¬ earlier father son)
    : ¬ principle father son ∧ ¬ (∃ p, p = father ∧ principle p son) := by
  have n : ¬ principle father son := fun h => creed (nameOrigin _ _ h)
  exact ⟨n,by rintro ⟨p,rfl,h⟩; exact n h⟩

/-- ST I. 33.1, s. c. Augustine’s argument about the source. -/
theorem the_spirits_origin_from_father_and_son_refers_to_the_father_from_whom_the_son_is_born
    (Kind : Type)
    (father son spirit : Kind)
    (originates : Kind → Kind → Prop)
    (sonFrom : originates son father)
    (spiritFrom : originates spirit father ∧ originates spirit son)
    (distinct : son ≠ spirit)
    : (∃ p q, originates p father ∧ originates q father ∧ p ≠ q) ∧ (∃ p, originates spirit p ∧ originates p father) := ⟨⟨son,spirit,sonFrom,spiritFrom.1,distinct⟩,⟨son,spiritFrom.2,sonFrom⟩⟩

/-- ST I. 33.1, co. The generality of what something proceeds from. -/
theorem the_filial_origin_supplies_both_a_relative_principle_and_an_instance_of_paternity
    (Kind : Type)
    (father son : Kind)
    (originates : Kind → Kind → Prop)
    (isPrinciple : Kind → Prop)
    (begets fatherOf principleOf : Kind → Kind → Prop)
    (birth : begets father son)
    (direction : ∀ p q, begets p q → originates q p)
    (signification : ∀ x, isPrinciple x ↔ (∃ y, originates y x))
    (parenthood : ∀ p q, begets p q → fatherOf p q)
    (source : ∀ p q, begets p q → principleOf p q)
    : isPrinciple father ∧ (∃ x y, begets x y ∧ fatherOf x y ∧ principleOf x y) := by
  have h := the_father_is_a_principle_of_personal_origin Kind father son originates isPrinciple (direction _ _ birth) signification
  exact ⟨h,Lombard.paternity_and_principle_have_the_same_ground_in_the_generation_of_the_son father son begets fatherOf principleOf birth parenthood source⟩

/-- ST I. 33.1, ad 1 The initial point as a test for principle. -/
theorem an_initial_boundary_can_be_a_principle_of_a_line_without_causing_the_line
    (Kind : Type)
    (endpoint segment : Kind)
    (beginsTraversal produces principle cause : Kind → Kind → Prop)
    (boundary : beginsTraversal endpoint segment ∧ ¬ produces endpoint segment)
    (origin : ∀ p q, beginsTraversal p q → principle p q)
    (causal : ∀ p q, cause p q → produces p q)
    : (principle endpoint segment ∧ ¬ cause endpoint segment) ∧ ¬ (∀ p q, principle p q ↔ cause p q) := by
  have h := origin _ _ boundary.1
  have n : ¬ cause endpoint segment := fun c => boundary.2 (causal _ _ c)
  exact ⟨⟨h,n⟩,fun e => n ((e _ _).mp h)⟩

/-- ST I. 33.1, ad 1 The Greek and Latin uses. -/
theorem different_ranges_of_two_terms_can_explain_the_latin_preference_without_revoking_the_greek_attribution
    (Person Kind : Type)
    (father son : Person)
    (perfection : Person → Kind)
    (fromSource greekCause latinCause : Person → Person → Prop)
    (origin : fromSource son father)
    (shared : perfection father = perfection son)
    (greekUse : ∀ p q, fromSource q p → greekCause p q)
    (latinUse : ∀ p q, latinCause p q → perfection p ≠ perfection q)
    : (greekCause father son ∧ ¬ latinCause father son) ∧ ¬ (∀ p q, greekCause p q → latinCause p q) := by
  have g := greekUse _ _ origin
  have n : ¬ latinCause father son := fun h => latinUse _ _ h shared
  exact ⟨⟨g,n⟩,fun t => n (t _ _ g)⟩

/-- ST I. 33.1, ad 2 Hilary’s giver and recipient. -/
theorem the_givers_authority_does_not_entail_a_lesser_grade_of_divinity_in_the_recipient
    (Person Kind : Type)
    (father son : Person)
    (receives : Person → Person → Prop)
    (power : Person → Kind)
    (origin : receives son father)
    (underived : ¬ receives father son)
    (equal : power son = power father)
    : (receives son father ∧ ¬ receives father son ∧ power son = power father) ∧ ¬ (∀ p q, receives p q → power p ≠ power q) := by
  have h := Lombard.asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin father son receives power origin underived equal
  exact ⟨⟨origin,underived,equal⟩,h.2⟩

/-- ST I. 33.1, ad 3 The origin of the word and its present use. -/
theorem using_a_name_derived_from_priority_to_signify_origin_does_not_impose_temporal_precedence_on_an_eternal_son
    (Person Kind : Type)
    (father son : Person)
    (fromSource : Person → Person → Prop)
    (existsAt : Person → Kind → Prop)
    (origin : fromSource son father)
    (coeternal : ∀ t, existsAt father t ↔ existsAt son t)
    : (fromSource son father ∧ ¬ (∃ t, existsAt father t ∧ ¬ existsAt son t)) ∧ ¬ (∀ p q, fromSource p q → (∃ t, existsAt q t ∧ ¬ existsAt p t)) := by
  have n : ¬ ∃ t, existsAt father t ∧ ¬ existsAt son t := by
    rintro ⟨t,f,s⟩
    exact s ((coeternal t).mp f)
  exact ⟨⟨origin,n⟩,fun r => n (r _ _ origin)⟩

end Aquinas.Prima
