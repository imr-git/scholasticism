import Scholasticism.Aquinas.TheFirstAgentAndIntellectualProduction

namespace Aquinas.Prima

/-- ST I. 19.5, arg. 1 Augustine on reasons in creation. -/
theorem augustines_distinct_accounts_for_human_and_horse_do_not_suffice_without_a_rule_transferring_them_to_causes_of_willing
    (Kind : Type)
    (human horse : Kind)
    (accountOf : Kind → Kind)
    (explainsMaking causesWilling : Kind → Kind → Prop)
    (forms : accountOf human ≠ accountOf horse)
    (account : explainsMaking (accountOf human) human)
    (transfer : ∀ x y, explainsMaking x y → causesWilling x y)
    : (∃ x, causesWilling x human) ∧ accountOf human ≠ accountOf horse := ⟨⟨accountOf human,transfer _ _ account⟩,forms⟩

/-- ST I. 19.5, arg. 2 Would natural science be superfluous?. -/
theorem denying_created_causes_would_remove_the_subject_of_sciences_that_explain_natural_effects
    (Kind : Type)
    (cause effect : Kind)
    (explainsNaturally : Kind → Kind → Prop)
    (firstWillUncaused : Prop)
    (science : explainsNaturally cause effect)
    (monopoly : firstWillUncaused → (∀ x y, ¬ explainsNaturally x y))
    : ¬ firstWillUncaused := fun h => monopoly h _ _ science

/-- ST I. 19.5, arg. 3 The limits of immediate dependence. -/
theorem an_effect_with_a_created_prerequisite_excludes_an_unqualified_claim_of_sole_dependence
    (Kind : Type)
    (later earlier : Kind)
    (presupposes : Kind → Kind → Prop)
    (solelyOnWill : Kind → Prop)
    (uncaused : Prop)
    (createdOrder : presupposes later earlier)
    (exclusive : ∀ x y, presupposes x y → ¬ solelyOnWill x)
    (inference : uncaused → (∀ x, solelyOnWill x))
    : ¬ uncaused := fun h => exclusive _ _ createdOrder (inference h _)

/-- ST I. 19.5, s. c. Augustine and Lombard on the supreme will. -/
theorem augustines_priority_of_an_efficient_cause_excludes_a_prior_producer_of_the_supreme_will
    (Kind : Type)
    (will : Kind)
    (produces greater : Kind → Kind → Prop)
    (priority : ∀ x y, produces x y → greater x y)
    (supreme : ∀ x, ¬ greater x will)
    : ¬ (∃ x, produces x will) := Lombard.a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle will produces greater priority supreme

/-- ST I. 19.5, co. A principle and its conclusion in one act. -/
theorem a_single_intuition_can_apprehend_a_principle_as_ground_of_a_conclusion_without_causing_itself
    (Person Kind : Type)
    (seesPremise seesResult : Person)
    (premise result : Kind)
    (grounds : Kind → Kind → Prop)
    (causes : Person → Person → Prop)
    (one : seesPremise = seesResult)
    (logical : grounds premise result)
    (noSelf : ∀ x, ¬ causes x x)
    : grounds premise result ∧ ¬ causes seesPremise seesResult := ⟨logical,fun h => noSelf _ (one ▸ h)⟩

/-- ST I. 19.5, co. Aquinas’s distinction about final explanation. -/
theorem one_volition_can_will_a_means_for_an_end_without_an_earlier_volition_causing_the_later
    (Person Kind : Type)
    (endAct meansAct : Person)
    (means endObject : Kind)
    (causes : Person → Person → Prop)
    (orderedTo : Kind → Kind → Prop)
    (same : endAct = meansAct)
    (irreflexive : ∀ x, ¬ causes x x)
    (purpose : orderedTo means endObject)
    : orderedTo means endObject ∧ ¬ causes endAct meansAct := an_order_of_objects_without_causation_between_volitions Person Kind endAct meansAct means endObject causes orderedTo same irreflexive purpose

/-- ST I. 19.5, ad 1 Rational willing. -/
theorem a_purpose_among_effects_provides_an_intelligible_reason_even_without_an_external_cause_of_the_volition
    (Kind : Type)
    (means endObject : Kind)
    (intendedOrder : Kind → Kind → Prop)
    (reasoned externalCause : Prop)
    (order : intendedOrder means endObject)
    (account : (∃ x y, intendedOrder x y) → reasoned)
    (supreme : ¬ externalCause)
    : reasoned ∧ ¬ (reasoned → externalCause) := by
  have r := account ⟨means,endObject,order⟩
  exact ⟨r,fun h => supreme (h r)⟩

/-- ST I. 19.5, ad 2 True and false proximate causes. -/
theorem a_real_proximate_cause_remains_an_object_of_science_within_the_order_of_the_first_will
    (Kind : Type)
    (proximate effect : Kind)
    (produces dependentOnWill : Kind → Kind → Prop)
    (scientificallyRelevant independentlyFirst : Kind → Prop)
    (realCause : produces proximate effect ∧ dependentOnWill proximate effect)
    (inquiry : ∀ x y, produces x y → scientificallyRelevant x)
    (subordinate : ∀ x y, dependentOnWill x y → ¬ independentlyFirst x)
    : scientificallyRelevant proximate ∧ ¬ independentlyFirst proximate := ⟨inquiry _ _ realCause.1,subordinate _ _ realCause.2⟩

/-- ST I. 19.5, ad 3 What hands are for. -/
theorem the_order_from_hands_through_intellect_to_human_life_yields_both_proximate_and_ultimate_purposes
    (Kind : Type)
    (hands intellect human finalGood : Kind)
    (serves : Kind → Kind → Prop)
    (links : serves hands intellect ∧ serves intellect human ∧ serves human finalGood)
    (transitivePurpose : ∀ x y z, serves x y → serves y z → serves x z)
    : serves hands intellect ∧ serves hands human ∧ serves hands finalGood := by
  have middle := transitivePurpose _ _ _ links.1 links.2.1
  exact ⟨links.1,middle,transitivePurpose _ _ _ middle links.2.2⟩

end Aquinas.Prima
