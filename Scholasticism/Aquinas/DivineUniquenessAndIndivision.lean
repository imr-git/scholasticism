import Scholasticism.Aquinas.UndividedBeingAndNumber

namespace Aquinas.Prima

/-- ST I. 11.3, arg. 1 Paul on many gods and lords. -/
theorem the_argument_from_many_called_gods_requires_a_literal_reading_of_every_title
    (Kind : Type)
    (star planet : Kind)
    (calledGod divine : Kind → Prop)
    (plural : star ≠ planet ∧ calledGod star ∧ calledGod planet)
    (reading : ∀ k, calledGod k → divine k)
    : ∃ x y, divine x ∧ divine y ∧ x ≠ y := ⟨star,planet,reading _ plural.2.1,reading _ plural.2.2,plural.1⟩

/-- ST I. 11.3, arg. 2 The objector’s exhaustive division. -/
theorem excluding_both_the_quantitative_and_the_privative_senses_would_rule_out_the_objectors_two_senses_of_one
    (one numerical privative quantitative imperfect : Prop)
    (senses : one → numerical ∨ privative)
    (number : numerical → quantitative)
    (privation : privative → imperfect)
    (divine : ¬ quantitative ∧ ¬ imperfect)
    : ¬ one := fun h => (senses h).elim (fun n => divine.1 (number n)) (fun p => divine.2 (privation p))

/-- ST I. 11.3, s. c. Israel’s confession in Deuteronomy. -/
theorem the_shema_confesses_one_lord_and_excludes_two_distinct_strictly_divine_subjects_on_that_reading
    (Kind : Type)
    (lord : Kind)
    (divine : Kind → Prop)
    (confession : divine lord ∧ (∀ k, divine k → k = lord))
    : (∃ k, divine k) ∧ ¬ (∃ x y, divine x ∧ divine y ∧ x ≠ y) := ⟨⟨lord,confession.1⟩,fun ⟨x,y,h,j,d⟩ => d ((confession.2 _ h).trans (confession.2 _ j).symm)⟩

/-- ST I. 11.3, co. The first argument from simplicity. -/
theorem one_principle_of_divine_nature_and_individuation_precludes_two_bearers
    (Person Kind : Type)
    (divine : Person → Prop)
    (common : Kind)
    (individuator : Person → Kind)
    (simplicity : ∀ p, divine p → individuator p = common)
    (individual : ∀ p q, individuator p = individuator q → p = q)
    : ∀ p q, divine p → divine q → p = q := fun p q hp hq => individual _ _ ((simplicity _ hp).trans (simplicity _ hq).symm)

/-- ST I. 11.3, co. The third argument from cosmic order. -/
theorem one_common_order_demands_a_primary_uniting_cause_on_the_articles_causal_principle
    (Person : Type)
    (orders ultimate : Person → Prop)
    (coordinated : Person → Person → Prop)
    (oneOrder : ∀ x y, orders x → orders y → x ≠ y → coordinated x y)
    (prerequisite : ∀ x y, coordinated x y → ¬ ultimate x)
    : ∀ x y, orders x → orders y → ultimate x → x = y := fun x y hx hy first => Classical.byContradiction (fun d => prerequisite _ _ (oneOrder _ _ hx hy d) first)

/-- ST I. 11.3, ad 1 For us one God. -/
theorem many_objects_of_cult_can_be_named_gods_while_one_alone_satisfies_the_confession
    (Kind : Type)
    (lord planet : Kind)
    (calledGod divine : Kind → Prop)
    (cult : calledGod planet)
    (different : planet ≠ lord)
    (faith : ∀ k, divine k ↔ k = lord)
    : calledGod planet ∧ ¬ divine planet ∧ divine lord := ⟨cult,fun h => different ((faith _).1 h),(faith _).2 rfl⟩

/-- ST I. 11.3, ad 2 Metaphysical unity and a privative description. -/
theorem negative_predication_can_exclude_a_creaturely_mode_without_predicating_a_defect_of_god
    (Kind : Type)
    (god : Kind)
    (divided defective : Kind → Prop)
    (simple : ¬ divided god)
    (perfect : ¬ defective god)
    : ¬ (∀ k, ¬ divided k → defective k) := fun all => perfect (all _ simple)

/-- ST I. 11.4, arg. 1 The objection from privation. -/
theorem a_single_binary_measure_of_absence_of_division_would_leave_no_degrees_of_unity
    (Kind : Type)
    (god point : Kind)
    (undivided : Kind → Prop)
    (score : Kind → Nat)
    (subjects : undivided god ∧ undivided point)
    (binary : ∀ x y, undivided x → undivided y → score x = score y)
    : ¬ score point < score god := by have eq := binary _ _ subjects.1 subjects.2; omega

/-- ST I. 11.4, arg. 2 A point and a numerical unit. -/
theorem the_comparison_with_a_point_requires_degree_of_unity_to_be_determined_by_indivisibility_alone
    (Kind : Type)
    (point god : Kind)
    (indivisible maximum : Kind → Prop)
    (exampleCase : indivisible point ∧ indivisible god)
    (scale : ∀ k, indivisible k → maximum k)
    : maximum point ∧ maximum god := ⟨scale _ exampleCase.1,scale _ exampleCase.2⟩

/-- ST I. 11.4, arg. 3 Essential unity and a maximum. -/
theorem extending_the_rule_about_essential_goodness_to_every_essential_unity_would_make_all_beings_maximally_one
    (Kind : Type)
    (being essentiallyOne supremelyOne : Kind → Prop)
    (aristotle : ∀ k, being k → essentiallyOne k)
    (analogy : ∀ k, essentiallyOne k → supremelyOne k)
    : ∀ k, being k → supremelyOne k := fun k h => analogy _ (aristotle _ h)

/-- ST I. 11.4, s. c. Bernard on the summit of unity. -/
theorem bernards_supremacy_claim_excludes_any_created_instance_ranked_above_trinitarian_unity
    (Kind : Type)
    (trinity : Kind)
    (calledOne : Kind → Prop)
    (rank : Kind → Nat)
    (bernard : ∀ k, calledOne k → rank k ≤ rank trinity)
    : ¬ (∃ k, calledOne k ∧ rank trinity < rank k) := fun ⟨k,h,lt⟩ => (Nat.not_lt_of_ge (bernard k h)) lt

/-- ST I. 11.4, co. The two parts of the account of one. -/
theorem unrestricted_being_and_complete_indivisibility_give_the_two_conditions_of_supreme_unity
    (Kind : Type)
    (god : Kind)
    (subsistent contracted actual potentially : Kind → Prop)
    (existence : subsistent god)
    (restriction : ∀ k, contracted k → ¬ subsistent k)
    (simplicity : ¬ potentially god)
    (analysis : ∀ k, actual k → potentially k)
    : (¬ actual god ∧ ¬ potentially god) ∧ ¬ contracted god := by have h := simplicity_and_unrestricted_act_ground_supreme_unity Kind god subsistent contracted actual potentially existence restriction simplicity analysis; exact ⟨h.2,h.1⟩

/-- ST I. 11.4, ad 1 Comparing what can be divided. -/
theorem the_degree_of_the_opposed_divisibility_can_order_cases_of_actual_indivision
    (Kind : Type)
    (first second : Kind)
    (undivided : Kind → Prop)
    (potential : Kind → Nat)
    (casesOfUnity : undivided first ∧ undivided second)
    (scale : potential first < potential second)
    : (undivided first ∧ undivided second) ∧ potential first ≠ potential second := ⟨casesOfUnity,Nat.ne_of_lt scale⟩

/-- ST I. 11.4, ad 2 Why the point is not supremely one. -/
theorem an_indivisible_accident_whose_being_is_in_a_subject_fails_the_second_condition_for_maximal_unity
    (Kind : Type)
    (point : Kind)
    (indivisible inSubject subsistent maximum : Kind → Prop)
    (geometry : indivisible point ∧ inSubject point)
    (dependence : ∀ k, inSubject k → ¬ subsistent k)
    (condition : ∀ k, maximum k → subsistent k)
    : indivisible point ∧ ¬ maximum point := ⟨geometry.1,fun h => dependence _ geometry.2 (condition _ h)⟩

/-- ST I. 11.4, ad 3 How a substance grounds its unity. -/
theorem a_shared_source_description_does_not_make_every_substance_equally_undivided
    (Kind : Type)
    (simple composite : Kind)
    (oneBySubstance hasParts : Kind → Prop)
    (first : oneBySubstance simple ∧ ¬ hasParts simple)
    (second : oneBySubstance composite ∧ hasParts composite)
    : ¬ (∀ x y, oneBySubstance x → oneBySubstance y → (hasParts x ↔ hasParts y)) := fun all => first.2 ((all _ _ first.1 second.1).2 second.2)

end Aquinas.Prima
