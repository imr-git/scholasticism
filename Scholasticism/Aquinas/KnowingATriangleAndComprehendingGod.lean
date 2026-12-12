import Scholasticism.Aquinas.TheLightOfGloryAndDegreesOfVision

namespace Aquinas.Prima

/-- ST I. 12.7, arg. 1 Running so as to obtain. -/
theorem pauls_race_would_yield_strict_comprehension_if_both_uses_of_apprehending_were_equivalent
    (Person : Type)
    (paul : Person)
    (pursues attains comprehends : Person → Prop)
    (race : pursues paul)
    (success : ∀ p, pursues p → attains p)
    (reading : ∀ p, attains p → comprehends p)
    : ∃ p, attains p ∧ comprehends p := ⟨paul,success _ race,reading _ (success _ race)⟩

/-- ST I. 12.7, arg. 2 Nothing of a simple object remains hidden. -/
theorem simplicity_rules_out_an_unseen_part_but_the_objection_adds_a_criterion_of_comprehension
    (Person : Type)
    (blessed : Person)
    (sees noPartHidden graspsFully : Person → Prop)
    (essential : sees blessed)
    (simplicity : ∀ p, sees p → noPartHidden p)
    (criterion : ∀ p, noPartHidden p → graspsFully p)
    : graspsFully blessed := criterion _ (simplicity _ essential)

/-- ST I. 12.7, arg. 3 The scope of totally. -/
theorem the_objector_offers_two_different_explanations_of_seeing_totally
    (objectReading subjectReading trueToObject usesFullPower comprehends : Prop)
    (division : objectReading ∨ subjectReading)
    (objectSide : objectReading → trueToObject)
    (subjectSide : subjectReading → usesFullPower)
    (firstBridge : trueToObject → comprehends)
    (secondBridge : usesFullPower → comprehends)
    : comprehends := division.elim (fun h => firstBridge (objectSide h)) (fun h => secondBridge (subjectSide h))

/-- ST I. 12.7, s. c. Jeremiah on the depth of divine counsel. -/
theorem jeremiahs_language_excludes_a_created_counterexample_on_the_reading_of_incomprehensible_in_thought
    (Person : Type)
    (created thinks comprehends : Person → Prop)
    (intellect : ∀ p, comprehends p → thinks p)
    (jeremiah : ∀ p, created p → thinks p → ¬ comprehends p)
    : ¬ (∃ p, created p ∧ comprehends p) := fun ⟨p,c,h⟩ => jeremiah _ c (intellect _ h) h

/-- ST I. 12.7, co. A demonstration of the example. -/
theorem the_parallel_through_a_triangle_vertex_gives_the_angle_sum_by_substitution
    (Kind : Type)
    (alpha beta gamma alternate corresponding exterior right : Kind)
    (join : Kind → Kind → Kind)
    (parallels : alternate = alpha ∧ corresponding = beta)
    (partition : exterior = join alternate corresponding)
    (straight : join exterior gamma = join right right)
    : exterior = join alpha beta ∧ join (join alpha beta) gamma = join right right := by
  have opposite : exterior = join alpha beta := by rw [partition,parallels.1,parallels.2]
  exact ⟨opposite,opposite ▸ straight⟩

/-- ST I. 12.7, co. Why the basis of assent matters. -/
theorem the_same_euclidean_proposition_can_be_proved_by_one_and_believed_on_testimony_by_another
    (Person Kind : Type)
    (geometer learner : Person)
    (sumClaim : Kind)
    (knowsContent demonstrates onlyTestimony comprehends : Person → Kind → Prop)
    (proof : demonstrates geometer sumClaim)
    (hears : knowsContent learner sumClaim ∧ onlyTestimony learner sumClaim)
    (standard : ∀ p k, comprehends p k → (∃ q, demonstrates q k) → ¬ onlyTestimony p k)
    : knowsContent learner sumClaim ∧ ¬ comprehends learner sumClaim := ⟨hears.1,fun c => standard _ _ c ⟨geometer,proof⟩ hears.2⟩

/-- ST I. 12.7, co. From a finite gift to the limit of comprehension. -/
theorem finite_participation_in_glory_limits_adequacy_even_when_the_unbounded_object_is_attained
    (Person : Type)
    (blessed : Person)
    (created sees comprehends unlimitedLight : Person → Prop)
    (vision : created blessed ∧ sees blessed)
    (reception : ∀ p, created p → ¬ unlimitedLight p)
    (standard : ∀ p, comprehends p → unlimitedLight p)
    : sees blessed ∧ ¬ comprehends blessed := ⟨vision.2,vision_falls_short_of_comprehension Person created comprehends unlimitedLight reception standard _ vision.1⟩

/-- ST I. 12.7, ad 1 The race, the three gifts and the attained end. -/
theorem the_blessed_attain_see_and_enjoy_the_end_while_their_finite_measure_excludes_strict_containment
    (Person : Type)
    (p : Person)
    (sees present lasting finalGood holds enjoys finite enclosesInfinite : Person → Prop)
    (blessing : sees p ∧ present p ∧ lasting p ∧ finalGood p ∧ finite p)
    (tenure : ∀ x, sees x → present x → lasting x → holds x)
    (fruition : ∀ x, holds x → finalGood x → enjoys x)
    (measure : ∀ x, finite x → ¬ enclosesInfinite x)
    : sees p ∧ holds p ∧ enjoys p ∧ ¬ enclosesInfinite p := by obtain ⟨s,pr,l,f,limited⟩ := blessing; have h := tenure _ s pr l; exact ⟨s,h,fruition _ h f,measure _ limited⟩

/-- ST I. 12.7, ad 2 Augustine’s limits and the parts of a judgment. -/
theorem a_judgment_can_include_its_subject_predicate_and_composition_and_still_fall_short_of_demonstration
    (Person : Type)
    (learner : Person)
    (seesSubject seesPredicate seesCombination proves comprehends : Person → Prop)
    (content : seesSubject learner ∧ seesPredicate learner ∧ seesCombination learner)
    (opinion : ¬ proves learner)
    (scientific : ∀ p, comprehends p → proves p)
    : (seesSubject learner ∧ seesPredicate learner ∧ seesCombination learner) ∧ ¬ comprehends learner := ⟨content,fun h => opinion (scientific _ h)⟩

/-- ST I. 12.7, ad 3 The object’s mode and the subject’s mode. -/
theorem knowing_that_a_demonstration_exists_does_not_amount_to_having_the_demonstration
    (Person Kind : Type)
    (learner : Person)
    (claim : Kind)
    (demonstrable : Kind → Prop)
    (recognizes proves : Person → Kind → Prop)
    (available : demonstrable claim)
    (awareness : recognizes learner claim)
    (limitation : ¬ proves learner claim)
    : (∃ k, demonstrable k ∧ recognizes learner k) ∧ ¬ (∀ k, demonstrable k → recognizes learner k → proves learner k) := ⟨⟨claim,available,awareness⟩,fun all => limitation (all _ available awareness)⟩

end Aquinas.Prima
