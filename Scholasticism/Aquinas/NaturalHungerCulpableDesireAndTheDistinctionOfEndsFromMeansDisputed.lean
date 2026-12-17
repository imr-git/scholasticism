import Scholasticism.Aquinas.ApproximationDispensationAndTheDifferenceBetweenCustomAndAPhysicalPremiseDisputed

namespace Aquinas.NaturalHungerCulpableDesireAndTheDistinctionOfEndsFromMeansDisputed

/-- II-II.148.1, arg. 1. The objector joins Matthew 15 to the claim that sin defiles a person. The inference needs to transfer the qualification under which Jesus speaks of food to the desire by which the agent chooses. -/
theorem matthew_fifteens_denial_about_the_food_substance_excludes_gluttony_only_if_the_object_and_its_disordered_desire_are_identified
    {A : Type}
    (materialFood defiles sinful : A → Prop)
    (object : A)
    (food : materialFood object)
    (matthew : ∀ a, materialFood a → ¬ defiles a)
    (fault : ∀ a, sinful a → defiles a) :
    ¬ sinful object := fun h => matthew object food (fault object h)

/-- II-II.148.1, arg. 2. Gregory and Augustine are invoked on the difficulty of telling need from enjoyment. An avoidable choice under a known measure falls outside the extension of a premise about failures that could not be avoided. -/
theorem difficulty_in_discerning_need_excludes_culpability_only_insofar_as_the_relevant_failure_is_unavoidable
    {A : Type}
    (difficultToJudge unavoidable culpable : A → Prop)
    (caseAtIssue : A)
    (difficulty : difficultToJudge caseAtIssue)
    (inevitability : ∀ a, difficultToJudge a → unavoidable a)
    (excuse : ∀ a, unavoidable a → ¬ culpable a) :
    ¬ culpable caseAtIssue := excuse caseAtIssue (inevitability caseAtIssue difficulty)

/-- II-II.148.1, arg. 3. The objection points out that otherwise hunger and thirst would be sins. The prior account supplies a case of desire which meets its measure and consequently lacks the disorder Aquinas names gluttony. -/
theorem the_first_natural_movement_of_hunger_does_not_itself_satisfy_the_definition_of_a_disordered_appetite
    {A : Type}
    (wantsFood withinMeasure gluttonous : A → Prop)
    (hunger : A)
    (natural : wantsFood hunger)
    (proportion : withinMeasure hunger)
    (criterion : ∀ a, gluttonous a → ¬ withinMeasure a) :
    ∃ a, wantsFood a ∧ ¬ gluttonous a := Aquinas.GluttonyAndMeasure.desire_for_food_can_be_present_without_the_disorder_named_gluttony wantsFood withinMeasure gluttonous hunger natural proportion criterion

/-- II-II.148.1, s. c.. The contrary cites Gregory’s account of spiritual struggle. Aquinas identifies the internal opposition with the failure of the rational measure that constitutes moral virtue. -/
theorem gregorys_image_of_an_internal_enemy_applies_to_the_disordered_appetite_that_opposes_rational_measure
    {A : Type}
    (disordered contraryToVirtue culpable : A → Prop)
    (appetite : A)
    (gregory : disordered appetite)
    (measure : ∀ a, disordered a → contraryToVirtue a)
    (fault : ∀ a, contraryToVirtue a → culpable a) :
    culpable appetite := fault appetite (measure appetite gregory)

/-- II-II.148.1, ad 1. Aquinas reads the dominical saying in Matthew 15 as denying pollution by the object’s natural substance. It remains open for a person’s desire about that object to be disordered. He places the point in his account of exegetical disputes over food. -/
theorem a_foods_substance_and_the_choice_directed_toward_it_can_have_different_spiritual_evaluations
    {A F : Type}
    (defilesByNature : F → Prop)
    (morallyDisordered : A → Prop)
    (directedAt : A → F → Prop)
    (choice : A)
    (food : F)
    (matthew : ¬ defilesByNature food)
    (actOfWill : morallyDisordered choice)
    (object : directedAt choice food) :
    ∃ a f, directedAt a f ∧ morallyDisordered a ∧ ¬ defilesByNature f := ⟨choice,food,object,actOfWill,matthew⟩

/-- II-II.148.1, ad 2. The reply distinguishes misjudgment of need from knowingly surpassing a measure for the sake of enjoyment. A case of mistaken judgment can share an external description with a chosen excess yet lack that specified intention. -/
theorem mistaking_an_amount_for_whats_needed_does_not_by_itself_establish_a_knowing_choice_of_excess_for_pleasure
    {A : Type}
    (exceeds believedNecessary knowinglyExcess gluttonousInThisSense : A → Prop)
    (mistaken : A)
    (quantity : exceeds mistaken)
    (belief : believedNecessary mistaken)
    (divergence : ∀ a, believedNecessary a → ¬ knowinglyExcess a)
    (criterion : ∀ a, gluttonousInThisSense a → knowinglyExcess a) :
    exceeds mistaken ∧ ¬ gluttonousInThisSense mistaken := ⟨quantity,fun h => divergence mistaken belief (criterion mistaken h)⟩

/-- II-II.148.1, ad 3. The reply places hunger in the vegetative power and imputable disorder in sensitive appetite under reason. The distinction concerns the underlying power as Aquinas understands it and the requisite rational governance. -/
theorem a_vegetative_need_over_which_the_agent_has_no_rational_governance_differs_from_the_disorder_considered_in_sensitive_appetite
    {A : Type}
    (vegetative rationallyGovernable imputableDisorder : A → Prop)
    (hunger : A)
    (natural : vegetative hunger)
    (distinction : ∀ a, vegetative a → ¬ rationallyGovernable a)
    (imputation : ∀ a, imputableDisorder a → rationallyGovernable a) :
    ¬ imputableDisorder hunger := fun h => distinction hunger natural (imputation hunger h)

/-- II-II.148.2, arg. 1. The objection takes the absence of a direct contrary among the Ten Commandments to settle the issue. The conclusion requires all grave faults to violate one of these precepts directly. -/
theorem an_omitted_direct_prohibition_in_the_decalogue_excludes_a_grave_fault_only_if_every_grave_fault_has_that_form
    {A : Type}
    (directlyOpposesTen grave : A → Prop)
    (choice : A)
    (absence : ¬ directlyOpposesTen choice)
    (completeness : ∀ a, grave a → directlyOpposesTen a) :
    ¬ grave choice := fun h => absence (completeness choice h)

/-- II-II.148.2, arg. 2. The objection sees no opposition to love of God or neighbor. Its inference needs the supposition that preferring another object even over fidelity to God cannot introduce an opposition to charity. -/
theorem the_lack_of_an_immediate_injury_to_a_neighbor_or_a_direct_act_against_god_requires_a_further_premise_to_exclude_every_offense_against_charity
    {A : Type}
    (directlyInjures preferenceAgainstCharity grave : A → Prop)
    (choice : A)
    (direct : ¬ directlyInjures choice)
    (excluded : ¬ preferenceAgainstCharity choice)
    (total : ∀ a, grave a → directlyInjures a ∨ preferenceAgainstCharity a) :
    ¬ grave choice := fun h => (total choice h).elim direct excluded

/-- II-II.148.2, arg. 3. The objection cites the sermon Aquinas attributes to Augustine on minor faults. A defect in the ordering of means while the ultimate commitment holds refutes an inference from every excess to a disordered end. -/
theorem augustines_qualification_of_a_smaller_excess_leaves_open_the_case_of_abandoning_the_ultimate_end
    {A : Type}
    (exceeds rejectsEnd : A → Prop)
    (act : A)
    (smallFault : exceeds act)
    (limit : ¬ rejectsEnd act) :
    ¬ (∀ a, exceeds a → rejectsEnd a) := Aquinas.GluttonyAndMeasure.a_defect_in_the_use_of_means_differs_from_abandoning_the_due_end exceeds rejectsEnd act smallFault limit

/-- II-II.148.2, s. c.. The contrary invokes Gregory’s portrait of a ruling appetite that undoes what the person has virtuously achieved. The conclusion from the loss of virtue follows on the theological premise that such a loss requires mortal fault. -/
theorem gregorys_argument_from_the_loss_of_virtues_requires_a_genuine_loss_attributable_to_the_dominant_fault
    {A : Type}
    (producesLoss grave : A → Prop)
    (dominant : A)
    (gregory : producesLoss dominant)
    (principle : ∀ a, producesLoss a → grave a) :
    grave dominant := principle dominant gregory

/-- II-II.148.2, ad 1. Aquinas answers by a reduction to the command concerning Sabbath rest. The previous treatment of the Decalogue explains its signification of divine rest by a time set apart. The reduction is indirect. -/
theorem the_sabbath_precept_can_be_related_to_a_disordered_ultimate_end_through_the_rest_it_signifies
    {D : Type}
    (signifiesRest setApart permitsWorship : D → Prop)
    (sabbath : D)
    (sign : signifiesRest sabbath)
    (institution : setApart sabbath)
    (use : ∀ d, setApart d → permitsWorship d) :
    signifiesRest sabbath ∧ permitsWorship sabbath := Aquinas.DecalogueAndJustice.the_sabbath_signifies_divine_rest_through_a_time_set_apart signifiesRest setApart permitsWorship sabbath sign institution use

/-- II-II.148.2, ad 2. Aquinas applies the principle that God is to be loved above all. As in the earlier comparison of vainglory with charity, a ruling preference can lead to opposition to charity and therefore gravity by end. -/
theorem preferring_a_particular_pleasure_to_the_love_due_to_god_can_make_the_fault_grave_by_its_end
    {A : Type}
    (prefersPleasureToGod opposedToCharity graveByEnd : A → Prop)
    (choice : A)
    (preference : prefersPleasureToGod choice)
    (charity : ∀ a, prefersPleasureToGod a → opposedToCharity a)
    (gravity : ∀ a, opposedToCharity a → graveByEnd a) :
    graveByEnd choice := Aquinas.VaingloryAndManifestation.the_end_sought_in_glory_can_place_it_in_conflict_with_charity prefersPleasureToGod opposedToCharity graveByEnd choice preference charity gravity

/-- II-II.148.2, ad 3. The reply confines the quotation to a disorder of means. A restricted universal about such cases says nothing about a choice that abandons the end unless it too can be put into the same domain. -/
theorem the_augustinian_judgment_on_faults_of_means_can_be_restricted_to_cases_that_retain_the_due_end
    {A : Type}
    (excessive retainsEnd venial : A → Prop)
    (smaller graveCase : A)
    (augustine : ∀ a, excessive a → retainsEnd a → venial a)
    (caseOfMeans : excessive smaller ∧ retainsEnd smaller)
    (differentDomain : ¬ retainsEnd graveCase) :
    venial smaller ∧ ¬ retainsEnd graveCase := ⟨augustine smaller caseOfMeans.1 caseOfMeans.2,differentDomain⟩

/-- II-II.148.2, ad 4. The extra reply qualifies Gregory’s assertion in the contrary. The original appetite can occasion a further fault through which virtue is lost. This is a mediated attribution, with the intervening step explicitly named. -/
theorem the_loss_of_virtue_may_be_attributed_to_a_further_fault_occasioned_by_the_original_one
    {A : Type}
    (occasions : A → A → Prop)
    (destroysVirtue : A → Prop)
    (first further : A)
    (root : occasions first further)
    (gregory : destroysVirtue further) :
    ∃ a, occasions first a ∧ destroysVirtue a := ⟨further,root,gregory⟩

end Aquinas.NaturalHungerCulpableDesireAndTheDistinctionOfEndsFromMeansDisputed
