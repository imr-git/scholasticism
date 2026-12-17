import Scholasticism.Aquinas.TheCraftOfMakingAndTheMoralChoiceOfAWorkDisputed

namespace Aquinas.TheCostOfAWorkTheMeansOfItsMakerAndTheAffinityWithFortitudeDisputed

/-- II-II.134.3, arg. 1. The objection assumes uniqueness of virtue for a given material object. The earlier question on liberality examined this very inference in comparing it with justice. Reapplication isolates the same extra premise about money. -/
theorem giving_liberality_the_matter_of_expenditure_excludes_magnificence_only_if_virtues_cannot_share_a_material_object
    {V G : Type}
    (concerns : V → G → Prop)
    (liberality magnificence : V)
    (expense : G)
    (liberal : concerns liberality expense)
    (distinct : liberality ≠ magnificence)
    (unique : ∀ v w g, concerns v g → concerns w g → v = w) :
    ¬ concerns magnificence expense := Aquinas.TheProperUseOfWealthAndTheGiversDispositionDisputed.excluding_external_goods_from_liberality_requires_that_two_distinct_virtues_cannot_concern_the_same_material_thing concerns liberality magnificence expense liberal distinct unique

/-- II-II.134.3, arg. 2. The objection takes liberality’s inclination to give rather than merely spend, then transfers the same priority to magnificence because the magnificent person is liberal. This step requires a rule transferring priorities across the narrower description. -/
theorem inclusion_of_the_magnificent_among_the_liberal_does_not_alone_transfer_which_act_is_principal
    {P : Type}
    (magnificent liberal givesLiberally givingPrincipalAsMagnificent : P → Prop)
    (maker : P)
    (habit : magnificent maker)
    (inclusion : ∀ p, magnificent p → liberal p)
    (gift : ∀ p, liberal p → givesLiberally p)
    (transfer : ∀ p, magnificent p → givesLiberally p → givingPrincipalAsMagnificent p) :
    givingPrincipalAsMagnificent maker := transfer maker habit (gift maker (inclusion maker habit))

/-- II-II.134.3, arg. 3. The objector gives the example of costly presents. If a transfer results in no external work of the relevant kind, sheer magnitude cannot guarantee such a work. -/
theorem a_costly_transfer_without_an_external_work_defeats_the_claim_that_every_large_outlay_is_a_magnificent_work
    {A : Type}
    (largeOutlay externalWork : A → Prop)
    (presents : A)
    (cost : largeOutlay presents)
    (absenceOfWork : ¬ externalWork presents) :
    ¬ (∀ a, largeOutlay a → externalWork a) := fun h => absenceOfWork (h presents cost)

/-- II-II.134.3, arg. 4. The objector appeals to the possibility of virtue in the poor. The earlier discussion of fortune shows why possession of the disposition and performance of the expensive act can come apart. -/
theorem senecas_sufficiency_claim_can_coexist_with_the_need_for_external_means_for_a_particular_large_work
    {P : Type}
    (hasHabit hasMeans canExecute : P → Prop)
    (person : P)
    (disposition : hasHabit person)
    (poverty : ¬ hasMeans person)
    (resources : ∀ p, canExecute p → hasMeans p) :
    hasHabit person ∧ ¬ canExecute person := Aquinas.ConfidenceSecurityAndTheExternalMeansOfGreatWorksDisputed.a_person_can_have_the_habit_without_the_external_means_for_a_particular_large_work hasHabit hasMeans canExecute person disposition poverty resources

/-- II-II.134.3, s. c.. The contrary distinguishes magnificence’s costly outlays from liberality’s wider range of operations. An ordinary liberal use outside the costly class therefore distinguishes their ranges. -/
theorem aristotles_restriction_to_costly_works_leaves_room_for_other_uses_of_money_within_liberality
    {A : Type}
    (liberal costly magnificent : A → Prop)
    (ordinary : A)
    (use : liberal ordinary)
    (modest : ¬ costly ordinary)
    (restriction : ∀ a, magnificent a → costly a) :
    ∃ a, liberal a ∧ ¬ magnificent a := ⟨ordinary,use,fun h => modest (restriction ordinary h)⟩

/-- II-II.134.3, ad 1. The reply distinguishes difficulty from the material kind of activity and further difficulty due to its scale. The corresponding conclusion in the division of fortitude explains how magnificence can address both money and the difficulty of undertaking a great work. -/
theorem the_difficulty_of_a_great_outlay_can_belong_to_fortitude_while_money_is_shared_with_liberality
    {V : Type}
    (concernsMoney greatScale alliedByDifficulty : V → Prop)
    (magnificence : V)
    (money : concernsMoney magnificence)
    (scale : greatScale magnificence)
    (affinity : ∀ v, greatScale v → alliedByDifficulty v) :
    ∃ v, concernsMoney v ∧ alliedByDifficulty v := Aquinas.PartsOfFortitude.magnificence_adds_the_difficulty_of_scale_to_the_matter_of_liberality concernsMoney greatScale alliedByDifficulty magnificence money scale affinity

/-- II-II.134.3, ad 2. The reply distinguishes the proper use of wealth in liberality from expenditure as contributing to the production of something great. An ordinary gift is enough to separate the wider concern from the special one. -/
theorem a_gift_made_from_an_ordered_love_of_money_can_be_liberal_without_financing_a_great_work
    {A : Type}
    (expressesOrderedUse orderedToGreatWork magnificentAsExpense : A → Prop)
    (gift : A)
    (liberal : expressesOrderedUse gift)
    (ordinary : ¬ orderedToGreatWork gift)
    (special : ∀ a, magnificentAsExpense a → orderedToGreatWork a) :
    ∃ a, expressesOrderedUse a ∧ ¬ magnificentAsExpense a := ⟨gift,liberal,fun h => ordinary (special gift h)⟩

/-- II-II.134.3, ad 3. The reply supplies a different case of giving: a gift can contribute to a worthy public undertaking that brings honor to the city. The same payment then falls under the descriptions of giving and financing the work. -/
theorem a_gift_to_honor_a_city_can_also_be_an_expenditure_for_a_public_work
    {A : Type}
    (gift contributesToPublicWork countsAsExpenseForWork : A → Prop)
    (transfer : A)
    (donation : gift transfer)
    (city : contributesToPublicWork transfer)
    (use : ∀ a, contributesToPublicWork a → countsAsExpenseForWork a) :
    ∃ a, gift a ∧ countsAsExpenseForWork a := ⟨transfer,donation,use transfer city⟩

/-- II-II.134.3, ad 4. Aquinas places the chief act in interior choice. He also allows that a materially small project can be carried out magnificently by comparison with works of its kind. In this example available means reach the scale called for by the smaller project and fall short of a greater one. -/
theorem a_work_beyond_a_persons_resources_in_absolute_size_can_be_distinguished_from_one_great_for_its_kind_and_within_reach
    (means measuredNeed largeNeed : Nat)
    (withinReach : measuredNeed ≤ means)
    (beyond : means < largeNeed) :
    measuredNeed < largeNeed ∧ ¬ largeNeed ≤ means := by omega

/-- II-II.134.4, arg. 1. The objector reasons from magnificence’s material agreement with liberality and the latter’s attachment to justice. The same argument already appeared in the division of fortitude and requires exclusive affiliations. -/
theorem an_affinity_with_justice_through_money_excludes_an_affinity_with_fortitude_only_under_a_uniqueness_rule
    {V : Type}
    (concernsMoney alliedToJustice alliedToFortitude : V → Prop)
    (magnificence : V)
    (money : concernsMoney magnificence)
    (affiliation : ∀ v, concernsMoney v → alliedToJustice v)
    (exclusive : ∀ v, alliedToJustice v → ¬ alliedToFortitude v) :
    ¬ alliedToFortitude magnificence := Aquinas.PartsOfFortitude.the_money_objection_uses_a_principle_of_unique_affiliation concernsMoney alliedToJustice alliedToFortitude magnificence money affiliation exclusive

/-- II-II.134.4, arg. 2. The objection opposes expenditure as an operation to fear and daring as passions. This excludes an allied virtue only by requiring it to include the very matter fortitude moderates, in addition to a shared feature of difficulty. -/
theorem an_exclusive_inference_from_expenditure_to_justice_would_require_all_affiliated_virtues_to_share_fortitudes_specific_matter
    {V : Type}
    (directlyTreatsFear alliedToFortitude : V → Prop)
    (magnificence : V)
    (differentMatter : ¬ directlyTreatsFear magnificence)
    (restriction : ∀ v, alliedToFortitude v → directlyTreatsFear v) :
    ¬ alliedToFortitude magnificence := fun h => differentMatter (restriction magnificence h)

/-- II-II.134.4, arg. 3. The objector uses Aristotle’s comparison of a magnificent person with one who knows to associate magnificence with prudence. The comparison would remove the other affiliation only under an exclusive ground. -/
theorem the_comparison_with_one_who_knows_does_not_exclude_an_affinity_through_difficulty_unless_affinities_are_exclusive
    {V : Type}
    (usesJudgment hasPrudentialLikeness alliedToFortitude : V → Prop)
    (magnificence : V)
    (comparison : usesJudgment magnificence)
    (cognition : ∀ v, usesJudgment v → hasPrudentialLikeness v)
    (exclusion : ∀ v, hasPrudentialLikeness v → ¬ alliedToFortitude v) :
    ¬ alliedToFortitude magnificence := exclusion magnificence (cognition magnificence comparison)

/-- II-II.134.4, s. c.. The contrary invokes three classifications. The answer supplies the principle for accepting them: the undertaking is difficult through possible loss of resources, a lesser difficulty than danger to the person. -/
theorem the_classification_of_magnificence_by_cicero_macrobius_and_andronicus_is_intelligible_from_its_lesser_arduous_matter
    {V : Type}
    (treatsArduous lesserThanMortalDanger alliedToFortitude : V → Prop)
    (magnificence : V)
    (difficulty : treatsArduous magnificence)
    (comparison : lesserThanMortalDanger magnificence)
    (affinity : ∀ v, treatsArduous v → lesserThanMortalDanger v → alliedToFortitude v) :
    alliedToFortitude magnificence := Aquinas.MagnificenceAndExpense.the_difficulty_of_great_expenditure_explains_an_alliance_with_fortitude treatsArduous lesserThanMortalDanger alliedToFortitude magnificence difficulty comparison affinity

/-- II-II.134.4, ad 1. The reply distinguishes the debt considered by justice from the appetites considered by liberality and magnificence. Applying the earlier account of one payment isolates both its due character and its contribution to the great work. Liberality also evaluates affection for the money. -/
theorem an_outlay_can_be_considered_as_due_to_another_and_as_supporting_a_great_work
    {A : Type}
    (usesWealth dueToAnother supportsGreatWork : A → Prop)
    (outlay : A)
    (use : usesWealth outlay)
    (debt : dueToAnother outlay)
    (work : supportsGreatWork outlay) :
    ∃ a, usesWealth a ∧ dueToAnother a ∧ supportsGreatWork a := Aquinas.TheProperUseOfWealthAndTheGiversDispositionDisputed.justice_and_magnificence_add_distinct_aspects_to_the_use_of_external_goods usesWealth dueToAnother supportsGreatWork outlay use debt work

/-- II-II.134.4, ad 2. The reply locates agreement in the condition of being arduous. Spending and fearing can instantiate this condition while differing in what is moderated. -/
theorem distinct_matters_can_agree_in_difficulty_without_becoming_one_and_the_same_matter
    {M : Type}
    (arduous : M → Prop)
    (expenditure fear : M)
    (project : arduous expenditure)
    (danger : arduous fear)
    (different : expenditure ≠ fear) :
    ¬ (∀ a b, arduous a → arduous b → a = b) := fun h => different (h expenditure fear project danger)

/-- II-II.134.4, ad 3. Aquinas explains Aristotle’s comparison with knowledge by the need to proportion costs. The earlier result on a great undertaking provides a risk from the loss that failure could bring. Applying the prudential premise gives a reason for deliberation. -/
theorem the_scale_of_the_likely_loss_can_make_careful_comparison_of_cost_and_work_necessary
    {A : Type}
    (highCostOfFailure carriesRisk needsCarefulAssessment : A → Prop)
    (project : A)
    (stakes : highCostOfFailure project)
    (loss : ∀ a, highCostOfFailure a → carriesRisk a)
    (care : ∀ a, carriesRisk a → needsCarefulAssessment a) :
    needsCarefulAssessment project := Aquinas.PartsOfFortitude.a_great_undertaking_can_have_danger_from_what_failure_would_cost highCostOfFailure carriesRisk needsCarefulAssessment project stakes loss care

end Aquinas.TheCostOfAWorkTheMeansOfItsMakerAndTheAffinityWithFortitudeDisputed
