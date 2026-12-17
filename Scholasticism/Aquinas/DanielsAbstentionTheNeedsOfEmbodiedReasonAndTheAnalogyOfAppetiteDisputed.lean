import Scholasticism.Aquinas.HumanKnowledge
import Scholasticism.Aquinas.TheNeedOfLifeTheGoodOfTheWorkAndTheReachOfTemperanceDisputed

namespace Aquinas.DanielsAbstentionTheNeedsOfEmbodiedReasonAndTheAnalogyOfAppetiteDisputed

/-- II-II.142.1, arg. 1. The objection reads Daniel 10 as a commendation of abstaining from selected goods during mourning. A single fitting instance defeats a blanket condemnation of abstinence while leaving open the motive of despising pleasure as intrinsically evil. -/
theorem daniels_abstention_in_mourning_excludes_a_rule_condemning_every_particular_abstention
    {A : Type}
    (practicesAbstention commendable culpable : A → Prop)
    (danielsAct : A)
    (narrative : practicesAbstention danielsAct)
    (approved : commendable danielsAct)
    (divergence : ∀ a, commendable a → ¬ culpable a) :
    ¬ (∀ a, practicesAbstention a → culpable a) := fun h => divergence danielsAct approved (h danielsAct narrative)

/-- II-II.142.1, arg. 2. The objection extends an instance of selected abstention followed by a divine gift to every bodily pleasure. The narrative can supply the particular act together with the gift while leaving the universal prescription undetermined. -/
theorem the_gift_of_knowledge_reported_in_daniel_one_does_not_by_itself_make_universal_refusal_of_pleasure_the_cause
    {P : Type}
    (followsSelectedRegimen receivesWisdom abandonsEveryPleasure : P → Prop)
    (youth : P)
    (daniel : followsSelectedRegimen youth ∧ receivesWisdom youth)
    (limitation : ¬ abandonsEveryPleasure youth) :
    ¬ (∀ p, followsSelectedRegimen p → receivesWisdom p → abandonsEveryPleasure p) := fun h => limitation (h youth daniel.1 daniel.2)

/-- II-II.142.1, arg. 3. The objector takes avoiding a source of wrongdoing as a remedy and generalizes to avoidance of pleasure. The rule extends to all pleasures only if every pleasure belongs to the excessive class. -/
theorem aristotles_advice_to_avoid_an_excess_yields_total_avoidance_only_if_every_instance_is_an_excess
    {A : Type}
    (pleasant excessive toBeAvoided : A → Prop)
    (total : ∀ a, pleasant a → excessive a)
    (remedy : ∀ a, excessive a → toBeAvoided a) :
    ∀ a, pleasant a → toBeAvoided a := fun a h => remedy a (total a h)

/-- II-II.142.1, s. c.. The contrary invokes Aristotle’s opposition of insensibility to temperance. The answer explains the fault through neglect of what sustains life and thereby the failure to meet a proper natural measure. -/
theorem an_abstention_that_omits_what_the_natural_end_requires_meets_the_criterion_of_a_defect_in_temperance
    {A : Type}
    (omitsNecessary conformsToNaturalOrder temperate : A → Prop)
    (omission : A)
    (neglect : omitsNecessary omission)
    (endOfUse : ∀ a, omitsNecessary a → ¬ conformsToNaturalOrder a)
    (virtue : ∀ a, temperate a → conformsToNaturalOrder a) :
    ¬ temperate omission := fun h => endOfUse omission neglect (virtue omission h)

/-- II-II.142.1, ad 1. The reply reads the subsequent revelation in Daniel 10 as illuminating the purpose of the choice. Given its due place within bodily needs and a contemplative intention, the earlier distinction places it outside the class of culpable refusal of necessary goods. -/
theorem daniels_intention_toward_contemplation_furnishes_a_case_of_reasoned_abstention_without_the_insensibility_under_discussion
    {A : Type}
    (abstains meetsNeed culpablyInsensible : A → Prop)
    (danielsAct : A)
    (restraint : abstains danielsAct)
    (fitting : meetsNeed danielsAct)
    (defect : ∀ a, culpablyInsensible a → ¬ meetsNeed a) :
    ∃ a, abstains a ∧ ¬ culpablyInsensible a := Aquinas.FailuresOfTemperance.a_reasoned_abstention_can_differ_from_refusal_of_what_life_requires abstains meetsNeed culpablyInsensible danielsAct restraint fitting defect

/-- II-II.142.1, ad 2. The reply recalls the account of rational activity’s dependence on sensory powers and their organs. In the embodied condition this gives a reason against universal neglect of bodily sustenance. The conclusion is a dependency in Aquinas’s psychology. -/
theorem the_operation_of_embodied_reason_in_aquinas_account_requires_the_sustenance_on_which_the_sensory_organs_depend
    {P F : Type}
    (understands considersInParticular turnsToImage : P → F → Prop)
    (bodilyOrgansSupported receivesSustenance : P → Prop)
    (thinker : P)
    (nature : F)
    (activity : understands thinker nature)
    (particular : ∀ p f, understands p f → considersInParticular p f)
    (embodied : ∀ p f, considersInParticular p f → turnsToImage p f)
    (organs : ∀ p f, turnsToImage p f → bodilyOrgansSupported p)
    (life : ∀ p, bodilyOrgansSupported p → receivesSustenance p) :
    receivesSustenance thinker := life thinker (organs thinker nature (Aquinas.Prima.embodied_understanding_requires_a_return_to_phantasms P F thinker nature understands considersInParticular turnsToImage activity particular embodied))

theorem the_remedy_against_excess_does_not_rule_out_a_use_that_agrees_with_the_appropriate_need (occasion : Bool) : Aquinas.TheNeedOfLifeTheGoodOfTheWorkAndTheReachOfTemperanceDisputed.permittedUse .necessaryForLivingWell occasion = true :=
  (Aquinas.TheNeedOfLifeTheGoodOfTheWorkAndTheReachOfTemperanceDisputed.strict_necessity_fitting_use_and_harm_are_distinct_cases_in_aquinas_account_of_pleasure occasion).2.2

/-- II-II.142.2, arg. 1. The objection cites Jerome on a child’s readiness to let go of anger and looks for the vice in children themselves. A child lacking the vice refutes a universal attribution by age, leaving the structural comparison to appetite a separate question. -/
theorem jeromes_portrait_in_matthew_eighteen_challenges_a_literal_claim_about_children_but_leaves_an_analogy_open
    {P : Type}
    (child intemperate : P → Prop)
    (person : P)
    (jerome : child person)
    (absence : ¬ intemperate person) :
    ¬ (∀ p, child p → intemperate p) := fun h => absence (h person jerome)

/-- II-II.142.2, arg. 2. The objection cites Aristotle on the smaller scope for error in a desire relative to a natural need. A desire within its due measure can be natural in object yet lack intemperance. -/
theorem the_presence_of_natural_desire_does_not_alone_establish_the_disorder_of_excessive_desire
    {A : Type}
    (naturalDesire excessive intemperate : A → Prop)
    (appetite : A)
    (natural : naturalDesire appetite)
    (measure : ¬ excessive appetite)
    (defect : ∀ a, intemperate a → excessive a) :
    ∃ a, naturalDesire a ∧ ¬ intemperate a := ⟨appetite,natural,fun h => measure (defect appetite h)⟩

/-- II-II.142.2, arg. 3. The objector contrasts nurturing the child with repressing disordered desire. The apparent opposition requires identifying the natural good to be nurtured with the defect of measure in need of correction. -/
theorem colossians_on_putting_away_wrong_desire_conflicts_with_nurturing_a_child_only_if_the_same_thing_is_nurtured_and_corrected
    {X : Type}
    (nurtured corrected : X → Prop)
    (naturalGood excess : X)
    (care : nurtured naturalGood)
    (correction : corrected excess)
    (incompatibility : ∀ x, nurtured x → ¬ corrected x) :
    naturalGood ≠ excess := fun h => incompatibility naturalGood care (h ▸ correction)

/-- II-II.142.2, s. c.. The contrary cites Ethics 3. Aquinas gives shared form, growth through indulgence and the need for guidance as the three respects. The prior result on increasing desire supplies the inference for the growth and guidance part, with no attribution of an adult vice to children. -/
theorem aristotles_analogy_of_excessive_desire_with_a_child_can_be_explained_by_its_increase_when_left_without_measure
    {A : Type}
    (indulged strongerAppetite needsGuidance : A → Prop)
    (desire : A)
    (unmeasured : indulged desire)
    (augustine : ∀ a, indulged a → strongerAppetite a)
    (measure : ∀ a, strongerAppetite a → needsGuidance a) :
    needsGuidance desire := Aquinas.FailuresOfTemperance.unchecked_desire_can_grow_by_being_indulged indulged strongerAppetite needsGuidance desire unmeasured augustine measure

/-- II-II.142.2, ad 1. The reply limits the argument from Matthew 18 to the literal reading. A similarity between a feature of a child and an excessive desire fails to yield identity of the subjects. -/
theorem a_comparison_with_one_feature_of_childhood_does_not_predicate_the_compared_vice_of_each_child
    {X : Type}
    (analogousInOneRespect : X → X → Prop)
    (childFeature excessiveDesire : X)
    (likeness : analogousInOneRespect childFeature excessiveDesire)
    (distinction : childFeature ≠ excessiveDesire) :
    ¬ (∀ x y, analogousInOneRespect x y → x = y) := fun h => distinction (h childFeature excessiveDesire likeness)

/-- II-II.142.2, ad 2. Aquinas distinguishes being natural by genus from being proportioned to the specific need. For a choice of food the measure can be exceeded even though its object belongs to a preservation-related kind. The formal implication is about this distinction of quantity and kind. -/
theorem an_appetite_can_be_natural_in_kind_while_what_is_sought_exceeds_the_quantity_required_by_nature
    {A : Type}
    (naturalInKind : A → Prop)
    (amount need : A → Nat)
    (choice : A)
    (object : naturalInKind choice)
    (excess : need choice < amount choice) :
    naturalInKind choice ∧ ¬ (∀ a, naturalInKind a → amount a ≤ need a) := ⟨object,fun h => Nat.not_le_of_lt excess (h choice object)⟩

/-- II-II.142.2, ad 3. The reply distinguishes what belongs to the child’s nature and what concerns incomplete rational direction. The model separates two aspects that may call for different responses without implying opposition between care for the child and education. -/
theorem nurturing_the_persons_natural_good_leaves_room_to_correct_an_immature_judgment
    {X : Type}
    (oughtNurture needsGuidance : X → Prop)
    (naturalGood immatureJudgment : X)
    (care : oughtNurture naturalGood)
    (teaching : needsGuidance immatureJudgment)
    (differentAspects : naturalGood ≠ immatureJudgment) :
    ∃ x y, x ≠ y ∧ oughtNurture x ∧ needsGuidance y := ⟨naturalGood,immatureJudgment,differentAspects,care,teaching⟩

end Aquinas.DanielsAbstentionTheNeedsOfEmbodiedReasonAndTheAnalogyOfAppetiteDisputed
