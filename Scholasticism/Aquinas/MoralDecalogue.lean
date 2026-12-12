import Scholasticism.Aquinas.MoralOldPrecepts

namespace Aquinas.MoralDecalogue

/-- I-II.100.1. An obligation grounded in rational good can require instruction before its concrete content is recognized. -/
theorem naturally_grounded_moral_judgment_can_require_teaching
    {P : Type}
    (rationalGood naturalPrecept needsTeaching immediatelyObvious : P → Prop)
    (p : P)
    (good : rationalGood p)
    (foundation : ∀ x, rationalGood x → naturalPrecept x)
    (mediated : needsTeaching p)
    (distinction : ∀ x, needsTeaching x → ¬ immediatelyObvious x) :
    naturalPrecept p ∧ ¬ immediatelyObvious p := ⟨foundation p good, distinction p mediated⟩

/-- I-II.100.2. An act indispensable for rational order falls under command while a further perfection can be proposed under counsel. -/
theorem precept_and_counsel_follow_different_degrees_of_necessity
    {A : Type}
    (necessaryForOrder furtherPerfection commanded counseled : A → Prop)
    (x y : A)
    (essential : necessaryForOrder x)
    (completion : furtherPerfection y)
    (obligation : ∀ a, necessaryForOrder a → commanded a)
    (counselRule : ∀ a, furtherPerfection a → counseled a) :
    commanded x ∧ counseled y := ⟨obligation x essential, counselRule y completion⟩

/-- I-II.100.3. General principles yield proximate commands from which more particular determinations can in turn be inferred. -/
theorem the_decalogue_mediates_two_orders_of_inference
    {P : Type}
    (entails : P → P → Prop)
    (first command conclusion : P)
    (proximate : entails first command)
    (further : entails command conclusion)
    (consequence : ∀ x y z, entails x y → entails y z → entails x z) :
    entails first conclusion := consequence first command conclusion proximate further

inductive Command where
  | oneGod | divineName | sabbath | parents | life | marriage | property
  | testimony | covetSpouse | covetGoods
  deriving DecidableEq

def firstTable : List Command := [.oneGod, .divineName, .sabbath]
def secondTable : List Command :=
  [.parents, .life, .marriage, .property, .testimony, .covetSpouse, .covetGoods]

/-- I-II.100.4. In the Augustinian numbering the two tables have three
and seven entries and every named command belongs to one of them. -/
theorem augustinian_numbering_covers_ten :
    firstTable.length = 3 ∧ secondTable.length = 7 ∧
    ∀ c : Command, c ∈ firstTable ++ secondTable := by
  refine ⟨rfl, rfl, ?_⟩
  intro c
  cases c <;> decide

/-- I-II.100.5. Unity of worship, honor to the divine name and sanctified rest order worship to God as principle, truth and end. -/
theorem the_first_table_orders_three_forms_of_reverence
    {A : Type}
    (honorsUnity honorsTruth restsInGood directsToGod : A → Prop)
    (a : A)
    (three : honorsUnity a ∧ honorsTruth a ∧ restsInGood a)
    (worship : ∀ x, honorsUnity x → honorsTruth x → restsInGood x → directsToGod x) :
    directsToGod a := worship a three.1 three.2.1 three.2.2

/-- I-II.100.6. Those from whom one first receives life have a claim preceding other private relations in Aquinas’s order of debts. -/
theorem priority_of_benefaction_explains_the_place_of_parents
    {R : Type}
    (greaterBenefaction greaterDebt earlier : R → R → Prop)
    (parents other : R)
    (sourceOfLife : greaterBenefaction parents other)
    (gratitude : ∀ x y, greaterBenefaction x y → greaterDebt x y)
    (arrangement : ∀ x y, greaterDebt x y → earlier x y) :
    earlier parents other := arrangement parents other (gratitude parents other sourceOfLife)

/-- I-II.100.7. The article applies the conception of wisdom as ordering each thing in its due mode to divine instruction. -/
theorem sapiential_order_grounds_the_mode_of_promulgation
    {P : Type}
    (fromDivineWisdom wiselyOrdered dueMode : P → Prop)
    (p : P)
    (datum : fromDivineWisdom p)
    (wisdom : ∀ x, fromDivineWisdom x → wiselyOrdered x)
    (arrangement : ∀ x, wiselyOrdered x → dueMode x) :
    dueMode p := arrangement p (wisdom p datum)

/-- I-II.100.8. A disposition derogating from the very end of justice fails the criterion for an equitable dispensation. -/
theorem dispensation_cannot_set_aside_the_order_of_justice_as_such
    {A : Type}
    (contradictsJustice servesJustice legitimateDispensation : A → Prop)
    (a : A)
    (opposition : contradictsJustice a)
    (incompatible : ∀ x, contradictsJustice x → ¬ servesJustice x)
    (endOfLaw : ∀ x, legitimateDispensation x → servesJustice x) :
    ¬ legitimateDispensation a := fun h => incompatible a opposition (endOfLaw a h)

/-- I-II.100.9. Rendering due honor to parents fulfills this deed even where a settled habit of filial piety is still absent. -/
theorem performance_of_a_duty_can_precede_a_rooted_habit
    {A : Type}
    (honorsParents meetsDeed hasRootedPiety : A → Prop)
    (a : A)
    (act : honorsParents a)
    (precept : ∀ x, honorsParents x → meetsDeed x)
    (learner : ¬ hasRootedPiety a) :
    ∃ x, meetsDeed x ∧ ¬ hasRootedPiety x := ⟨a, precept a act, learner⟩

/-- I-II.100.10. A person can render the material honor due to a parent while lacking what belongs to a further precept of charity. -/
theorem the_precept_of_charity_differs_from_a_particular_duty
    {A : Type}
    (honors meetsHonor hasCharity meetsCharity : A → Prop)
    (a : A)
    (deed : honors a)
    (ruleOfHonor : ∀ x, honors x → meetsHonor x)
    (absence : ¬ hasCharity a)
    (love : ∀ x, meetsCharity x → hasCharity x) :
    meetsHonor a ∧ ¬ meetsCharity a := ⟨ruleOfHonor a deed, fun h => absence (love a h)⟩

/-- I-II.100.11. The prohibition of a false judgment gives a particular determination under the more general moral prohibition of false testimony. -/
theorem a_further_moral_precept_can_specify_false_witness
    {A : Type}
    (falseJudgment bearsFalseWitness prohibited : A → Prop)
    (a : A)
    (verdict : falseJudgment a)
    (specification : ∀ x, falseJudgment x → bearsFalseWitness x)
    (command : ∀ x, bearsFalseWitness x → prohibited x) :
    prohibited a := command a (specification a verdict)

/-- I-II.100.12. A precept can direct just conduct without having the efficient power to confer the grace of justification. -/
theorem doing_what_is_just_differs_from_being_made_just
    {P : Type}
    (prescribesDue directsJustice confersGrace justifiesEfficiently : P → Prop)
    (p : P)
    (content : prescribesDue p)
    (justice : ∀ x, prescribesDue x → directsJustice x)
    (limitation : ¬ confersGrace p)
    (cause : ∀ x, justifiesEfficiently x → confersGrace x) :
    directsJustice p ∧ ¬ justifiesEfficiently p := ⟨justice p content, fun h => limitation (cause p h)⟩

end Aquinas.MoralDecalogue
