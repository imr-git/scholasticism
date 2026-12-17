import Scholasticism.Aquinas.WealthAsInstrumentAndTheRangeOfPaulsWarning

namespace Aquinas.TheBeginningOfPrideAndTheBeginningOfSin

/-- I-II.84.2, arg. 1. The first objection treats the botanical root and first principle as equivalent, and implicitly requires uniqueness to conclude that only greed is first. -/
theorem identifying_every_root_with_one_unique_beginning_excludes_pride_only_if_root_and_beginning_have_the_same_explanatory_order
    {V : Type}
    (greed pride : V)
    (root beginning : V → Prop)
    (radical : root greed)
    (same : ∀ v, root v → beginning v)
    (unique : ∀ x y, beginning x → beginning y → x = y)
    (distinct : greed ≠ pride) :
    beginning greed ∧ ¬ beginning pride := by
  have g := same _ radical
  exact ⟨g,fun p => distinct (unique _ _ g p)⟩

/-- I-II.84.2, arg. 2. Sirach places turning away from the Lord at the beginning of human pride. The objection takes this turning as another particular fault and the priority as strict in a single order. -/
theorem if_departure_is_a_particular_prior_fault_the_objection_blocks_an_exceptionless_strict_priority_of_pride
    {V : Type}
    (pride departure : V)
    (fault : V → Prop)
    (before : V → V → Prop)
    (apostasy : fault departure)
    (witness : before departure pride)
    (asymmetric : ∀ x y, before x y → ¬ before y x) :
    ¬ (∀ v, fault v → before pride v) := fun all => asymmetric _ _ witness (all _ apostasy)

/-- I-II.84.2, ad 2. One answer considers aversion from the immutable good as a common condition. Another counts refusal of the highest superior as the first species of pride. The priority within a species list cannot be substituted for priority of an individual act. -/
theorem departure_can_enter_the_account_as_an_aspect_common_to_faults_or_as_the_first_specific_refusal_of_submission
    {F : Type}
    (deviation rebellion : F)
    (fault markedByAversion refusalOfHighest speciesOfPride : F → Prop)
    (caseOfFault : fault deviation)
    (general : ∀ f, fault f → markedByAversion f)
    (special : refusalOfHighest rebellion)
    (ranking : ∀ f, refusalOfHighest f → speciesOfPride f) :
    markedByAversion deviation ∧ speciesOfPride rebellion := ⟨general _ caseOfFault,ranking _ special⟩

/-- I-II.84.2, arg. 3. Augustine contrasts love of self carried to contempt of God with love of God carried to contempt of self. The Summa objection identifies the earthly society with Babylon and uses its formative love to argue for a root. -/
theorem the_two_loves_in_augustine_distinguish_the_cities_before_the_objector_draws_a_conclusion_about_the_beginning_of_each_fault
    {C L : Type}
    (earthly heavenly : C)
    (selfLove divineLove : L)
    (forms : L → C → Prop)
    (beginsEarthly : L → Prop)
    (cities : forms selfLove earthly ∧ forms divineLove heavenly)
    (opposition : ¬ forms divineLove earthly)
    (rule : ∀ l, forms l earthly → beginsEarthly l) :
    (beginsEarthly selfLove ∧ selfLove ≠ divineLove) ∧ earthly ≠ heavenly := by
  exact ⟨⟨rule _ cities.1,fun eq => opposition (eq ▸ cities.1)⟩,fun eq => opposition (eq.symm ▸ cities.2)⟩

/-- I-II.84.2, ad 3. The identity intended in the reply concerns an agent who wills excellence for himself in a disordered manner. It does not require every love of self to be disordered. -/
theorem disordered_love_of_self_and_desire_for_excellence_can_describe_one_intention_when_the_agent_wants_that_excellence_as_a_good_for_himself
    {P : Type}
    (seeker : P)
    (excessiveExcellence wantsOwnGood selfLove disordered : P → Prop)
    (ambition : excessiveExcellence seeker)
    (good : ∀ p, excessiveExcellence p → wantsOwnGood p)
    (definition : ∀ p, wantsOwnGood p → selfLove p)
    (excess : ∀ p, excessiveExcellence p → disordered p) :
    excessiveExcellence seeker ∧ selfLove seeker ∧ disordered seeker := ⟨ambition,definition _ (good _ ambition),excess _ ambition⟩

/-- I-II.84.2, s. c.. The relation is directed. A two-description interpretation makes the Greek clause true without giving the direction needed to infer the Latin claim. This tests the logical force of the two wordings and does not adjudicate their textual priority. -/
theorem the_direction_from_pride_to_fault_in_aquinass_latin_does_not_follow_from_naming_sin_as_prides_beginning_in_the_greek_clause
    {D : Type}
    (pride sin : D)
    (different : pride ≠ sin) :
    ∃ first : D → D → Prop, first sin pride ∧ ¬ first pride sin := by
  refine ⟨fun x y => x = sin ∧ y = pride,⟨rfl,rfl⟩,?_⟩
  exact fun h => different h.1

/-- I-II.84.2, co.. The desire for excellence in the nearby account of fallen thrones is specific. The end explains intention and the resources explain opportunity. Comparing the two requires keeping the order explicit. -/
theorem the_promised_excellence_can_be_first_in_intention_while_the_resources_that_make_pursuit_possible_are_first_in_execution
    {V : Type}
    (pride greed : V)
    (desiredEnd suppliesMeans firstIntended executionRoot : V → Prop)
    (endGood : desiredEnd pride)
    (wealth : suppliesMeans greed)
    (intent : ∀ v, desiredEnd v → firstIntended v)
    (opportunity : ∀ v, suppliesMeans v → executionRoot v)
    (distinguish : ¬ desiredEnd greed) :
    (firstIntended pride ∧ executionRoot greed) ∧ pride ≠ greed := by
  have r := Aquinas.MoralCapitalVices.the_root_in_execution_differs_from_the_beginning_in_intention desiredEnd suppliesMeans firstIntended executionRoot pride greed endGood wealth intent opportunity
  exact ⟨r,fun eq => distinguish (eq ▸ endGood)⟩

end Aquinas.TheBeginningOfPrideAndTheBeginningOfSin
