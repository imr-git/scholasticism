import Scholasticism.Aquinas.EndsMeansAndTheTwoSensesOfRepair

namespace Aquinas.PardonMitigationAndTheKindOfTheChosenObject

/-- I-II.88.2, arg. 1. The objection holds the material good fixed while varying the place assigned to it by the agent. -/
theorem two_different_rankings_of_the_same_temporal_good_defeat_a_rule_fixing_the_persons_intention_from_the_material_thing_alone
    {A G : Type}
    (first second : A)
    (thing : G)
    (object : A → G)
    (preferred : A → Prop)
    (sameThing : object first = thing ∧ object second = thing)
    (choices : preferred first ∧ ¬ preferred second) :
    object first = object second ∧ ¬ (∀ a b, object a = object b → preferred a → preferred b) := by
  have eq := sameThing.1.trans sameThing.2.symm
  exact ⟨eq,fun h => choices.2 (h _ _ eq choices.1)⟩

/-- I-II.88.2, ad 1. Choosing an object under its morally opposed description already supplies the preference which the objection treated as undetermined. -/
theorem deliberate_choice_of_an_object_whose_formal_description_opposes_charity_expresses_a_preference_over_charity
    {A : Type}
    (option : A)
    (chosen conflicts preferred graveKind : A → Prop)
    (choice : chosen option)
    (opposition : conflicts option)
    (priority : ∀ a, chosen a → conflicts a → preferred a)
    (kind : ∀ a, conflicts a → graveKind a) :
    preferred option ∧ graveKind option := ⟨priority _ choice opposition,kind _ opposition⟩

/-- I-II.88.2, arg. 2. On the objector’s reading the contrast concerns the cause of the act. A change in cause is compatible with a single object description. -/
theorem an_explanation_by_malice_or_weakness_can_distinguish_causes_of_cases_with_the_same_object
    {A O : Type}
    (weakness malice : A)
    (object : A → O)
    (excusing : A → Prop)
    (same : object weakness = object malice)
    (causes : excusing weakness ∧ ¬ excusing malice) :
    (object weakness = object malice ∧ weakness ≠ malice) ∧ ¬ (∀ a b, object a = object b → excusing a → excusing b) := ⟨⟨same,fun eq => causes.2 (eq ▸ causes.1)⟩,fun h => causes.2 (h _ _ same causes.1)⟩

/-- I-II.88.2, ad 2. The second reply restricts the objection to veniality from the cause. The mitigating circumstance concerns this act’s imputability. -/
theorem mitigation_from_ignorance_can_apply_to_a_particular_fault_without_removing_the_opposition_specifying_its_object
    {A : Type}
    (fault : A)
    (impaired mitigated opposed graveKind : A → Prop)
    (ignorance : impaired fault)
    (mitigation : ∀ a, impaired a → mitigated a)
    (object : opposed fault)
    (kind : ∀ a, opposed a → graveKind a) :
    (mitigated fault ∧ graveKind fault) ∧ ¬ (∀ a, mitigated a → ¬ graveKind a) := by
  have mi := mitigation _ ignorance
  have gr := kind _ object
  exact ⟨⟨mi,gr⟩,fun h => h _ mi gr⟩

/-- I-II.88.2, arg. 3. The objection uses occurrence of a first movement in every kind to draw a conclusion about every kind as a whole. -/
theorem if_every_kind_has_a_sudden_instance_no_kind_is_exhausted_by_fully_deliberate_instances
    {K A : Type}
    (belongs : A → K → Prop)
    (sudden deliberate : A → Prop)
    (examples : ∀ k, ∃ a, belongs a k ∧ sudden a)
    (incomplete : ∀ a, sudden a → ¬ deliberate a) :
    ∀ k, ¬ (∀ a, belongs a k → deliberate a) := by
  intro k h
  obtain ⟨a,member,motion⟩ := examples k
  exact incomplete _ motion (h _ member)

/-- I-II.88.2, ad 3. The third reply locates the defect in the agent’s act. The sudden movement leaves the object’s kind unchanged. -/
theorem suddenness_limits_the_perfection_of_an_instance_without_excluding_a_deliberate_instance_of_its_kind
    {A K : Type}
    (first chosen : A)
    (kind : A → K)
    (deliberate full : A → Prop)
    (sameObject : kind first = kind chosen)
    (lack : ¬ deliberate first)
    (principle : ∀ a, full a → deliberate a)
    (completed : full chosen) :
    (kind first = kind chosen ∧ ¬ full first ∧ full chosen) ∧ first ≠ chosen := by
  have n := fun h => lack (principle _ h)
  exact ⟨⟨sameObject,n,completed⟩,fun eq => n (eq.symm ▸ completed)⟩

/-- I-II.88.2, s. c.. Sermon 179 contrasts false witness among the capital faults with excess food or drink among slight faults. A witness from each list distinguishes the classes. The sermon imposes specific qualifications on anger and drunkenness. -/
theorem the_two_lists_in_caesariuss_sermon_supply_witnesses_on_both_sides_of_the_classification
    {A : Type}
    (testimony excess : A)
    (capital slight : A → Prop)
    (falseWitness : capital testimony)
    (excessAtTable : slight excess)
    (contrast : ∀ a, slight a → ¬ capital a) :
    ((∃ a, capital a) ∧ (∃ a, slight a)) ∧ testimony ≠ excess := ⟨⟨⟨_,falseWitness⟩,⟨_,excessAtTable⟩⟩,fun eq => contrast _ excessAtTable (eq ▸ falseWitness)⟩

/-- I-II.88.2, co.. Aquinas distinguishes the object, a mitigating cause and subsequent pardon. The chosen example of idle words for a grave end and Ambrose’s example of pardon each defeats a different inference. -/
theorem a_light_object_can_be_chosen_for_a_grave_end_while_subsequent_pardon_classifies_the_outcome_of_an_earlier_grave_choice
    {A : Type}
    (speech forgiven : A)
    (lightByObject gravePurpose aversion receivedPardon graveByObject : A → Prop)
    (words : lightByObject speech)
    (endChosen : gravePurpose speech)
    (endEffect : ∀ a, gravePurpose a → aversion a)
    (pardon : receivedPardon forgiven)
    (former : graveByObject forgiven) :
    (∃ a, lightByObject a ∧ aversion a) ∧ (receivedPardon forgiven ∧ graveByObject forgiven) ∧ ¬ (∀ a, receivedPardon a → ¬ graveByObject a) := by
  have e := Aquinas.MoralVenialMortal.an_end_can_give_a_light_act_a_grave_orientation lightByObject gravePurpose aversion speech words endChosen endEffect
  exact ⟨e,⟨pardon,former⟩,fun all => all _ pardon former⟩

end Aquinas.PardonMitigationAndTheKindOfTheChosenObject
