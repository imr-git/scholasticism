import Scholasticism.Aquinas.TheMeasureOfChoiceAndThePossibilityOfAngelicFault
import Scholasticism.Aquinas.ComparisonEmulationAndEnvyDisputed

namespace Aquinas.Prima

/-- ST I. 63.2, arg. 1 What pleases the instigator?. -/
theorem delight_in_someones_performing_a_sin_implies_a_personal_appetite_for_its_object_only_if_both_delights_have_the_same_ground
    (Person Kind : Type)
    (spirit : Person)
    (spectacle : Kind)
    (pleasedAt desiresPleasure canCommit : Person → Kind → Prop)
    (report : pleasedAt spirit spectacle)
    (transfer : ∀ p k, pleasedAt p k → desiresPleasure p k)
    (efficacy : ∀ p k, desiresPleasure p k → canCommit p k)
    : desiresPleasure spirit spectacle ∧ canCommit spirit spectacle := by
  have h := transfer _ _ report
  exact ⟨h,efficacy _ _ h⟩

/-- ST I. 63.2, arg. 2 The extension of a class of vices. -/
theorem counting_avarice_anger_and_acedia_as_spiritual_would_admit_each_to_an_angel_if_the_predicate_had_one_unrestricted_sense
    (Kind : Type)
    (avarice anger acedia : Kind)
    (spiritual possible : Kind → Prop)
    (list : spiritual avarice ∧ spiritual anger ∧ spiritual acedia)
    (reach : ∀ k, spiritual k → possible k)
    : possible avarice ∧ possible anger ∧ possible acedia := by
  exact ⟨reach _ list.1,reach _ list.2.1,reach _ list.2.2⟩

/-- ST I. 63.2, arg. 3 Gregory’s genealogy and the objector’s causal premise. -/
theorem the_availability_of_a_capital_vice_implies_each_daughter_in_the_same_subject_only_under_a_transfer_of_availability_to_every_effect
    (Kind : Type)
    (pride envy hatred detraction : Kind)
    (available : Kind → Prop)
    (givesRise : Kind → Kind → Prop)
    (root : available pride)
    (family : givesRise pride envy ∧ givesRise envy hatred ∧ givesRise envy detraction)
    (transfer : ∀ x y, available x → givesRise x y → available y)
    : available envy ∧ available hatred ∧ available detraction := by
  have e := transfer _ _ root family.1
  exact ⟨e,transfer _ _ e family.2.1,transfer _ _ e family.2.2⟩

/-- ST I. 63.2, s. c. Augustine on Paul’s works of the flesh. -/
theorem augustines_spiritual_instigator_of_bodily_faults_refutes_the_claim_that_a_bodily_subject_is_needed_for_every_work_of_the_flesh
    (Person Kind : Type)
    (devil : Person)
    (pride envy drunkenness : Kind)
    (body : Person → Prop)
    (incites has : Person → Kind → Prop)
    (paulineFlesh : Kind → Prop)
    (spirit : ¬ body devil)
    (vices : has devil pride ∧ has devil envy)
    (instigation : incites devil drunkenness ∧ ¬ has devil drunkenness)
    (apostle : paulineFlesh envy)
    : (has devil pride ∧ incites devil drunkenness) ∧ ¬ (∀ x k, incites x k → has x k) ∧ ¬ (∀ x k, paulineFlesh k → has x k → body x) := by
  exact ⟨⟨vices.1,instigation.1⟩,fun all => instigation.2 (all _ _ instigation.1),fun all => spirit (all _ _ apostle vices.2)⟩

/-- ST I. 63.2, co. Responsibility and personal attraction. -/
theorem liability_for_each_kind_of_fault_to_which_one_incites_another_extends_beyond_the_objects_one_can_personally_desire
    (Person Kind : Type)
    (spirit : Person)
    (bodilyAct : Kind)
    (humanFault bodily : Kind → Prop)
    (induces liable desires : Person → Kind → Prop)
    (range : ∀ k, humanFault k → induces spirit k)
    (responsibility : ∀ p k, induces p k → liable p k)
    (caseKind : humanFault bodilyAct ∧ bodily bodilyAct)
    (incorporeal : ∀ k, bodily k → ¬ desires spirit k)
    : (∀ k, humanFault k → liable spirit k) ∧ (liable spirit bodilyAct ∧ ¬ desires spirit bodilyAct) ∧ ¬ (∀ k, liable spirit k → desires spirit k) := by
  have all := fun k h => responsibility spirit k (range k h)
  have l := all _ caseKind.1
  have n := incorporeal _ caseKind.2
  exact ⟨all,⟨l,n⟩,fun f => n (f _ l)⟩

/-- ST I. 63.2, co. Why pride comes first. -/
theorem a_fault_in_pursuing_a_compatible_spiritual_good_is_pride_when_the_initial_disorder_consists_in_refusing_the_higher_measure
    (Kind : Type)
    (firstChoice : Kind)
    (spiritual suited refusedRule pride disordered : Kind → Prop)
    (object : spiritual firstChoice ∧ suited firstChoice)
    (wrong : disordered firstChoice)
    (reason : ∀ x, spiritual x → suited x → disordered x → refusedRule x)
    (definitionPride : ∀ x, refusedRule x → pride x)
    : pride firstChoice ∧ (suited firstChoice ∧ refusedRule firstChoice) := by
  have r := reason _ object.1 object.2 wrong
  exact ⟨definitionPride _ r,object.2,r⟩

/-- ST I. 63.2, co. When another person’s good becomes an obstacle. -/
theorem another_persons_good_can_become_an_occasion_of_envy_when_a_prior_demand_for_unshared_excellence_makes_it_appear_an_obstacle
    (Person Kind : Type)
    (rebel : Person)
    (humanGood : Kind)
    (envy : Person → Kind → Prop)
    (obstacle : Kind → Person → Prop)
    (singular : Person → Prop)
    (othersGood grieves : Kind → Prop)
    (caseEnvy : envy rebel humanGood)
    (appraisal : ∀ p k, envy p k → obstacle k p)
    (prior : ∀ p, obstacle humanGood p → singular p)
    (neighbor : othersGood humanGood)
    (grief : ∀ k, obstacle k rebel → grieves k)
    : singular rebel ∧ (∃ k, othersGood k ∧ grieves k) := by
  have s := envy_depends_on_the_desire_for_singular_excellence Person Kind rebel humanGood envy obstacle singular caseEnvy appraisal prior
  have h := Aquinas.ComparisonEmulationAndEnvyDisputed.one_good_can_belong_to_a_neighbor_and_occasion_sorrow_under_an_appraisal_of_comparative_loss othersGood (fun k => obstacle k rebel) grieves humanGood neighbor (appraisal _ _ caseEnvy) grief
  exact ⟨s,h⟩

/-- ST I. 63.2, ad 1 The harm to the human actor. -/
theorem envy_can_explain_pleasure_at_a_persons_sin_without_attraction_to_the_bodily_pleasure_the_person_seeks
    (Kind : Type)
    (humanSin : Kind)
    (harms welcomed bodily desiredAsPleasure : Kind → Prop)
    (injury : harms humanSin)
    (object : bodily humanSin)
    (envy : ∀ k, harms k → welcomed k)
    (lack : ∀ k, bodily k → ¬ desiredAsPleasure k)
    : (welcomed humanSin ∧ ¬ desiredAsPleasure humanSin) ∧ ¬ (∀ k, welcomed k → desiredAsPleasure k) := by
  have w := envy _ injury
  have n := lack _ object
  exact ⟨⟨w,n⟩,fun all => n (all _ w)⟩

/-- ST I. 63.2, ad 2 Two extensions of avarice. -/
theorem avarice_extended_to_every_created_good_can_describe_spiritual_pride_while_avarice_about_monetary_goods_lacks_its_proper_object
    (Kind : Type)
    (rank : Kind)
    (monetizable created excessive strictAvarice broadAvarice pride : Kind → Prop)
    (spiritual : created rank ∧ ¬ monetizable rank)
    (demand : excessive rank ∧ pride rank)
    (special : ∀ k, strictAvarice k → monetizable k)
    (broad : ∀ k, created k → excessive k → broadAvarice k)
    : (pride rank ∧ broadAvarice rank) ∧ ¬ strictAvarice rank ∧ ¬ (∀ k, broadAvarice k → strictAvarice k) := by
  have b := broad _ spiritual.1 demand.1
  have n := fun h => spiritual.2 (special _ h)
  exact ⟨⟨demand.2,b⟩,n,fun all => n (all _ b)⟩

/-- ST I. 63.2, ad 2 The will, passion and bodily toil. -/
theorem resistance_to_anothers_good_can_belong_to_spiritual_will_while_passionate_anger_and_weariness_from_bodily_work_are_excluded
    (Person : Type)
    (spirit : Person)
    (passion toil anger acedia resists enviousWill : Person → Prop)
    (angel : ¬ passion spirit ∧ ¬ toil spirit)
    (angry : ∀ p, anger p → passion p)
    (weary : ∀ p, acedia p → toil p)
    (unwilling : resists spirit)
    (envy : ∀ p, resists p → enviousWill p)
    : (¬ anger spirit ∧ ¬ acedia spirit) ∧ enviousWill spirit := by
  exact ⟨⟨fun a => angel.1 (angry _ a),fun h => angel.2 (weary _ h)⟩,envy _ unwilling⟩

/-- ST I. 63.2, ad 3 How the derived vices are included. -/
theorem an_effect_of_envy_can_be_included_under_its_motive_without_positing_a_third_independent_spiritual_root
    (Kind : Type)
    (delight : Kind)
    (fromEnvy fromPride derivative independentRoot : Kind → Prop)
    (caseJoy : fromEnvy delight)
    (included : ∀ k, derivative k → fromEnvy k ∨ fromPride k)
    (dependent : ∀ k, (fromEnvy k ∨ fromPride k) → ¬ independentRoot k)
    : ¬ independentRoot delight ∧ (∀ k, derivative k → ¬ independentRoot k) := by
  exact ⟨dependent _ (Or.inl caseJoy),fun k d => dependent _ (included k d)⟩

end Aquinas.Prima
