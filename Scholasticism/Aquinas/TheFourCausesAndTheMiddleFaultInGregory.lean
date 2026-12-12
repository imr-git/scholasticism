import Scholasticism.Lombard.FaultPunishmentAndAuthorshipArguments
import Scholasticism.Aquinas.InternalPowersExternalInducementsAndConsent

namespace Aquinas.TheFourCausesAndTheMiddleFaultInGregory

/-- I-II.75.4, arg. 1. The objection excludes efficient and final causes by the account of evil and material and formal causes by restricting them to bodies. -/
theorem excluding_goodness_from_every_sense_of_fault_and_matter_and_form_from_moral_acts_would_eliminate_the_four_possible_modes_of_causation
    {K : Type}
    (efficient final material formal : K)
    (qualifies : K → Prop)
    (four : ∀ k, k = efficient ∨ k = final ∨ k = material ∨ k = formal)
    (evil : ¬ qualifies efficient ∧ ¬ qualifies final)
    (bodies : ¬ qualifies material ∧ ¬ qualifies formal) :
    ¬ (∃ k, qualifies k) := by
  rintro ⟨k,h⟩
  rcases four k with rfl | rfl | rfl | rfl
  · exact evil.1 h
  · exact evil.2 h
  · exact bodies.1 h
  · exact bodies.2 h

/-- I-II.75.4, ad 1. Aquinas distinguishes the good sought from its disorder and matter about which one acts from matter out of which a physical object is made. An intended end gives moral form. -/
theorem an_apparent_good_can_provide_the_end_of_a_fault_and_the_object_it_concerns_can_provide_matter_without_being_a_bodily_constituent
    {A O : Type}
    (act : A)
    (good wealth : O)
    (aims concerns madeFrom givesForm : A → O → Prop)
    (intention : aims act good)
    (subjectMatter : concerns act wealth ∧ ¬ madeFrom act wealth)
    (specification : ∀ a o, aims a o → givesForm a o) :
    (aims act good ∧ givesForm act good) ∧ (concerns act wealth ∧ ¬ madeFrom act wealth) ∧ ¬ (∀ a x, concerns a x → madeFrom a x) := ⟨⟨intention,specification _ _ intention⟩,subjectMatter,fun all => subjectMatter.2 (all _ _ subjectMatter.1)⟩

/-- I-II.75.4, arg. 2. The objection uses the dictum on generating a like thing without distinguishing moral from natural perfection. -/
theorem requiring_perfection_in_the_very_respect_in_which_a_fault_is_imperfect_would_exclude_its_producing_a_like_act
    {A : Type}
    (fault : A)
    (perfect producesLike : A → Prop)
    (defective : ¬ perfect fault)
    (dictum : ∀ a, producesLike a → perfect a) :
    ¬ producesLike fault := fun h => defective (dictum _ h)

/-- I-II.75.4, ad 2. The act can exercise a natural power while failing in its due moral measure. The comparison with generation concerns the actuality of the agent. -/
theorem a_morally_imperfect_act_can_retain_the_natural_actuality_required_to_dispose_someone_to_another_act
    {A : Type}
    (first later : A)
    (actual morallyPerfect : A → Prop)
    (disposes : A → A → Prop)
    (natureAndFault : actual first ∧ ¬ morallyPerfect first)
    (repetition : ∀ a, actual a → disposes a later) :
    (disposes first later ∧ ¬ morallyPerfect first) ∧ ¬ (∀ a, disposes a later → morallyPerfect a) := by
  have d := repetition _ natureAndFault.1
  exact ⟨⟨d,natureAndFault.2⟩,fun all => natureAndFault.2 (all _ d)⟩

/-- I-II.75.4, arg. 3. A first fault is incompatible with the universal predecessor premise. The existence of some faults with faulty causes would not by itself give that premise. -/
theorem the_regress_objection_needs_every_fault_to_have_an_earlier_fault_as_its_cause
    {A : Type}
    (first : A)
    (fault : A → Prop)
    (causes : A → A → Prop)
    (initial : fault first ∧ ¬ (∃ e, fault e ∧ causes e first)) :
    ¬ (∀ a, fault a → ∃ e, fault e ∧ causes e a) := fun all => initial.2 (all _ initial.1)

/-- I-II.75.4, ad 3. The reply grants that some faults are caused by faults while denying the universal predecessor premise. The first sin can have a cause that is no sin. -/
theorem a_first_fault_with_a_cause_other_than_fault_and_a_subsequent_fault_with_a_faulty_cause_can_both_occur
    {A : Type}
    (source first later : A)
    (fault : A → Prop)
    (causes : A → A → Prop)
    (causalOrder : causes source first ∧ causes first later)
    (kinds : ¬ fault source ∧ fault first ∧ fault later)
    (firstness : ∀ a, fault a → ¬ causes a first) :
    (∃ x y, fault x ∧ fault y ∧ causes x y) ∧ (∃ x, ¬ fault x ∧ causes x first) ∧ ¬ (∀ y, fault y → ∃ x, fault x ∧ causes x y) := by
  refine ⟨⟨first,later,kinds.2.1,kinds.2.2,causalOrder.2⟩,⟨source,kinds.1,causalOrder.1⟩,?_⟩
  intro all
  obtain ⟨x,f,c⟩ := all first kinds.2.1
  exact firstness _ f c

/-- I-II.75.4, s. c.. Gregory on Ezekiel I.11.24 gives three alternatives for an unrepented fault. His example makes theft a penal consequence of prior cupidity and a cause of later perjury. Lombard II.36 c.1 transmits the full division. -/
theorem gregorys_intermediate_theft_arises_from_covetousness_and_gives_rise_to_perjury_supplying_an_instance_of_one_sin_causing_another
    {A : Type}
    (cupidity theft perjury : A)
    (time : A → Nat)
    (leads penalFor : A → A → Prop)
    (sin : A → Prop)
    (sequence : leads cupidity theft ∧ leads theft perjury)
    (before : ∀ x y, leads x y → time x < time y)
    (penal : ∀ x y, leads x y → penalFor y x)
    (faults : sin theft ∧ sin perjury) :
    ((penalFor theft cupidity ∧ leads theft perjury) ∧ cupidity ≠ perjury) ∧ (∃ x y, sin x ∧ sin y ∧ leads x y) := by
  have h := Lombard.a_middle_fault_can_be_penal_for_one_fault_and_causal_for_another cupidity theft perjury time leads penalFor sequence before penal
  exact ⟨h,⟨theft,perjury,faults.1,faults.2,h.1.2⟩⟩

/-- I-II.75.4, co.. Aquinas distinguishes direct and incidental efficient causes, matter for a dispute, an ambitious end for simony, and the formal specification received from the intended end. -/
theorem an_acquired_disposition_a_removed_restraint_accumulated_wealth_and_the_ambitious_end_explain_distinct_causal_roles_among_faults
    {A G : Type}
    (first later avarice quarrel simony ambition : A)
    (honor : G)
    (producesHabit removesRestraint preparesMatter inclined unrestrained hasMatter chosenFor : A → A → Prop)
    (seeks takesEnd moralForm : A → G → Prop)
    (antecedents : producesHabit first later ∧ removesRestraint first later ∧ preparesMatter avarice quarrel)
    (efficacy : ∀ a b, producesHabit a b → inclined a b)
    (incidental : ∀ a b, removesRestraint a b → unrestrained a b)
    (matter : ∀ a b, preparesMatter a b → hasMatter b a)
    (ambitionEnd : seeks ambition honor)
    (means : chosenFor simony ambition)
    (finality : ∀ x y g, chosenFor x y → seeks y g → takesEnd x g)
    (form : ∀ a g, takesEnd a g → moralForm a g) :
    ((inclined first later ∧ unrestrained first later) ∧ hasMatter quarrel avarice) ∧ (takesEnd simony honor ∧ moralForm simony honor) := by
  have endOfAct := Aquinas.MoralSinCauses.one_fault_can_give_another_its_end seeks chosenFor takesEnd simony ambition honor ambitionEnd means finality
  exact ⟨⟨⟨efficacy _ _ antecedents.1,incidental _ _ antecedents.2.1⟩,matter _ _ antecedents.2.2⟩,endOfAct,form _ _ endOfAct⟩

end Aquinas.TheFourCausesAndTheMiddleFaultInGregory
