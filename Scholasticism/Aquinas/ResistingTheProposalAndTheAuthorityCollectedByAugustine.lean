import Scholasticism.Aquinas.StoredImagesAndTheJudgmentOfWhatSeemsGood

namespace Aquinas.ResistingTheProposalAndTheAuthorityCollectedByAugustine

/-- I-II.80.3, arg. 1. The objection extends Job 41 on Leviathan’s incomparable earthly power to the particular capacity to necessitate a rational agent’s fault. -/
theorem the_comparison_of_powers_in_job_would_imply_compelled_wrongdoing_only_if_the_stronger_could_determine_every_act_of_the_weaker
    {C : Type}
    (leviathan person : C)
    (stronger necessitatesFault : C → C → Prop)
    (job : stronger leviathan person)
    (transfer : ∀ x y, stronger x y → necessitatesFault x y) :
    necessitatesFault leviathan person := transfer _ _ job

/-- I-II.80.3, ad 1. The reply refers to the account of inward motion. Greater power in a comparative respect cannot confer divine creative agency. -/
theorem being_more_powerful_than_a_human_being_does_not_supply_the_power_reserved_to_the_creator_of_the_rational_will
    {C : Type}
    (adversary human god : C)
    (stronger : C → C → Prop)
    (givesMotion causesWill createsSoul : C → Prop)
    (power : stronger adversary human)
    (created : adversary ≠ god)
    (inward : ∀ c, givesMotion c → causesWill c)
    (nature : ∀ c, causesWill c → createsSoul c)
    (creator : ∀ c, createsSoul c → c = god) :
    (stronger adversary human ∧ ¬ givesMotion adversary) ∧ ¬ (∀ c, stronger c human → givesMotion c) := by
  have n := fun h => created (Aquinas.MoralMovers.creator_alone_moves_will_from_within givesMotion causesWill createsSoul god adversary inward nature creator h)
  exact ⟨⟨power,n⟩,fun all => n (all _ power)⟩

/-- I-II.80.3, arg. 2. Fonteius lists sensory avenues through which a malign influence may cloud intellectual vision. The objection adds a transition from dependence on a sensory presentation to necessity of choice. -/
theorem the_account_of_sensory_influence_collected_by_augustine_requires_a_further_premise_to_yield_compulsion_of_rational_consent
    {A : Type}
    (encounter : A)
    (presented canCloud requiresPresentation forced : A → Prop)
    (quotation : presented encounter ∧ canCloud encounter)
    (psychology : requiresPresentation encounter)
    (transfer : ∀ a, presented a → canCloud a → requiresPresentation a → forced a) :
    forced encounter := transfer _ quotation.1 quotation.2 psychology

/-- I-II.80.3, ad 2. The reply grants sensory conditioning while distinguishing assent and the total loss of the use of reason. The same presented image can be resisted where reason remains free. -/
theorem sensory_presentation_and_retained_rational_use_allow_a_case_of_resistance_even_when_the_image_influences_deliberation
    {A : Type}
    (encounter : A)
    (image free resistsPossible necessary : A → Prop)
    (caseFacts : image encounter ∧ free encounter)
    (discretion : ∀ a, free a → resistsPossible a)
    (opposed : ∀ a, resistsPossible a → ¬ necessary a) :
    (image encounter ∧ ¬ necessary encounter) ∧ ¬ (∀ a, image a → necessary a) := by
  have n := opposed _ (discretion _ caseFacts.2)
  exact ⟨⟨caseFacts.1,n⟩,fun all => n (all _ caseFacts.1)⟩

/-- I-II.80.3, arg. 3. The objection connects the saying attributed to Augustine on the flesh’s resistance to the spirit with the earlier account of an induced passion. -/
theorem a_necessary_impulse_of_concupiscence_would_make_fault_necessary_if_the_impulse_were_always_itself_an_imputable_fault
    {A : Type}
    (situation : A)
    (impulseNecessary faultNecessary : A → Prop)
    (everyImpulseFault : Prop)
    (inducement : impulseNecessary situation)
    (reading : everyImpulseFault)
    (transfer : ∀ a, impulseNecessary a → everyImpulseFault → faultNecessary a) :
    faultNecessary situation := transfer _ inducement reading

/-- I-II.80.3, ad 3. Aquinas qualifies the cited dictum by actual rational resistance. The external inducement does not determine whether the person will fail to resist. -/
theorem an_actually_resisted_impulse_can_be_matter_for_the_exercise_of_virtue_without_imputing_a_fault_to_the_agent_for_that_impulse
    {A : Type}
    (occasion : A)
    (impulse resists trial fault : A → Prop)
    (caseFacts : impulse occasion ∧ resists occasion)
    (matter : ∀ a, impulse a → resists a → trial a)
    (consent : ∀ a, fault a → ¬ resists a) :
    (trial occasion ∧ ¬ fault occasion) ∧ ¬ (∀ a, impulse a → fault a) := by
  have n := fun f => consent occasion f caseFacts.2
  exact ⟨⟨matter _ caseFacts.1 caseFacts.2,n⟩,fun all => n (all _ caseFacts.1)⟩

/-- I-II.80.3, s. c.. The exhortation in 1 Peter 5:8–9 argues against a necessity of defeat through an explicit premise that a divine exhortation is not vain. -/
theorem peters_admonition_to_resist_the_roaring_adversary_is_not_futile_if_compliance_is_possible
    {P : Type}
    (hearer : P)
    (exhorted futile necessaryDefeat : P → Prop)
    (peter : exhorted hearer)
    (divineAddress : ∀ p, exhorted p → ¬ futile p)
    (impossibility : ∀ p, exhorted p → necessaryDefeat p → futile p) :
    ¬ necessaryDefeat hearer ∧ ¬ (∀ p, exhorted p → necessaryDefeat p) := by
  have n := fun h => divineAddress _ peter (impossibility _ peter h)
  exact ⟨n,fun all => n (all _ peter)⟩

/-- I-II.80.3, co.. Where rational use is entirely impeded the agent cannot be charged with the act as a voluntary fault. Where reason retains its freedom resistance remains possible. The conclusion concerns imputability. -/
theorem the_capacity_to_enforce_an_outward_deed_of_a_wrong_kind_does_not_imply_the_power_to_necessitate_an_imputable_sin
    {A : Type}
    (forced : A)
    (disabled free imputable canResist necessaryWrong enforcedDeed : A → Prop)
    (outward : enforcedDeed forced)
    (division : disabled forced ∨ free forced)
    (eclipse : ∀ a, disabled a → ¬ imputable a)
    (reason : ∀ a, free a → canResist a)
    (resistance : ∀ a, canResist a → ¬ necessaryWrong a) :
    (enforcedDeed forced ∧ ¬ (imputable forced ∧ necessaryWrong forced)) ∧ ¬ (∀ a, enforcedDeed a → imputable a ∧ necessaryWrong a) := by
  have c : disabled forced ∨ canResist forced := division.imp_right (reason _)
  have n := Aquinas.MoralTemptation.coercion_cannot_make_an_imputable_fault_necessary disabled canResist imputable necessaryWrong forced c eclipse resistance
  exact ⟨⟨outward,n⟩,fun all => n (all _ outward)⟩

end Aquinas.ResistingTheProposalAndTheAuthorityCollectedByAugustine
