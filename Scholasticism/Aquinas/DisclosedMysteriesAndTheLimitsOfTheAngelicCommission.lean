import Scholasticism.Lombard.FaithInTheMediatorAndHopeArguments
import Scholasticism.Aquinas.PredestinationAssentAndTheAngelicMessenger
import Scholasticism.Aquinas.SignsOfThoughtAndTheUseOfAnIntellectualHabit

namespace Aquinas.Prima

/-- ST I. 57.5, arg. 1 The incarnation and the scope of the first argument. -/
theorem knowing_the_highest_mystery_does_not_by_rank_alone_entail_knowing_every_lesser_particular
    (Kind : Type)
    (incarnation circumstance : Kind)
    (revealed known mystery : Kind → Prop)
    (rank : Kind → Nat)
    (source : revealed incarnation ∧ mystery incarnation)
    (reception : ∀ m, revealed m → known m)
    (lesser : rank circumstance < rank incarnation)
    (detail : mystery circumstance ∧ ¬ known circumstance)
    : (∃ m, mystery m ∧ known m) ∧ ¬ (∀ x y, known x → rank y < rank x → known y) := by
  have k := reception _ source.1
  exact ⟨⟨_,source.2,k⟩,fun all => detail.2 (all _ _ k lesser)⟩

/-- ST I. 57.5, arg. 1 Augustine on the mystery seen by angels. -/
theorem augustines_distinction_between_a_mystery_disclosed_in_god_and_its_later_execution_avoids_dating_both_forms_of_knowledge_to_the_same_stage
    (Kind : Type)
    (first later : Kind)
    (knownInPlan publiclyEnacted recognizedInEvent : Kind → Prop)
    (disclosure : knownInPlan first ∧ ¬ publiclyEnacted first)
    (realization : publiclyEnacted later ∧ recognizedInEvent later)
    (historical : ∀ t, recognizedInEvent t → publiclyEnacted t)
    : (knownInPlan first ∧ ¬ recognizedInEvent first) ∧ recognizedInEvent later ∧ first ≠ later := by
  exact ⟨⟨disclosure.1,fun h => disclosure.2 (historical _ h)⟩,realization.2,fun e => disclosure.2 (e.symm ▸ realization.1)⟩

/-- ST I. 57.5, arg. 2 Seeing wisdom and knowing its contents. -/
theorem the_inclusion_of_every_mystery_in_divine_wisdom_implies_the_viewers_knowledge_only_if_vision_transfers_to_every_content
    (Kind : Type)
    (mystery inWisdom known : Kind → Prop)
    (seesWisdom : Prop)
    (vision : seesWisdom)
    (containsAll : ∀ m, mystery m → inWisdom m)
    : ((∀ m, seesWisdom → inWisdom m → known m) → (∀ m, mystery m → known m)) ∧ ((∃ m, mystery m ∧ ¬ known m) → ¬ (∀ m, seesWisdom → inWisdom m → known m)) := by
  have transfer := fun (full : ∀ m, seesWisdom → inWisdom m → known m) m h => full m vision (containsAll m h)
  refine ⟨transfer,?_⟩
  rintro ⟨m,k,n⟩ all
  exact n (transfer all m k)

/-- ST I. 57.5, arg. 3 The prophetic messenger. -/
theorem a_mystery_taught_through_an_angel_is_known_to_its_teacher_without_every_divine_design_having_to_be_taught
    (Kind : Type)
    (delivered other : Kind)
    (prophetReceives angelTeaches angelKnows : Kind → Prop)
    (testimony : prophetReceives delivered)
    (mediation : ∀ p, prophetReceives p → angelTeaches p)
    (instruction : ∀ p, angelTeaches p → angelKnows p)
    (limit : ¬ angelTeaches other)
    : angelKnows delivered ∧ delivered ≠ other ∧ ¬ (∀ p, prophetReceives p) := by
  have t := mediation _ testimony
  exact ⟨instruction _ t,fun e => limit (e ▸ t),fun all => limit (mediation _ (all _))⟩

/-- ST I. 57.5, s. c. Who comes from Edom?. -/
theorem a_learner_in_dionysiuss_reading_of_isaiah_refutes_universal_prior_knowledge_of_gracious_acts
    (Person Kind : Type)
    (learner : Person)
    (detail general : Kind)
    (knownBefore taughtNow knowsAfter : Person → Kind → Prop)
    (scriptureRead : taughtNow learner detail)
    (newLearning : ∀ a m, taughtNow a m → ¬ knownBefore a m ∧ knowsAfter a m)
    (earlier : knownBefore learner general)
    : (¬ knownBefore learner detail ∧ knowsAfter learner detail) ∧ detail ≠ general ∧ ¬ (∀ a m, knownBefore a m) := by
  have k := newLearning _ _ scriptureRead
  exact ⟨k,fun e => k.1 (e.symm ▸ earlier),fun all => k.1 (all _ _)⟩

/-- ST I. 57.5, co. Free purpose and gratuitous communication. -/
theorem an_unrevealed_choice_of_a_rational_creature_and_a_disclosed_free_divine_purpose_have_different_grounds_of_access
    (Person Kind : Type)
    (angel : Person)
    (thought mystery : Kind)
    (readNaturally signs direct : Kind → Prop)
    (natural disclosed graced : Person → Kind → Prop)
    (ways : ∀ x, readNaturally x → signs x ∨ direct x)
    (reservedAccess : ∀ x, ¬ direct x)
    (concealed : ¬ signs thought)
    (freePurpose : ¬ natural angel mystery)
    (gift : disclosed angel mystery)
    (communicates : ∀ a x, disclosed a x → graced a x)
    : ¬ readNaturally thought ∧ graced angel mystery ∧ ¬ natural angel mystery := by
  have n := signs_of_thought_and_unmanifested_free_thought Kind readNaturally signs direct ways reservedAccess thought concealed
  have k := graced_disclosure_of_hidden_mysteries Person Kind angel mystery natural disclosed graced freePurpose gift communicates
  exact ⟨n,k⟩

/-- ST I. 57.5, co. Disclosure according to the work assigned. -/
theorem a_superior_can_pass_one_divine_teaching_to_another_intelligence_without_passing_everything_it_knows
    (Person Kind : Type)
    (higher lower : Person)
    (teaching other : Kind)
    (distinguishes : Person → Kind → Prop)
    (adapted receives : Kind → Person → Prop)
    (understands : Person → Kind → Prop)
    (content : distinguishes higher teaching)
    (adaptation : ∀ f, distinguishes higher f → adapted f lower)
    (offered : receives teaching lower)
    (learns : ∀ f x, adapted f x → receives f x → understands x f)
    (more : understands higher other ∧ ¬ understands lower other)
    : understands lower teaching ∧ teaching ≠ other ∧ ¬ (∀ m, understands higher m → understands lower m) := by
  have k := illumination_adapts_a_universal_truth_to_a_lesser_recipient Person Kind higher lower teaching distinguishes adapted receives understands content adaptation offered learns
  exact ⟨k,fun e => more.2 (e ▸ k),fun all => more.2 (all _ more.1)⟩

/-- ST I. 57.5, ad 1 A common end of ministry and particular conditions. -/
theorem an_angel_can_be_commissioned_to_announce_the_incarnation_without_knowing_every_particular_of_its_manner
    (Kind : Type)
    (event manner : Kind)
    (divine disclosed known announce : Kind → Prop)
    (message : disclosed event)
    (furtherDetail : ¬ disclosed manner)
    (truth : divine manner)
    (knowledge : ∀ p, known p ↔ disclosed p)
    (office : ∀ p, known p → announce p)
    : (known event ∧ announce event) ∧ ¬ known manner ∧ event ≠ manner := by
  have k := Aquinas.PredestinationAssentAndTheAngelicMessenger.the_announcer_can_know_what_will_occur_while_still_asking_how_the_mystery_is_accomplished divine disclosed known announce event manner message furtherDetail truth knowledge office
  exact ⟨⟨(knowledge _).mpr message,k.1.1⟩,k.1.2,fun e => furtherDetail (e ▸ message)⟩

/-- ST I. 57.5, ad 1 Which particular remains to be learned?. -/
theorem corneliuss_uncertainty_about_fulfilment_and_the_angels_later_instruction_both_preserve_earlier_knowledge_of_the_general_mystery
    (Person : Type)
    (cornelius angel : Person)
    (accepts knowsFulfilled instructed knowsDetail : Person → Prop)
    (prior : accepts cornelius)
    (uncertain : ¬ knowsFulfilled cornelius)
    (preaching : ∀ p, accepts p → ¬ knowsFulfilled p → instructed p)
    (angelic : accepts angel ∧ ¬ knowsDetail angel)
    : (instructed cornelius ∧ ¬ (∀ p, accepts p → knowsFulfilled p)) ∧ ¬ (∀ p, accepts p → knowsDetail p) := by
  have h := Lombard.cornelius_can_hold_the_incarnation_without_knowing_whether_it_is_already_past cornelius accepts knowsFulfilled instructed prior uncertain preaching
  exact ⟨h,fun all => angelic.2 (all _ angelic.1)⟩

/-- ST I. 57.5, ad 2 The missing step from vision to comprehension. -/
theorem a_vision_whose_finite_participation_precludes_comprehension_can_leave_a_possible_divine_effect_unseen
    (Person Kind : Type)
    (angel : Person)
    (created comprehends unlimited : Person → Prop)
    (possible : Kind → Prop)
    (seen : Person → Kind → Prop)
    (creature : created angel)
    (finite : ∀ x, created x → ¬ unlimited x)
    (full : ∀ x, comprehends x → unlimited x)
    (exhaustion : ∀ x, (∀ f, possible f → seen x f) → comprehends x)
    : ¬ comprehends angel ∧ (∃ f, possible f ∧ ¬ seen angel f) := by
  have n := vision_falls_short_of_comprehension Person created comprehends unlimited finite full
  exact ⟨n _ creature,all_possible_effects_would_comprehend_power Person Kind created comprehends possible seen exhaustion n _ creature⟩

/-- ST I. 57.5, ad 3 Increasing disclosure across generations. -/
theorem the_apostles_can_know_a_particular_of_the_same_salvation_that_the_earlier_prophets_announced_in_general
    (Kind : Type)
    (common detail : Kind)
    (early late : Kind → Prop)
    (plan : early common)
    (continuity : ∀ p, early p → late p)
    (advance : late detail ∧ ¬ early detail)
    : (early common ∧ late common) ∧ (∀ p, early p → late p) ∧ (∃ p, late p ∧ ¬ early p) ∧ common ≠ detail := by
  exact ⟨⟨plan,continuity _ plan⟩,continuity,⟨detail,advance⟩,fun e => advance.2 (e ▸ plan)⟩

end Aquinas.Prima
