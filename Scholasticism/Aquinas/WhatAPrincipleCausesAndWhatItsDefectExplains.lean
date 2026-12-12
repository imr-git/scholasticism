import Scholasticism.Aquinas.DefectsOfIntegrityAndDefectsInVoluntaryAction
import Scholasticism.Lombard.ObjectMotiveAndVoluntarinessArguments
import Scholasticism.Aquinas.TheFourCausesAndTheMiddleFaultInGregory

namespace Aquinas.WhatAPrincipleCausesAndWhatItsDefectExplains

/-- I-II.75.1, arg. 3. Lombard II.40 interprets the tree of the will and the fruit of its work. Aquinas explicitly distinguishes the proximate tree from the sun or soil common to the growth of trees with both sorts of fruit. Opposite fruits of Paul’s earlier and later acts do not require two underlying natures. -/
theorem the_tree_in_the_gospel_can_be_the_proximate_source_of_the_fruit_while_its_nature_is_common_to_opposed_acts_of_will
    {T N A : Type}
    (early late : T)
    (persecuting preaching : A)
    (natureAt : T → N)
    (goodWill : T → Prop)
    (issued : A → T → Prop)
    (goodFruit : A → Prop)
    (supports : N → A → Prop)
    (nature : natureAt early = natureAt late)
    (change : ¬ goodWill early ∧ goodWill late)
    (fruits : issued persecuting early ∧ issued preaching late)
    (goodTree : ∀ w t, issued w t → goodWill t → goodFruit w)
    (badTree : ∀ w t, issued w t → ¬ goodWill t → ¬ goodFruit w)
    (subject : ∀ a t, issued a t → supports (natureAt t) a) :
    (supports (natureAt early) persecuting ∧ supports (natureAt early) preaching) ∧ (¬ goodFruit persecuting ∧ goodFruit preaching) ∧ ¬ (∃ classify : N → Prop, ∀ t, goodWill t ↔ classify (natureAt t)) := by
  have h := Lombard.the_gospel_tree_can_change_with_the_will_while_the_nature_bearing_both_acts_remains_the_same early late persecuting preaching natureAt goodWill issued goodFruit nature change fruits goodTree badTree
  exact ⟨⟨subject _ _ fruits.1,nature.symm ▸ subject _ _ fruits.2⟩,h⟩

/-- I-II.75.1, ad 2. Metaphysics VI.3 traces a contingent occurrence back through a journey, thirst, and seasoned food. The food can give a determinate reason for the thirst even where the further occasion does not coincide with going out. Treating every link as sufficient would make the entire sequence inevitable. -/
theorem the_spiced_meal_can_explain_thirst_in_both_cases_without_making_the_whole_accidental_sequence_necessary
    {C : Type}
    (meeting apart : C)
    (eats thirsts goes coincides outcome : C → Prop)
    (meals : eats meeting ∧ eats apart)
    (physiology : ∀ c, eats c → thirsts c)
    (travel : ∀ c, thirsts c → goes c)
    (difference : coincides meeting ∧ ¬ coincides apart)
    (event : ∀ c, goes c → (outcome c ↔ coincides c)) :
    (thirsts meeting ∧ thirsts apart ∧ goes meeting ∧ goes apart) ∧ (outcome meeting ∧ ¬ outcome apart) ∧ ¬ (∀ c, eats c → outcome c) := by
  have a := physiology _ meals.1
  have b := physiology _ meals.2
  have x := travel _ a
  have y := travel _ b
  have n := fun h => difference.2 ((event _ y).1 h)
  exact ⟨⟨a,b,x,y⟩,⟨(event _ x).2 difference.1,n⟩,fun all => n (all _ meals.2)⟩

/-- I-II.75.1, s. c.. The Latin universal affirmative is stronger in scope than the Hebrew exclusion of the dust as trouble’s source. Two assignments of causes can both satisfy this negative claim while differing on whether every earthly occurrence has some cause. Neither assignment is a historical assertion of causeless events. -/
theorem excluding_the_soil_as_the_source_of_trouble_is_compatible_with_either_answer_about_a_cause_for_every_earthly_event
    {E C : Type}
    (trouble other : E)
    (soil occasion : C)
    (occurs : E → Prop)
    (limited universal : E → C → Prop)
    (instances : occurs trouble ∧ occurs other)
    (restrictions : ¬ limited trouble soil ∧ ¬ universal trouble soil)
    (first : limited trouble occasion ∧ (∀ c, ¬ limited other c))
    (second : ∀ e, occurs e → universal e occasion) :
    (¬ limited trouble soil ∧ ¬ universal trouble soil) ∧ ¬ (∀ e, occurs e → ∃ c, limited e c) ∧ (∀ e, occurs e → ∃ c, universal e c) ∧ trouble ≠ other := by
  refine ⟨restrictions,?_,fun e h => ⟨occasion,second _ h⟩,fun eq => first.2 _ (eq ▸ first.1)⟩
  intro all
  obtain ⟨c,h⟩ := all _ instances.2
  exact first.2 _ h

/-- I-II.75.2, s. c.. Augustine On Free Choice III.17 distinguishes a will which is already the will being sought from a proposed antecedent that is no will and cannot be imputable as sin without voluntariness. Looking for what explains a will cannot by itself establish a culpable predecessor for every will. -/
theorem a_further_explanation_of_the_will_either_contains_a_volition_or_fails_to_supply_the_prior_sin_demanded_by_the_regress
    {C : Type}
    (first alternative : C)
    (willing fault explains : C → Prop)
    (choice : willing first ∧ fault first)
    (proposal : explains alternative)
    (alternatives : ¬ willing alternative)
    (voluntary : ∀ c, fault c → willing c) :
    (explains alternative ∧ ¬ fault alternative) ∧ first ≠ alternative ∧ ¬ (∀ c, explains c → fault c) ∧ (∀ c, explains c → fault c → willing c) := by
  have n := fun f => alternatives (voluntary _ f)
  exact ⟨⟨proposal,n⟩,fun eq => alternatives (eq ▸ choice.1),fun all => n (all _ proposal),fun c _ f => voluntary c f⟩

/-- I-II.75.2, arg. 3. John Damascene distinguishes the originally good creation and office of an angel from the free turning he attributes to the devil. The later evil therefore gives no warrant to make evil an essential property already present in the creature at its origin. -/
theorem the_same_creaturely_nature_can_be_created_good_and_subject_to_a_later_deviation_under_a_free_choice
    {T N : Type}
    (origin departure : T)
    (natureAt : T → N)
    (createdGood : N → Prop)
    (deviates remainsProper : T → Prop)
    (continuity : natureAt origin = natureAt departure)
    (first : createdGood (natureAt origin) ∧ remainsProper origin)
    (later : deviates departure)
    (change : ∀ t, deviates t → ¬ remainsProper t) :
    (createdGood (natureAt departure) ∧ deviates departure) ∧ origin ≠ departure ∧ ¬ (∃ essential : N → Prop, ∀ t, deviates t ↔ essential (natureAt t)) := by
  have n := fun h => change _ h first.2
  refine ⟨⟨continuity ▸ first.1,later⟩,fun eq => n (eq.symm ▸ later),?_⟩
  rintro ⟨essential,law⟩
  exact n ((law _).2 (continuity.symm ▸ (law _).1 later))

/-- I-II.75.3, s. c.. Numbers 31:16 names Balaam’s counsel and an inducement directed toward Israel. The citation in the Summa retains the inducement while omitting the phrase identifying the counselor. The full verse and its excerpt suffice for distinct attributions. Neither licenses finding the same act of consent in each causal role. -/
theorem the_reference_to_balaams_counsel_in_numbers_adds_an_earlier_agent_to_the_inducement_without_replacing_israels_own_breach
    {P : Type}
    (adviser intermediary people : P)
    (advises induces : P → P → Prop)
    (transgresses : P → Prop)
    (advice externalBreach : Prop)
    (full : advises adviser intermediary)
    (excerpt : induces intermediary people ∧ transgresses people)
    (reading : (∀ a b, advises a b → advice) ∧ (∀ a b, induces a b → transgresses b → externalBreach))
    (roles : intermediary ≠ people) :
    (advice ∧ externalBreach) ∧ (∃ a b, advises a b ∧ induces b people) ∧ (∃ a, a ≠ people ∧ induces a people ∧ transgresses people) := by
  exact ⟨⟨reading.1 _ _ full,reading.2 _ _ excerpt.1 excerpt.2⟩,⟨adviser,intermediary,full,excerpt.1⟩,intermediary,roles,excerpt⟩

/-- I-II.75.3, ad 1. The Prima’s analysis distinguishes the inciter’s fault from a hearer’s assent. Aquinas here uses the insufficiency of the exterior inducement to preserve the alternative of resisting. A second hearer’s consent can complete a fault without showing that consent followed from the mere outward proposal. -/
theorem culpable_incitement_and_a_voluntary_refusal_can_coexist_even_if_another_hearer_assents_to_the_same_proposal
    {P : Type}
    (tempter resistant yielding : P)
    (incites suggested consents guiltyOfAssent guiltyOfIncitement : P → Prop)
    (actors : incites tempter ∧ suggested resistant)
    (fault : ∀ p, incites p → guiltyOfIncitement p)
    (refusal : ¬ consents resistant)
    (assentRule : ∀ p, guiltyOfAssent p → consents p)
    (second : suggested yielding ∧ consents yielding)
    (character : ∀ p, suggested p → consents p → guiltyOfAssent p) :
    guiltyOfIncitement tempter ∧ (suggested resistant ∧ ¬ guiltyOfAssent resistant) ∧ (suggested yielding ∧ guiltyOfAssent yielding) ∧ resistant ≠ yielding := by
  have h := Aquinas.Prima.incitement_as_the_tempters_fault_does_not_transfer_that_fault_to_a_hearer_who_resists P tempter resistant incites suggested consents guiltyOfAssent guiltyOfIncitement actors fault refusal assentRule
  exact ⟨h.1.1,⟨actors.2,h.1.2⟩,⟨second.1,character _ second.1 second.2⟩,fun eq => refusal (eq.symm ▸ second.2)⟩

/-- I-II.75.4, s. c.. Lombard II.36 and Gregory on Ezekiel distinguish how theft follows coveting and prompts a further perjury. Putting the further act later in time makes it an impossible efficient predecessor of the theft even when its aim refers to it. -/
theorem gregorys_sequence_supplies_two_forward_relations_and_a_penal_middle_term_without_a_return_cause_from_the_last_to_the_middle
    {F : Type}
    (desire theft oath : F)
    (time : F → Nat)
    (leads penaltyOf refersBack : F → F → Prop)
    (chain : leads desire theft ∧ leads theft oath)
    (sequence : ∀ x y, leads x y → time x < time y)
    (penalty : ∀ x y, leads x y → penaltyOf y x)
    (laterAim : refersBack oath theft) :
    (leads desire theft ∧ penaltyOf theft desire ∧ leads theft oath) ∧ (refersBack oath theft ∧ ¬ leads oath theft) ∧ time desire < time oath := by
  have h := Lombard.the_middle_fault_in_gregorys_example_answers_different_questions_about_its_antecedent_and_its_concealment desire theft oath time leads penaltyOf refersBack chain sequence penalty laterAim
  exact ⟨⟨chain.1,h.1.1⟩,⟨h.1.2.1,h.2.2⟩,Nat.lt_trans (sequence _ _ chain.1) (sequence _ _ chain.2)⟩

/-- I-II.75.2, ad 2. The printed Latin says the fault itself. The apparatus reports first for the codices. For an instance which is the first fault, both readings permit distinguishing the prior movement from the subsequent one and exclude making either direction into self-causation. -/
theorem a_movement_before_the_first_fault_and_a_later_consequence_are_distinct_from_the_fault_in_both_readings_of_the_leonine_pronoun
    {E : Type}
    (inclination first consequent : E)
    (time : E → Nat)
    (fault : E → Prop)
    (before : time inclination < time first)
    (after : time first < time consequent)
    (initialFault : fault first)
    (initial : ∀ e, fault e → ¬ (time e < time first)) :
    (¬ fault inclination ∧ fault first) ∧ inclination ≠ first ∧ first ≠ consequent ∧ inclination ≠ consequent := by
  have ni := fun h => initial _ h before
  exact ⟨⟨ni,initialFault⟩,fun eq => ni (eq.symm ▸ initialFault),fun eq => (Nat.lt_irrefl _) (eq ▸ after),fun eq => (Nat.lt_irrefl _) (eq ▸ Nat.lt_trans before after)⟩

/-- I-II.75.4, s. c.. The alternative printed under beta echoes Gregory Moralia XXV.9 on a fault drawing a person on by its weight. Gregory distinguishes time allowed for repentance from the culprit’s own later misuse. Lombard II.36 transmits the comparison. The sequence preserves both the occasion given and the distinct agent of the later act. -/
theorem the_grant_of_time_for_repentance_can_precede_further_fault_without_making_the_grantor_the_agent_of_the_later_fault
    {P E : Type}
    (giver recipient : P)
    (interval abuse : E)
    (gives performs : P → E → Prop)
    (uses : P → E → E → Prop)
    (aimOf : E → E → Prop)
    (amendment : E)
    (grant : gives giver interval)
    (misuse : uses recipient interval abuse)
    (agency : ∀ p t x, uses p t x → performs p x)
    (permission : ¬ performs giver abuse)
    (endGiven : aimOf interval amendment)
    (distinction : ¬ aimOf interval abuse) :
    (aimOf interval amendment ∧ amendment ≠ abuse) ∧ (performs recipient abuse ∧ ¬ performs giver abuse ∧ giver ≠ recipient) ∧ ¬ (∀ p q t x, gives p t → uses q t x → performs p x) := by
  have h := Lombard.time_granted_for_repentance_can_be_used_to_accumulate_faults_without_making_the_giver_the_agent_of_their_misuse giver recipient interval abuse gives performs uses grant misuse agency permission
  exact ⟨⟨endGiven,fun eq => distinction (eq ▸ endGiven)⟩,⟨h.1.1,permission,h.1.2⟩,h.2.2⟩

/-- I-II.75.4, arg. 2. Meteorology IV.3 identifies the maturity of the fruit by its seed’s capacity to bring a similar plant to completion. This criterion of natural perfection explains a productive power. A rule transferring natural efficacy to rectitude of an action would require an additional premise. -/
theorem the_perfection_of_a_ripe_seed_is_relative_to_producing_a_similar_plant_and_does_not_give_a_test_for_the_rectitude_of_a_choice
    {E : Type}
    (seed deed : E)
    (naturallyComplete effective morallyRight morallyDefective : E → Prop)
    (ripening : naturallyComplete seed)
    (capacity : ∀ e, naturallyComplete e → effective e)
    (choice : naturallyComplete deed ∧ morallyDefective deed)
    (defect : ∀ e, morallyDefective e → ¬ morallyRight e) :
    effective seed ∧ (effective deed ∧ ¬ morallyRight deed) ∧ ¬ (∀ e, effective e → morallyRight e) := by
  have n := defect _ choice.2
  have e := capacity _ choice.1
  exact ⟨capacity _ ripening,⟨e,n⟩,fun all => n (all _ e)⟩

end Aquinas.WhatAPrincipleCausesAndWhatItsDefectExplains
