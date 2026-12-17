import Scholasticism.Aquinas.TheImpairedStateAndTheAntecedentKnowledgeThatChangesAttributionDisputed
import Scholasticism.Aquinas.DurationSeverityAndThePrivationOfAnInfiniteGood
import Scholasticism.Aquinas.ReasoningFromPrinciplesAndTestingConclusionsByReturnToThem
import Scholasticism.Aquinas.AdditionSubtractionAndDeliberateChoice

namespace Aquinas.RepairLiabilityAndTheObjectOfDeliberation

/-- I-II.88.1, co.. The true conclusion can be checked by a learner who retains its principle. A second learner who has lost access to the principle cannot make the correction by that particular route. -/
theorem a_valid_derivation_can_correct_a_learners_lack_of_assent_when_the_available_principle_is_preserved
    {E P : Type}
    (principle conclusion : E)
    (retains lacks : P)
    (step : E → E → Prop)
    (trueOf : E → Prop)
    (accepts : P → E → Prop)
    (canCorrectFrom : P → E → E → Prop)
    (chain : Aquinas.Prima.ReasoningChain79 step principle conclusion)
    (trueFirst : trueOf principle)
    (valid : ∀ x y, step x y → trueOf x → trueOf y)
    (mistaken : ¬ accepts retains conclusion)
    (footing : accepts retains principle)
    (loss : ¬ accepts lacks principle)
    (test : ∀ p, accepts p principle → trueOf conclusion → canCorrectFrom p principle conclusion)
    (useOfPrinciple : ∀ p x y, canCorrectFrom p x y → accepts p x) :
    (trueOf conclusion ∧ ¬ accepts retains conclusion ∧ canCorrectFrom retains principle conclusion) ∧ ¬ canCorrectFrom lacks principle conclusion := by
  have truth := Aquinas.Prima.a_sequence_of_valid_steps_from_an_understood_principle_preserves_truth_at_the_conclusion E principle conclusion step trueOf chain trueFirst valid
  exact ⟨⟨truth,mistaken,test _ footing truth⟩,fun h => loss (useOfPrinciple _ _ _ h)⟩

/-- I-II.88.1, ad 1. Aquinas compares ordered predication with the naming of substance and accident. The full description uses an explicit command or prohibition; the lesser case still misses the rational measure intended. -/
theorem an_analogical_name_can_include_the_intended_measure_missed_by_a_lesser_fault_without_contravening_an_express_prohibition_or_omitting_a_due_act
    {A : Type}
    (grave lesser : A)
    (forbidden omitsDue missesMeasure namedFault : A → Prop)
    (violation : forbidden grave ∨ omitsDue grave)
    (fullCase : ∀ a, forbidden a ∨ omitsDue a → namedFault a)
    (lighter : ¬ forbidden lesser ∧ ¬ omitsDue lesser ∧ missesMeasure lesser)
    (byOrder : ∀ a, missesMeasure a → namedFault a) :
    (namedFault grave ∧ namedFault lesser) ∧ ¬ (∀ a, namedFault a → forbidden a ∨ omitsDue a) := by
  have l := byOrder _ lighter.2.2
  exact ⟨⟨fullCase _ violation,l⟩,fun h => (h _ l).elim lighter.1 lighter.2.1⟩

/-- I-II.88.2, co.. The parallel Scriptum II.24 q.3 a.6 ad 7 spells out the Summa’s distinction of venial by outcome. The temporal debt after remission is compatible with the original act having had a grave object. -/
theorem the_temporal_liability_remaining_after_confession_does_not_change_the_kind_of_the_grave_act_whose_guilt_was_remitted
    {A : Type}
    (act : A)
    (graveObject lightObject forgiven temporalDebt lighterByResult : A → Prop)
    (objectOfAct : graveObject act)
    (opposition : ∀ a, graveObject a → ¬ lightObject a)
    (confession : forgiven act)
    (debt : temporalDebt act)
    (outcome : ∀ a, forgiven a → temporalDebt a → lighterByResult a) :
    (lighterByResult act ∧ ¬ lightObject act) ∧ ¬ (∀ a, lighterByResult a → lightObject a) := by
  have r := outcome _ confession debt
  have n := opposition _ objectOfAct
  exact ⟨⟨r,n⟩,fun h => n (h _ r)⟩

/-- I-II.88.2, co.. The classification by object has two axes of opposition to charity. An idle use of words can lack the proper measure while opposing neither love of God nor love of neighbor in the object itself. -/
theorem opposition_to_love_of_god_or_neighbor_and_failure_of_due_measure_without_either_opposition_distinguish_two_classes_of_objects
    {A : Type}
    (falseOath injury idleSpeech : A)
    (againstGod againstNeighbor lacksMeasure graveObject lesserObject : A → Prop)
    (objects : againstGod falseOath ∧ againstNeighbor injury)
    (rule : ∀ a, againstGod a ∨ againstNeighbor a → graveObject a)
    (speech : lacksMeasure idleSpeech ∧ ¬ againstGod idleSpeech ∧ ¬ againstNeighbor idleSpeech)
    (lesser : ∀ a, lacksMeasure a → ¬ againstGod a → ¬ againstNeighbor a → lesserObject a)
    (distinction : ∀ a, lesserObject a → ¬ graveObject a) :
    (graveObject falseOath ∧ graveObject injury) ∧ (lesserObject idleSpeech ∧ ¬ graveObject idleSpeech) := by
  have l := lesser _ speech.1 speech.2.1 speech.2.2
  exact ⟨⟨rule _ (Or.inl objects.1),rule _ (Or.inr objects.2)⟩,l,distinction _ l⟩

/-- I-II.88.3, co.. Aquinas distinguishes a habit whose exercise becomes a person’s aim from practice which erodes submission to due order. One route concerns a new governing end in choosing the originally light object; the other opens the way to choosing a different kind of object. -/
theorem the_end_acquired_through_repeated_small_choices_and_the_restraint_lost_by_repeating_them_are_distinct_steps
    {P A : Type}
    (first second : P)
    (small serious : A)
    (grows losesRestraint mayDisregard : P → Prop)
    (maySetAsEnd mayChoose : P → A → Prop)
    (objectDifference : small ≠ serious)
    (progress : grows first)
    (habit : ∀ p, grows p → maySetAsEnd p small)
    (decline : losesRestraint second)
    (obstruction : ∀ p, losesRestraint p → mayDisregard p)
    (occasion : ∀ p, mayDisregard p → mayChoose p serious) :
    (maySetAsEnd first small ∧ small ≠ serious) ∧ (mayDisregard second ∧ mayChoose second serious) := by
  have d := obstruction _ decline
  exact ⟨⟨habit _ progress,objectDifference⟩,d,occasion _ d⟩

/-- I-II.88.4, co.. Aquinas cites Chrysostom for the loss of glory and distinguishes the remorse of conscience from the question he leaves qualified concerning the fire. The loss of an infinite good gives no universal rule about unbounded positive pain. -/
theorem loss_of_the_divine_good_and_a_finite_positive_penalty_do_not_settle_whether_the_fire_is_incommensurable
    {A : Type}
    (grave : A)
    (turnsFromGod seeksFinite losesInfinite finitePositive unboundedPositive sensibleFire : A → Prop)
    (aspects : turnsFromGod grave ∧ seeksFinite grave)
    (lossRule : ∀ a, turnsFromGod a → losesInfinite a)
    (measure : ∀ a, seeksFinite a → finitePositive a)
    (bounded : ∀ a, finitePositive a → ¬ unboundedPositive a)
    (fire : sensibleFire grave) :
    (losesInfinite grave ∧ sensibleFire grave ∧ ¬ unboundedPositive grave) ∧ ¬ (∀ a, losesInfinite a → unboundedPositive a) := by
  have h := Aquinas.DurationSeverityAndThePrivationOfAnInfiniteGood.a_loss_measured_by_the_good_forgone_and_a_positive_penalty_measured_by_the_finite_choice_can_coexist grave turnsFromGod seeksFinite losesInfinite finitePositive unboundedPositive aspects lossRule measure bounded
  exact ⟨⟨h.1.1,fire,bounded _ h.1.2⟩,h.2⟩

/-- I-II.88.4, co.. In Homily 23 on Matthew the burned tree occasioned a comparison between positive suffering and expulsion from the kingdom. One person undergoes both, while loss of communion receives greater weight. -/
theorem being_cast_into_fire_and_losing_the_kingdom_can_be_distinguished_even_in_one_judgment_in_chrysostoms_homily
    {P E : Type}
    (condemned : P)
    (loss flame : E)
    (suffers : P → E → Prop)
    (worse : E → E → Prop)
    (judgmentOnPerson : suffers condemned flame)
    (expulsion : ∀ p, suffers p flame → suffers p loss)
    (homily : worse loss flame)
    (strictOrder : ∀ e, ¬ worse e e) :
    (suffers condemned loss ∧ suffers condemned flame) ∧ loss ≠ flame := by
  refine ⟨⟨expulsion _ judgmentOnPerson,judgmentOnPerson⟩,?_⟩
  intro h
  subst flame
  exact strictOrder _ homily

/-- I-II.88.5, ad 1. Aquinas distinguishes excessive drinking from knowingly rendering oneself incapable of using reason. Recurrence matters insofar as it supplies evidence that a person now knows the effect and still accepts it. -/
theorem unforeseen_impairment_and_informed_persistence_distinguish_the_effect_of_excess_from_the_attribution_of_choosing_it
    {P : Type}
    (unaware experienced : P)
    (excess repeated foreknows continues knowinglyAccepts : P → Prop)
    (firstCase : excess unaware ∧ ¬ foreknows unaware)
    (knowledgeNeeded : ∀ p, knowinglyAccepts p → foreknows p)
    (experience : repeated experienced)
    (evidential : ∀ p, repeated p → foreknows p)
    (choice : continues experienced)
    (inference : ∀ p, foreknows p → continues p → knowinglyAccepts p) :
    (excess unaware ∧ ¬ knowinglyAccepts unaware) ∧ knowinglyAccepts experienced ∧ ¬ (∀ p, excess p → knowinglyAccepts p) := by
  have k := Aquinas.TheImpairedStateAndTheAntecedentKnowledgeThatChangesAttributionDisputed.repeated_experience_bears_on_aquinass_judgment_through_the_knowledge_it_is_assumed_to_supply repeated foreknows continues knowinglyAccepts experienced experience evidential choice inference
  have n := fun h => firstCase.2 (knowledgeNeeded _ h)
  exact ⟨⟨firstCase.1,n⟩,k,fun h => n (h _ firstCase.1)⟩

/-- I-II.88.5, ad 1. Aquinas grants that duration alone leaves a light object light, while an added disorder such as grave scandal can change the judgment. The two cases isolate the new condition. -/
theorem prolonged_light_anger_without_an_added_disorder_and_prolonged_anger_that_produces_grave_scandal_have_different_grounds
    {A : Type}
    (privateAct scandalousAct : A)
    (lasts lightObject graveScandal otherGrave grave : A → Prop)
    (time : lasts privateAct ∧ lasts scandalousAct)
    (kind : lightObject privateAct ∧ lightObject scandalousAct)
    (difference : ¬ graveScandal privateAct ∧ graveScandal scandalousAct)
    (exclusion : ¬ otherGrave privateAct)
    (rule : ∀ a, lightObject a → (grave a ↔ graveScandal a ∨ otherGrave a)) :
    (lasts privateAct ∧ ¬ grave privateAct) ∧ (lasts scandalousAct ∧ grave scandalousAct) ∧ ¬ (∀ a, lasts a → grave a) := by
  have n := fun h => ((rule _ kind.1).mp h).elim difference.1 exclusion
  have g := (rule _ kind.2).mpr (Or.inl difference.2)
  exact ⟨⟨time.1,n⟩,⟨time.2,g⟩,fun h => n (h _ time.1)⟩

/-- I-II.88.6, co.. Aquinas reverses the order of his examples. A grave intended end gives gravity to a light object; a light intended end can add a fault to an already grave choice. The latter leaves its earlier ground of gravity intact. -/
theorem reversing_the_roles_of_idle_speech_and_a_grave_act_changes_which_wrong_the_further_intention_adds
    {A : Type}
    (utterance act : A)
    (lightObject graveObject graveEnd lesserEnd grave addedFault : A → Prop)
    (firstCase : lightObject utterance ∧ graveEnd utterance)
    (secondCase : graveObject act ∧ lesserEnd act)
    (endEffect : ∀ a, graveEnd a → grave a)
    (objectEffect : ∀ a, graveObject a → grave a)
    (addition : ∀ a, lesserEnd a → addedFault a)
    (noOverlap : ∀ a, lightObject a → ¬ graveObject a) :
    (lightObject utterance ∧ grave utterance) ∧ (grave act ∧ addedFault act) ∧ utterance ≠ act := by
  refine ⟨⟨firstCase.1,endEffect _ firstCase.2⟩,⟨objectEffect _ secondCase.1,addition _ secondCase.2⟩,?_⟩
  intro e
  exact noOverlap _ firstCase.1 (e ▸ secondCase.1)

/-- I-II.88.4, co.. The reply qualifies its comparison upon moving from the worm of conscience to the fire. Two assignments agree on the order of remorse while they differ on whether a second measure distinguishes the same cases. -/
theorem a_strict_comparison_of_remorse_leaves_open_a_tie_or_an_inequality_on_a_second_measure_of_pain
    {A : Type}
    (grave light : A)
    (remorse : A → Nat)
    (order : remorse light < remorse grave) :
    (∃ measure : A → Nat, measure light = measure grave) ∧ (∃ measure : A → Nat, measure light < measure grave) := ⟨⟨fun _ => 0,rfl⟩,⟨remorse,order⟩⟩

/-- I-II.88.6, ad 3. Against Lying 7.18 contrasts feeding someone out of vanity with the scheme of stealing in order to give. The first can acquire a specific fault from the end. The second retains its intrinsic wrong despite the further intention. -/
theorem augustines_examples_of_alms_for_display_and_theft_for_alms_test_opposite_directions_of_the_relation_between_end_and_means
    {A : Type}
    (gift taking : A)
    (alms display disorder accessory theft mercifulAim justified : A → Prop)
    (giving : alms gift)
    (vanity : display gift)
    (mark : ∀ a, display a → disorder a)
    (limit : ∀ a, accessory a → ¬ disorder a)
    (takingCase : theft taking ∧ mercifulAim taking)
    (wrong : ∀ a, theft a → ¬ justified a) :
    ((alms gift ∧ disorder gift) ∧ ¬ accessory gift) ∧ (mercifulAim taking ∧ ¬ justified taking) ∧ ¬ (∀ a, mercifulAim a → justified a) := by
  have g := Aquinas.TheCircumstanceThatSuppliesANewMoralObject.a_purpose_can_vitiate_a_materially_good_deed_by_supplying_a_specific_disorder_of_its_own gift alms display disorder accessory giving vanity mark limit
  have n := wrong _ takingCase.1
  exact ⟨g,⟨takingCase.2,n⟩,fun h => n (h _ takingCase.2)⟩

end Aquinas.RepairLiabilityAndTheObjectOfDeliberation
