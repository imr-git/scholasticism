import Scholasticism.Aquinas.ParticularGoodsDemonstrationAndAdherenceInTheVisionOfGod

namespace Aquinas.Prima

/-- ST I. 82.3, arg. 1 The end as first among causes. -/
theorem priority_as_a_final_cause_is_not_a_rule_ordering_every_power_by_the_dignity_of_its_formal_object
    (Kind : Type)
    (truth good : Kind)
    (desirable intelligible : Kind → Kind → Prop)
    (finality : desirable good truth)
    (account : intelligible truth good)
    (orderRule : ∀ x y, intelligible x y → ¬ intelligible y x)
    : (desirable good truth ∧ intelligible truth good) ∧ ¬ (∀ x y, desirable x y → intelligible x y) := by
  have h := the_relative_orders_of_desirable_and_intelligible_objects_can_be_reversed Kind truth good desirable intelligible finality account orderRule
  exact ⟨⟨h.1,account⟩,h.2⟩

/-- ST I. 82.3, arg. 2 From sense to thought and from thought to desire. -/
theorem later_in_a_learning_sequence_and_later_in_a_causal_sequence_do_not_impose_one_order_of_dignity
    (Kind : Type)
    (sensation thought willing : Kind)
    (time rank : Kind → Nat)
    (learning : time sensation < time thought ∧ rank sensation < rank thought)
    (action : time thought < time willing)
    (causalOrder : rank willing < rank thought)
    : (time sensation < time thought ∧ rank sensation < rank thought) ∧ ¬ (∀ x y, time x < time y → rank x < rank y) := by
  exact ⟨learning,fun all => Nat.lt_asymm causalOrder (all _ _ action)⟩

/-- ST I. 82.3, arg. 3 Knowledge, faith and charity in Paul. -/
theorem pauls_conditional_excludes_sufficiency_of_faith_and_knowledge_alone_without_distinguishing_every_pair_of_faculties
    (Person : Type)
    (speaker : Person)
    (knows hasFaith charity standing : Person → Prop)
    (gifts : knows speaker ∧ hasFaith speaker)
    (absence : ¬ charity speaker)
    (condition : ∀ p, standing p → charity p)
    : (knows speaker ∧ hasFaith speaker ∧ ¬ standing speaker) ∧ ¬ (∀ p, knows p → hasFaith p → standing p) := by
  have n : ¬ standing speaker := fun h => absence (condition _ h)
  exact ⟨⟨gifts.1,gifts.2,n⟩,fun all => n (all _ gifts.1 gifts.2)⟩

/-- ST I. 82.3, s. c. The best element and its activity. -/
theorem the_noblest_capacity_and_its_proper_virtuous_activity_supply_aristotles_reason_for_preferring_contemplation
    (Kind : Type)
    (intellect contemplation : Kind)
    (highest virtuousActivity happiness : Kind → Prop)
    (properTo : Kind → Kind → Prop)
    (power : highest intellect)
    (contemplative : properTo contemplation intellect ∧ virtuousActivity contemplation)
    (account : ∀ a p, properTo a p → highest p → virtuousActivity a → happiness a)
    : happiness contemplation ∧ (∃ p, highest p ∧ properTo contemplation p) := by
  exact ⟨account _ _ contemplative.1 power contemplative.2,⟨_,power,contemplative.1⟩⟩

/-- ST I. 82.3, co. The two formal objects. -/
theorem the_absolute_comparison_of_faculties_depends_on_their_proper_objects_and_the_source_premise_about_simplicity
    (Person Kind : Type)
    (intellect will : Person)
    (properObject : Person → Kind)
    (abstraction nobility : Kind → Nat)
    (dignity : Person → Nat)
    (comparison : abstraction (properObject will) < abstraction (properObject intellect))
    (simpler : ∀ x y, abstraction x < abstraction y → nobility x < nobility y)
    (proper : ∀ p q, nobility (properObject p) < nobility (properObject q) → dignity p < dignity q)
    : nobility (properObject will) < nobility (properObject intellect) ∧ dignity will < dignity intellect := by
  have objects := simpler _ _ comparison
  exact ⟨objects,proper _ _ objects⟩

/-- ST I. 82.3, co. A sound and a colour. -/
theorem the_dignity_of_one_sound_source_can_reverse_a_comparison_made_from_colour_and_sound_as_formal_objects
    (Kind : Type)
    (sound colour : Kind)
    (kindRank bearerRank : Kind → Nat)
    (formal : kindRank sound < kindRank colour)
    (instances : bearerRank colour < bearerRank sound)
    : (kindRank sound < kindRank colour ∧ bearerRank colour < bearerRank sound) ∧ ¬ (∀ x y, kindRank x < kindRank y → bearerRank x < bearerRank y) := by
  exact ⟨⟨formal,instances⟩,fun all => Nat.lt_asymm instances (all _ _ formal)⟩

/-- ST I. 82.3, co. How knowing and loving reach an object. -/
theorem the_terminus_in_the_knower_and_the_terminus_in_the_loved_object_supply_different_terms_of_comparison
    (Kind : Type)
    (knower objectOfLove endOfLove endOfKnowing : Kind)
    (goodAt trueAt : Kind → Prop)
    (desire : endOfLove = objectOfLove)
    (representation : endOfKnowing = knower)
    (ends : goodAt endOfLove ∧ trueAt endOfKnowing)
    (different : knower ≠ objectOfLove)
    : (goodAt objectOfLove ∧ trueAt knower) ∧ endOfLove ≠ endOfKnowing := by
  have h := a_desired_object_and_a_known_object_have_their_respective_termini_in_different_subjects Kind knower objectOfLove endOfLove endOfKnowing goodAt trueAt desire representation ends different
  exact ⟨⟨h.1,h.2.1⟩,Ne.symm h.2.2⟩

/-- ST I. 82.3, co. Love of God and knowledge of bodily things. -/
theorem love_of_god_and_knowledge_of_a_bodily_good_can_each_have_precedence_in_the_respective_comparison
    (Kind : Type)
    (god bodily : Kind)
    (above below favorLove favorKnowledge : Kind → Prop)
    (divine : above god)
    (corporeal : below bodily)
    (love : ∀ x, above x → favorLove x)
    (knowledge : ∀ x, below x → favorKnowledge x)
    (strict : ∀ x, favorLove x → ¬ favorKnowledge x)
    : (favorLove god ∧ favorKnowledge bodily) ∧ ¬ (∀ x, favorKnowledge x) ∧ ¬ (∀ x, favorLove x) := by
  have h := love_and_knowledge_are_ranked_by_their_objects_and_modes Kind god bodily above below favorLove favorKnowledge divine corporeal love knowledge
  exact ⟨h,fun all => strict _ h.1 (all god),fun all => strict _ (all bodily) h.2⟩

/-- ST I. 82.3, ad 1 The good is true and the true is good. -/
theorem the_good_can_be_known_as_true_and_truth_itself_can_be_desired_as_the_intellects_good
    (Kind : Type)
    (truth good : Kind)
    (knowable desirable : Kind → Prop)
    (understands longsFor : Kind → Kind → Prop)
    (intelligible : knowable good)
    (aim : desirable truth)
    (knowledge : ∀ k, knowable k → understands truth k)
    (inclination : ∀ k, desirable k → longsFor good k)
    : understands truth good ∧ longsFor good truth := by
  exact ⟨knowledge _ intelligible,inclination _ aim⟩

/-- ST I. 82.3, ad 2 Priority in generation and priority by nature. -/
theorem potency_before_act_in_one_learners_history_and_act_before_potency_in_explanation_can_both_hold
    (Kind : Type)
    (potency act : Kind)
    (time explanatoryRank : Kind → Nat)
    (growth : time potency < time act)
    (orderRule : explanatoryRank act < explanatoryRank potency)
    : (time potency < time act ∧ explanatoryRank act < explanatoryRank potency) ∧ ¬ (∀ x y, time x < time y → explanatoryRank x < explanatoryRank y) := by
  exact ⟨⟨growth,orderRule⟩,fun all => Nat.lt_asymm orderRule (all _ _ growth)⟩

/-- ST I. 82.3, ad 3 Charity and its divine object. -/
theorem the_superiority_of_charitys_relation_to_god_leaves_open_the_intrinsic_order_of_the_two_powers
    (Person Kind : Type)
    (charity knowledge : Person)
    (will intellect : Kind)
    (faculty : Person → Kind)
    (towardsGod : Person → Nat)
    (intrinsic : Kind → Nat)
    (relation : towardsGod knowledge < towardsGod charity)
    (bearers : faculty charity = will ∧ faculty knowledge = intellect)
    (powers : intrinsic will < intrinsic intellect)
    : (towardsGod knowledge < towardsGod charity ∧ intrinsic (faculty charity) < intrinsic (faculty knowledge)) ∧ ¬ (∀ x y, towardsGod x < towardsGod y → intrinsic (faculty x) < intrinsic (faculty y)) := by
  have p : intrinsic (faculty charity) < intrinsic (faculty knowledge) := by simpa [bearers.1,bearers.2] using powers
  exact ⟨⟨relation,p⟩,fun all => Nat.lt_asymm p (all _ _ relation)⟩

end Aquinas.Prima
