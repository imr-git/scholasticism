import Scholasticism.Aquinas.WhatRemainsOfAnOfficeWhenItsEndHasBeenAttained

namespace Aquinas.Prima

/-- ST I. 108.8, arg. 1 The proposed analogy of the hierarchies. -/
theorem the_inability_to_change_natural_grade_excludes_equal_glory_only_if_glory_is_fixed_by_natural_grade_for_both_subjects
    (Essence Glory : Type)
    (human angel : Essence)
    (grant : Essence → Glory)
    (distinct : human ≠ angel)
    (noEqualGifts : ∀ x y, grant x = grant y → x = y)
    : grant human ≠ grant angel ∧ ¬ (∃ n, n = human ∧ grant n = grant angel) := by
  have d : grant human ≠ grant angel := fun e => distinct (noEqualGifts _ _ e)
  exact ⟨d,fun ⟨_,e,h⟩ => d (e ▸ h)⟩

/-- ST I. 108.8, arg. 2 Do guard over the living and equal glory coincide?. -/
theorem failure_to_hold_every_angelic_office_excludes_membership_only_on_a_universal_office_requirement
    (Person : Type)
    (saint : Person)
    (sharedRank guards : Person → Prop)
    (membership : sharedRank saint)
    (ordinary : ¬ guards saint)
    : (sharedRank saint ∧ ¬ guards saint) ∧ ¬ (∀ p, sharedRank p → guards p) := by
  exact ⟨⟨membership,ordinary⟩,fun f => ordinary (f _ membership)⟩

/-- ST I. 108.8, arg. 3 Chrysostom on the speaker in the tombs. -/
theorem a_spirits_claim_to_be_a_dead_person_does_not_identify_its_nature_if_the_claim_can_be_counterfeited
    (Speaker : Type)
    (spirit departed : Speaker)
    (claimsToBe : Speaker → Speaker → Prop)
    (demon humanSoul : Speaker → Prop)
    (utterance : claimsToBe spirit departed)
    (natures : demon spirit ∧ humanSoul departed)
    (distinctKinds : ∀ x, demon x → ¬ humanSoul x)
    : (claimsToBe spirit departed ∧ spirit ≠ departed) ∧ ¬ (∀ a b, claimsToBe a b → a = b) := by
  have n : spirit ≠ departed := fun e => distinctKinds _ natures.1 (e ▸ natures.2)
  exact ⟨⟨utterance,n⟩,fun f => n (f _ _ utterance)⟩

/-- ST I. 108.8, s. c. The likeness promised in Matthew. -/
theorem christs_comparison_with_angels_in_the_marriage_question_supplies_a_shared_condition_without_erasing_natural_difference
    (Person : Type)
    (risen angel : Person)
    (marries dies : Person → Prop)
    (nature rank : Person → Nat)
    (promise : ¬ marries risen ∧ ¬ dies risen)
    (comparison : ¬ marries angel ∧ ¬ dies angel)
    (distinction : nature risen ≠ nature angel)
    (test : rank risen ≠ rank angel)
    : ((¬ marries risen ∧ ¬ dies risen) ∧ (¬ marries angel ∧ ¬ dies angel)) ∧ risen ≠ angel ∧ ¬ (∀ a b, ¬ marries a → ¬ marries b → ¬ dies a → ¬ dies b → rank a = rank b) := by
  exact ⟨⟨promise,comparison⟩,fun e => distinction (congrArg nature e),fun f => test (f _ _ promise.1 comparison.1 promise.2 comparison.2)⟩

/-- ST I. 108.8, co. Natural difference and equality of glory. -/
theorem the_same_completed_rank_can_belong_to_two_different_natures_when_the_determining_gift_of_glory_is_equal
    (Being Gift Essence : Type)
    (saint angel : Being)
    (glory : Being → Gift)
    (rank : Gift → Being)
    (nature : Being → Essence)
    (equality : glory saint = glory angel)
    (difference : nature saint ≠ nature angel)
    : (rank (glory saint) = rank (glory angel) ∧ saint ≠ angel) ∧ ¬ (∀ a b, rank (glory a) = rank (glory b) → nature a = nature b) := by
  have eqr := a_human_being_can_share_an_angelic_rank_by_grace Being Gift saint angel glory rank equality
  exact ⟨⟨eqr,fun e => difference (congrArg nature e)⟩,fun f => difference (f _ _ eqr)⟩

/-- ST I. 108.8, co. Does a separate order remain for the less perfect?. -/
theorem membership_by_merit_in_existing_angelic_ranks_excludes_a_separate_order_for_the_rest_of_the_saved
    (Person Rank : Type)
    (saint : Person)
    (rank : Person → Rank)
    (existed : Rank → Prop)
    (admitted : Person → Prop)
    (inCity : admitted saint)
    (distribution : ∀ p, admitted p → existed (rank p))
    : existed (rank saint) ∧ ¬ (∃ p, admitted p ∧ ¬ existed (rank p)) := by
  have h := Lombard.restoring_within_existing_orders_need_not_add_a_tenth_order rank existed admitted distribution
  exact ⟨distribution _ inCity,h⟩

/-- ST I. 108.8, co. Augustine’s two cities. -/
theorem the_same_end_can_unite_two_kinds_of_citizen_in_one_society_without_one_kind_becoming_the_other
    (Member End Society : Type)
    (saint angel : Member)
    (god : End)
    (desired : Member → End)
    (citizenship : End → Society)
    (human : Member → Prop)
    (adherence : desired saint = god ∧ desired angel = god)
    (natures : human saint ∧ ¬ human angel)
    : (citizenship (desired saint) = citizenship (desired angel) ∧ saint ≠ angel) ∧ ¬ (∀ a b, citizenship (desired a) = citizenship (desired b) → (human a ↔ human b)) := by
  have e := congrArg citizenship (adherence.1.trans adherence.2.symm)
  exact ⟨⟨e,fun h => natures.2 (h ▸ natures.1)⟩,fun f => natures.2 ((f _ _ e).mp natures.1)⟩

/-- ST I. 108.8, ad 1 Two rules of apportionment. -/
theorem the_rule_linking_the_gracious_and_natural_ranks_of_two_angels_need_not_prescribe_the_glory_of_a_human_recipient
    (Subject : Type)
    (saint lower higher : Subject)
    (natural glorious : Subject → Nat)
    (angelic : natural lower < natural higher ∧ glorious lower < glorious higher)
    (freedom : glorious saint = glorious higher)
    (difference : natural saint ≠ natural higher)
    : (glorious lower < glorious saint ∧ natural lower < natural higher) ∧ ¬ (∀ a b, glorious a = glorious b → natural a = natural b) := by
  exact ⟨⟨freedom.symm ▸ angelic.2,angelic.1⟩,fun f => difference (f _ _ freedom)⟩

/-- ST I. 108.8, ad 2 Augustine’s example of special assistance. -/
theorem an_express_commission_of_a_saint_can_authorize_help_beyond_the_natural_range_of_the_departed_soul
    (Event : Type)
    (distress : Event)
    (natural determined disclosed known commissioned helps : Event → Prop)
    (ordinary : ∀ e, natural e → determined e)
    (separation : ¬ determined distress)
    (exception : disclosed distress)
    (revelation : ∀ e, disclosed e → known e)
    (task : commissioned distress)
    (service : ∀ e, known e → commissioned e → helps e)
    : (helps distress ∧ ¬ natural distress) ∧ ¬ (∀ e, helps e → natural e) := by
  have h := an_earthly_event_outside_the_departed_souls_ordinary_associations_can_still_be_specially_disclosed Event distress natural determined disclosed known ordinary separation exception revelation
  have a := service _ h.1.2 task
  exact ⟨⟨a,h.1.1⟩,fun f => h.1.1 (f _ a)⟩

/-- ST I. 108.8, ad 3 Sharing a punishment. -/
theorem sharing_the_penalty_assigned_to_a_demon_does_not_transform_the_damned_human_into_a_demon
    (Being Destiny : Type)
    (damned demon : Being)
    (penalty : Being → Destiny)
    (humanSoul : Being → Prop)
    (fate : penalty damned = penalty demon)
    (kinds : humanSoul damned ∧ ¬ humanSoul demon)
    : (penalty damned = penalty demon ∧ damned ≠ demon) ∧ ¬ (∀ a b, penalty a = penalty b → (humanSoul a ↔ humanSoul b)) := by
  exact ⟨⟨fate,fun e => kinds.2 (e ▸ kinds.1)⟩,fun h => kinds.2 ((h _ _ fate).mp kinds.1)⟩

end Aquinas.Prima
