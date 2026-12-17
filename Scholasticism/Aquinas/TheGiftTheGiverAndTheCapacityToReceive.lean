import Scholasticism.Aquinas.TheAblativeOfLoveAndTheTreeInFlower

import Scholasticism.Lombard.EternalGiftArguments
import Scholasticism.Lombard.PresenceAndForesightArguments

namespace Aquinas.Prima

/-- ST I. 38.1, arg. 1 The Spirit gives himself. -/
theorem self_giving_excludes_a_distinct_giver_only_in_the_particular_act_of_giving_oneself
    (Person Kind : Type)
    (father spirit : Person)
    (gift : Kind)
    (canGive : Person → Kind → Prop)
    (givenPerson : Kind → Person)
    (paternal : canGive father gift)
    (common : ∀ g, canGive father g → canGive spirit g)
    (identity : givenPerson gift = spirit)
    : (∃ g, canGive spirit g ∧ givenPerson g = spirit) ∧ ¬ (∀ p g, canGive p g → givenPerson g ≠ p) := by
  have h := Lombard.excluding_the_spirit_from_the_power_to_give_the_personal_gift_would_break_equality_of_power father spirit gift canGive givenPerson paternal common identity
  obtain ⟨g,a,e⟩ := h.1
  exact ⟨⟨g,a,e⟩,fun all => all _ _ a e⟩

/-- ST I. 38.1, arg. 2 Hilary on the gift of the divine nature. -/
theorem the_nature_communicated_in_the_sons_birth_is_a_gift_in_a_sense_that_does_not_select_a_person
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (gift : Kind → Prop)
    (shared : nature father = nature son)
    (bestowed : gift (nature son))
    (persons : father ≠ son)
    : (gift (nature father) ∧ gift (nature son)) ∧ ¬ (∀ p, gift (nature p) → p = son) := by
  have h := shared.symm ▸ bestowed
  exact ⟨⟨h,bestowed⟩,fun all => persons (all father h)⟩

/-- ST I. 38.1, arg. 3 What the objection infers from a gift’s subjection. -/
theorem requiring_every_gift_to_be_subordinate_to_its_donor_would_exclude_any_divine_person_from_being_given
    (Person : Type)
    (father spirit : Person)
    (givenBy subordinate : Person → Person → Prop)
    (giftLaw : ∀ x y, givenBy x y → subordinate x y)
    (equality : ¬ subordinate spirit father)
    : ¬ givenBy spirit father := fun g => equality (giftLaw _ _ g)

/-- ST I. 38.1, arg. 4 An object of giving in time. -/
theorem requiring_an_actual_recipient_at_every_instant_would_exclude_gift_from_the_eternal_titles
    (Kind Person : Type)
    (prior : Kind)
    (titled : Kind → Prop)
    (receives : Kind → Person → Prop)
    (actual : ∀ t, titled t → (∃ p, receives t p))
    (priorCreation : ∀ p, ¬ receives prior p)
    : ¬ titled prior ∧ ¬ (∀ t, titled t) := by
  have n : ¬ titled prior := fun h => (actual _ h).elim (fun p r => priorCreation p r)
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 38.1, s. c. Body of flesh and gift of the Spirit. -/
theorem the_genitive_in_gift_of_the_spirit_can_name_the_person_given_and_excludes_a_created_effects_only_reading
    (Kind : Type)
    (named spirit : Kind)
    (given effect : Kind → Prop)
    (genitive : named = spirit)
    (bestowal : given named)
    (personal : ¬ effect spirit)
    : (given spirit ∧ ¬ effect spirit) ∧ ¬ (∀ x, given x → effect x) := by
  have g := genitive ▸ bestowal
  exact ⟨⟨g,personal⟩,Lombard.the_personal_gift_excludes_a_created_effects_only_account spirit given effect g personal⟩

/-- ST I. 38.1, co. Two relations in giving. -/
theorem granting_the_use_of_a_gift_changes_what_the_recipient_has_without_making_the_recipient_its_origin
    (Person : Type)
    (donor receiver gift : Person)
    (origin enjoyedBy : Person → Person → Prop)
    (fromDonor : origin gift donor)
    (possession : enjoyedBy gift receiver)
    (created : ¬ origin gift receiver)
    : (origin gift donor ∧ enjoyedBy gift receiver) ∧ ¬ (∀ x y, enjoyedBy x y → origin x y) := ⟨⟨fromDonor,possession⟩,fun all => created (all _ _ possession)⟩

/-- ST I. 38.1, co. Free enjoyment and divine movement. -/
theorem being_moved_by_a_divine_person_is_insufficient_for_possessing_him_by_free_enjoyment
    (Kind : Type)
    (irrational : Kind)
    (moved hasPerson canEnjoy rational : Kind → Prop)
    (motion : moved irrational)
    (lacks : ¬ rational irrational)
    (having : ∀ x, hasPerson x → canEnjoy x)
    (freedom : ∀ x, canEnjoy x → rational x)
    : (∀ x, hasPerson x → rational x) ∧ ¬ (∀ x, moved x → hasPerson x) := by
  have h : ∀ x, hasPerson x → rational x := fun x p => freedom x (having x p)
  exact ⟨h,fun all => lacks (h _ (all _ motion))⟩

/-- ST I. 38.1, co. A capacity received by grace. -/
theorem the_rational_capacity_for_knowing_and_loving_does_not_entail_an_actual_explicit_act_at_reception
    (Person : Type)
    (adult infant : Person)
    (present has loves knows capable : Person → Prop)
    (presence : present adult)
    (lacksLove : ¬ loves adult)
    (grace : ∀ p, has p → loves p)
    (infantGift : has infant)
    (immature : ¬ knows infant)
    (participated : ∀ p, has p → capable p)
    : (capable infant ∧ ¬ knows infant) ∧ (∃ p, present p ∧ ¬ has p) ∧ ¬ (∀ p, has p → knows p) := by
  have h := Lombard.a_sanctified_infant_can_receive_the_gift_before_explicit_knowledge adult infant present has loves knows presence lacksLove grace infantGift immature
  exact ⟨⟨participated _ infantGift,immature⟩,h⟩

/-- ST I. 38.1, co. Free exercise after reception. -/
theorem reception_can_require_a_gift_from_another_even_when_the_recipient_uses_the_gift_freely
    (Person : Type)
    (receiver : Person)
    (possesses unaided fromAnother free : Person → Prop)
    (actual : possesses receiver ∧ free receiver)
    (kinds : ∀ p, possesses p → unaided p ∨ fromAnother p)
    (limit : ¬ unaided receiver)
    : (fromAnother receiver ∧ free receiver) ∧ ¬ (∀ p, free p → unaided p) := by
  have h := (kinds _ actual.1).resolve_left limit
  exact ⟨⟨h,actual.2⟩,fun f => limit (f _ actual.2)⟩

/-- ST I. 38.1, ad 1 Augustine’s questions about what is one’s own. -/
theorem one_can_be_ones_own_by_identity_while_ones_being_still_has_an_origin_in_another
    (Person : Type)
    (source spirit : Person)
    (own originated : Person → Person → Prop)
    (identity : ∀ p, own p p)
    (received : originated spirit source)
    (noSelf : ¬ originated spirit spirit)
    : (own spirit spirit ∧ originated spirit source) ∧ ¬ (∀ p q, own p q → originated p q) := ⟨⟨identity spirit,received⟩,fun all => noSelf (all _ _ (identity spirit))⟩

/-- ST I. 38.1, ad 1 Identity, possession and origin. -/
theorem a_created_possession_and_a_person_called_anothers_by_origin_can_differ_in_nature_in_only_one_case
    (Person Kind : Type)
    (father spirit work : Person)
    (nature : Person → Kind)
    (fromSource : Person → Person → Prop)
    (origin : fromSource spirit father)
    (common : nature spirit = nature father)
    (created : nature work ≠ nature father)
    : (spirit ≠ work ∧ fromSource spirit father) ∧ ¬ (∀ x y, fromSource x y → nature x ≠ nature y) := by
  exact ⟨⟨fun e => created (e ▸ common),origin⟩,fun h => h _ _ origin common⟩

/-- ST I. 38.1, ad 2 The essence belonging to the Father. -/
theorem the_fathers_giving_the_common_essence_in_birth_does_not_make_its_nature_a_second_divine_nature
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (received : Person → Kind → Prop)
    (birth : received son (nature father))
    (identity : nature father = nature son)
    (underived : ¬ received father (nature father))
    : received son (nature son) ∧ ¬ (∀ p q, nature p = nature q → received q (nature p) → received p (nature p)) := ⟨identity ▸ birth,fun h => underived (h _ _ identity birth)⟩

/-- ST I. 38.1, ad 3 The use of what is given. -/
theorem origin_from_the_giver_and_free_enjoyment_by_the_recipient_do_not_imply_servitude
    (Person : Type)
    (giver spirit receiver : Person)
    (fromSource enjoys subjectTo : Person → Person → Prop)
    (origin : fromSource spirit giver)
    (grace : enjoys receiver spirit)
    (free : ¬ subjectTo spirit giver ∧ ¬ subjectTo spirit receiver)
    : ¬ (∀ x y, fromSource x y → subjectTo x y) ∧ ¬ (∀ x y, enjoys x y → subjectTo y x) := ⟨fun h => free.1 (h _ _ origin),fun h => free.2 (h _ _ grace)⟩

/-- ST I. 38.1, ad 4 Gift and given. -/
theorem an_eternal_fitness_to_be_given_can_precede_every_temporal_act_of_reception
    (Kind Person : Type)
    (prior : Kind)
    (proceeds gift : Kind → Prop)
    (given existsAt : Kind → Person → Prop)
    (eternal : ∀ t, proceeds t)
    (naming : ∀ t, proceeds t → gift t)
    (uncreatedOrder : ∀ p, ¬ existsAt prior p)
    (receipt : ∀ t p, given t p → existsAt t p)
    : (∀ t, gift t) ∧ ¬ (∀ t, gift t → (∃ p, given t p)) := by
  have h := Lombard.eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature prior proceeds gift given existsAt eternal naming uncreatedOrder receipt
  obtain ⟨t,g,n⟩ := h.2
  exact ⟨h.1,fun all => (all _ g).elim (fun p r => n p r)⟩

end Aquinas.Prima
