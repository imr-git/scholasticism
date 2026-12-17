import Scholasticism.Lombard.EternalGiftArguments
import Scholasticism.Aquinas.TheGiftTheGiverAndTheCapacityToReceive

namespace Aquinas.Prima

/-- ST I. 38.2, arg. 1 A Son is given to us. -/
theorem isaiahs_given_son_shows_why_being_bestowable_cannot_single_out_the_spirit
    (Person : Type)
    (son spirit : Person)
    (bestowable begotten : Person → Prop)
    (isaiah : bestowable son ∧ begotten son)
    (procession : bestowable spirit ∧ ¬ begotten spirit)
    : (∃ p, bestowable p ∧ begotten p) ∧ ¬ (∀ p, bestowable p → begotten p) := by
  have h := Lombard.being_bestowable_does_not_distinguish_the_personal_modes_of_origin son spirit bestowable begotten isaiah procession
  obtain ⟨p,g,n⟩ := h.2
  exact ⟨h.1,fun all => n (all p g)⟩

/-- ST I. 38.2, arg. 2 What a proper name must signify. -/
theorem a_denial_of_any_property_signified_by_gift_would_exclude_it_as_a_proper_title
    (Kind : Type)
    (gift : Kind)
    (proper : Kind → Prop)
    (signifies : Kind → Kind → Prop)
    (condition : ∀ t, proper t → (∃ p, signifies t p))
    (noneSignified : ∀ p, ¬ signifies gift p)
    : ¬ proper gift := fun h => (condition _ h).elim (fun p s => noneSignified p s)

/-- ST I. 38.2, arg. 3 The Spirit of a human being. -/
theorem different_uses_of_the_genitive_would_count_against_identifying_two_titles_only_if_all_possessives_transferred
    (Kind Person : Type)
    (spirit gift : Kind)
    (human : Person)
    (ofPerson : Kind → Person → Prop)
    (spiritUse : ofPerson spirit human)
    (giftUse : ¬ ofPerson gift human)
    : ¬ (∀ p, ofPerson spirit p → ofPerson gift p) := fun transfer => giftUse (transfer human spiritUse)

/-- ST I. 38.2, s. c. What Augustine says first. -/
theorem augustines_first_parallel_identifies_the_gift_with_paternal_origin_while_mission_adds_its_becoming_known
    (Kind : Type)
    (before later : Kind)
    (origin known gift sent : Kind → Prop)
    (paternal : origin before ∧ origin later)
    (designation : ∀ t, origin t → gift t)
    (mission : ∀ t, sent t ↔ known t)
    (revelation : ¬ known before ∧ known later)
    : (gift before ∧ ¬ sent before) ∧ (gift later ∧ sent later) := ⟨⟨designation _ paternal.1,fun h => revelation.1 ((mission _).mp h)⟩,designation _ paternal.2,(mission _).mpr revelation.2⟩

/-- ST I. 38.2, s. c. The argument added in the same paragraph. -/
theorem the_sign_of_christ_breathing_adds_the_sons_origin_to_the_fathers_explicit_mention_in_augustines_gift_sentence
    (Person Kind : Type)
    (father son spirit : Person)
    (breath : Kind)
    (signifies : Kind → Person → Prop)
    (bodily : Kind → Prop)
    (fromSource : Person → Person → Prop)
    (first : fromSource spirit father)
    (sign : bodily breath ∧ signifies breath son)
    (meaning : ∀ g p, bodily g → signifies g p → fromSource spirit p)
    (persons : father ≠ son)
    : (fromSource spirit father ∧ fromSource spirit son) ∧ (∃ x y, x ≠ y ∧ fromSource spirit x ∧ fromSource spirit y) := by
  have h := meaning breath son sign.1 sign.2
  exact ⟨⟨first,h⟩,father,son,persons,first,h⟩

/-- ST I. 38.2, co. The example about a genus in the Topics. -/
theorem aristotles_nonreturnable_giving_is_an_instance_of_giving_and_supports_two_correlates
    (Kind : Type)
    (act : Kind)
    (gives seeksReturn repaid gift : Kind → Prop)
    (transfer : gives act)
    (intention : ¬ seeksReturn act)
    (later : repaid act)
    (analysis : ∀ x, gift x ↔ gives x ∧ ¬ seeksReturn x)
    : (gift act ∧ repaid act) ∧ ¬ (∀ a, gift a → ¬ repaid a) := by
  have h := (analysis _).mpr ⟨transfer,intention⟩
  exact ⟨⟨h,later⟩,fun rule => rule _ h later⟩

/-- ST I. 38.2, co. Why love is the first gift. -/
theorem goodwill_towards_the_recipient_supplies_the_reason_for_every_gratuitous_benefit_given_to_him
    (Kind Person : Type)
    (first second : Kind)
    (recipient : Person)
    (freeGift willedFor : Kind → Person → Prop)
    (loves : Person → Prop)
    (gifts : freeGift first recipient ∧ freeGift second recipient)
    (aim : ∀ g r, freeGift g r → willedFor g r)
    (goodwill : ∀ g r, willedFor g r → loves r)
    : loves recipient ∧ (∀ g r, freeGift g r → loves r) ∧ willedFor second recipient := by
  have route : ∀ g r, freeGift g r → loves r := fun g r h => goodwill _ _ (aim g r h)
  exact ⟨route first recipient gifts.1,route,aim _ _ gifts.2⟩

/-- ST I. 38.2, co. One Gift and many gifts. -/
theorem different_particular_graces_can_be_distributed_to_different_members_by_one_common_personal_gift
    (Person Kind : Type)
    (first second : Person)
    (spirit : Kind)
    (common allotted : Person → Kind)
    (one : common first = spirit)
    (other : common second = spirit)
    (different : allotted first ≠ allotted second)
    : (∃ p q, common p = common q ∧ allotted p ≠ allotted q) ∧ ¬ (∀ p q, common p = common q → allotted p = allotted q) := by
  have h := Lombard.a_shared_personal_gift_need_not_make_individual_allotments_equal first second spirit common allotted one other different
  obtain ⟨p,q,e,d⟩ := h
  exact ⟨⟨p,q,e,d⟩,fun all => d (all p q e)⟩

/-- ST I. 38.2, co. The Spirit as the first gift. -/
theorem the_person_proceeding_as_love_has_the_ratio_of_first_gift_which_later_benefits_presuppose
    (Person Kind : Type)
    (spirit son recipient : Person)
    (first second : Kind)
    (freeGift willedFor : Kind → Person → Prop)
    (loves asLove firstGift given : Person → Prop)
    (benefits : freeGift first recipient ∧ freeGift second recipient)
    (aim : ∀ g r, freeGift g r → willedFor g r)
    (goodwill : ∀ g r, willedFor g r → loves r)
    (spirative : asLove spirit)
    (born : given son ∧ ¬ asLove son)
    (naming : ∀ p, firstGift p ↔ (asLove p ∧ (∀ g r, freeGift g r → loves r)))
    : (firstGift spirit ∧ loves recipient) ∧ ¬ firstGift son ∧ ¬ (∀ p, given p → firstGift p) := by
  have h := goodwill_towards_the_recipient_supplies_the_reason_for_every_gratuitous_benefit_given_to_him Kind Person first second recipient freeGift willedFor loves benefits aim goodwill
  have s := (naming spirit).mpr ⟨spirative,h.2.1⟩
  have n : ¬ firstGift son := fun g => born.2 ((naming son).mp g).1
  exact ⟨⟨s,h.1⟩,n,fun all => n (all _ born.1)⟩

/-- ST I. 38.2, ad 1 Image and Gift as proper names. -/
theorem the_son_can_be_given_through_the_fathers_love_while_only_the_spirit_proceeds_as_love
    (Person : Type)
    (son spirit : Person)
    (given throughLove asLove : Person → Prop)
    (sending : given son ∧ throughLove son)
    (origin : asLove spirit ∧ ¬ asLove son)
    (gift : given spirit)
    : (given son ∧ given spirit) ∧ ¬ (∀ p, given p → throughLove p → asLove p) := ⟨⟨sending.1,gift⟩,fun rule => origin.2 (rule _ sending.1 sending.2)⟩

/-- ST I. 38.2, ad 2 How the title signifies procession. -/
theorem the_relation_of_the_gift_to_its_source_can_identify_a_personal_property_even_before_any_human_reception
    (Kind Person : Type)
    (prior : Kind)
    (proceeds gift : Kind → Prop)
    (given existsAt : Kind → Person → Prop)
    (origin : ∀ t, proceeds t)
    (name : ∀ t, proceeds t → gift t)
    (none : ∀ p, ¬ existsAt prior p)
    (temporal : ∀ t p, given t p → existsAt t p)
    : (proceeds prior ∧ gift prior) ∧ ¬ (∀ t, gift t → (∃ p, given t p)) := by
  have h := an_eternal_fitness_to_be_given_can_precede_every_temporal_act_of_reception Kind Person prior proceeds gift given existsAt origin name none temporal
  exact ⟨⟨origin _,h.1 _⟩,h.2⟩

/-- ST I. 38.2, ad 3 Before and after giving. -/
theorem after_bestowal_the_same_gift_can_be_the_recipients_while_its_origin_still_belongs_to_the_donor
    (Kind Person : Type)
    (prior later : Kind)
    (human : Person)
    (fit : Kind → Prop)
    (received : Kind → Person → Prop)
    (humanSource : Person → Prop)
    (fitness : fit prior ∧ fit later)
    (history : ¬ received prior human ∧ received later human)
    (source : ¬ humanSource human)
    : (fit prior ∧ ¬ received prior human) ∧ (fit later ∧ received later human) ∧ ¬ (∀ t p, received t p → humanSource p) := ⟨⟨fitness.1,history.1⟩,⟨fitness.2,history.2⟩,fun all => source (all _ _ history.2)⟩

/-- ST I. 38.2, s. c. The bodily sign and the two occasions. -/
theorem the_spirits_personal_origin_is_not_identified_with_the_bodily_sign_or_multiplied_by_two_givings
    (Person Kind : Type)
    (father son : Person)
    (easter pentecost spirit breath : Kind)
    (gift : Prop)
    (fromSource : Person → Prop)
    (makes means : Person → Kind → Prop)
    (givenAt : Kind → Kind)
    (bodily : Kind → Prop)
    (personalGift : gift)
    (first : gift → fromSource father)
    (gesture : makes son breath)
    (sign : means son breath)
    (signRule : ∀ p s, makes p s → means p s → fromSource p)
    (distinct : son ≠ father)
    (dates : easter ≠ pentecost)
    (firstGiving : givenAt easter = spirit)
    (secondGiving : givenAt pentecost = spirit)
    (corporeal : bodily breath)
    (divine : ¬ bodily spirit)
    : (fromSource father ∧ fromSource son) ∧ breath ≠ givenAt easter ∧ (∃ a b, a ≠ b ∧ givenAt a = givenAt b) ∧ ¬ (∀ p, fromSource p → p = father) := by
  have origin := Lombard.the_fathers_procession_clause_and_the_sons_breathing_supply_distinct_premises_for_the_two_source_names_in_the_gift_formula father son breath gift fromSource makes means personalGift first gesture sign signRule distinct
  have giving := Lombard.two_occasions_of_giving_the_same_spirit_do_not_make_the_physical_breath_the_personal_gift easter pentecost spirit breath givenAt bodily dates firstGiving secondGiving corporeal divine
  exact ⟨origin.1,giving.2.1,giving.1,origin.2.1⟩

end Aquinas.Prima
