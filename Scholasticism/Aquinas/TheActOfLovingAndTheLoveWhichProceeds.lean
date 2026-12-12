import Scholasticism.Aquinas.CountingTheSpiratingPersonsAndTheSinglePrinciple

namespace Aquinas.Prima

/-- ST I. 37.1, arg. 1 Augustine on one charity. -/
theorem a_predicate_distributed_as_one_charity_to_the_three_does_not_have_a_single_personal_bearer
    (Person Kind : Type)
    (father spirit : Person)
    (charity : Person → Kind)
    (divineCharity : Kind)
    (common : ∀ p, charity p = divineCharity)
    (distinction : father ≠ spirit)
    : charity father = charity spirit ∧ ¬ (∀ p, charity p = divineCharity → p = spirit) := ⟨(common father).trans (common spirit).symm,fun h => distinction (h father (common father))⟩

/-- ST I. 37.1, arg. 2 Love described as a transitive action. -/
theorem a_transitive_action_from_lover_to_beloved_would_fail_the_objections_condition_for_a_personal_name
    (Kind : Type)
    (love spirit : Kind)
    (passes subsists : Kind → Prop)
    (grammar : passes love)
    (rule : ∀ x, passes x → ¬ subsists x)
    (person : subsists spirit)
    : ¬ subsists love ∧ love ≠ spirit := by
  have n := rule _ grammar
  exact ⟨n,fun e => n (e.symm ▸ person)⟩

/-- ST I. 37.1, arg. 3 The inference from a bond to an intermediate. -/
theorem treating_every_unitive_bond_as_intermediate_in_origin_conflicts_with_procession_from_both
    (Person : Type)
    (father son spirit : Person)
    (unites fromBoth : Person → Person → Person → Prop)
    (source : fromBoth spirit father son)
    (middle : ∀ x y z, unites x y z → ¬ fromBoth x y z)
    : ¬ unites spirit father son := fun h => middle _ _ _ h source

/-- ST I. 37.1, arg. 4 Love of Love. -/
theorem treating_every_person_who_loves_as_the_source_of_personal_love_would_make_the_spirit_a_source
    (Person : Type)
    (spirit : Person)
    (loves : Person → Prop)
    (produces : Person → Person → Prop)
    (essential : loves spirit)
    (noFurther : ¬ (∃ p, produces spirit p))
    : ¬ (∀ p, loves p → (∃ x, produces p x)) := fun all => noFurther (all spirit essential)

/-- ST I. 37.1, s. c. Gregory’s Pentecost homily. -/
theorem the_fire_at_pentecost_signifies_a_change_of_affection_in_the_disciples_who_receive_the_spirit
    (Kind : Type)
    (fire heart : Kind)
    (visible kindled : Kind → Prop)
    (signifies : Kind → Kind → Prop)
    (outward : visible fire)
    (inward : kindled heart ∧ ¬ visible heart)
    (sign : signifies fire heart)
    : (signifies fire heart ∧ kindled heart) ∧ fire ≠ heart := ⟨⟨sign,inward.1⟩,fun h => inward.2 (h ▸ outward)⟩

/-- ST I. 37.1, s. c. The inference in the sermon. -/
theorem gregory_identifies_the_spirit_as_love_while_johns_condition_links_loving_with_keeping_the_word
    (Person : Type)
    (hearer : Person)
    (professes loves keeps : Person → Prop)
    (claim : professes hearer)
    (lacks : ¬ keeps hearer)
    (test : ∀ x, loves x → keeps x)
    : (professes hearer ∧ ¬ loves hearer) ∧ ¬ (∀ x, professes x → loves x) := by
  have n : ¬ loves hearer := fun h => lacks (test _ h)
  exact ⟨⟨claim,n⟩,fun all => n (all _ claim)⟩

/-- ST I. 37.1, co. How the beloved is in the lover. -/
theorem self_identity_the_object_as_understood_and_the_object_as_loved_supply_three_respects_of_self_presence
    (Person : Type)
    (self : Person)
    (understands loves presentToMind presentToWill : Person → Person → Prop)
    (acts : understands self self ∧ loves self self)
    (mental : ∀ x y, understands x y → presentToMind y x)
    (affective : ∀ x y, loves x y → presentToWill y x)
    : (presentToMind self self ∧ presentToWill self self) ∧ (∃ x, presentToMind x self ∧ presentToWill x self) := by
  have m := mental _ _ acts.1
  have w := affective _ _ acts.2
  exact ⟨⟨m,w⟩,self,m,w⟩

/-- ST I. 37.1, co. The vocabulary of intellect and will. -/
theorem one_can_refer_to_the_beloved_without_naming_the_relation_of_an_impression_to_its_origin
    (Kind : Type)
    (act habit affection : Kind)
    (originates absolute : Kind → Prop)
    (ordinary : absolute act ∧ absolute habit)
    (mode : ∀ x, absolute x → ¬ originates x)
    (product : originates affection)
    : affection ≠ act ∧ ¬ (∀ x, originates x → absolute x) := by
  have d := knowing_as_an_immanent_act_and_the_concept_formed_in_knowing_have_different_relations_to_origin Kind act habit affection originates absolute ordinary mode product
  exact ⟨d.1,fun all => mode _ (all _ product) product⟩

/-- ST I. 37.1, co. Object, origin and product. -/
theorem essential_love_personal_love_and_the_notional_act_are_distinguished_by_their_correlates
    (Person : Type)
    (father spirit beloved : Person)
    (loves produces : Person → Person → Prop)
    (essential : loves spirit beloved)
    (origin : produces father spirit)
    (noSelf : ¬ produces spirit spirit)
    : (loves spirit beloved ∧ (∃ x, produces x spirit)) ∧ ¬ (∀ x, loves x beloved → produces x spirit) := ⟨⟨essential,father,origin⟩,fun h => noSelf (h spirit essential)⟩

/-- ST I. 37.1, ad 1 The next paragraph of Augustine. -/
theorem augustines_common_charity_and_his_proper_title_have_different_bearers_under_the_two_readings
    (Person : Type)
    (father son spirit : Person)
    (charity title : Person → Prop)
    (common : ∀ p, charity p)
    (personal : ∀ p, title p ↔ p = spirit)
    (distinction : father ≠ spirit ∧ son ≠ spirit)
    : (charity father ∧ ¬ title father) ∧ title spirit ∧ ¬ (∀ p, charity p ↔ title p) := by
  have h := the_two_predicates_taken_distributively_and_the_single_personal_title_have_different_extensions Person father son spirit charity charity title (fun p => ⟨common p,common p⟩) personal distinction
  exact ⟨⟨h.1.1,h.1.2.2⟩,h.2.2,fun all => h.1.2.2 ((all _).mp h.1.1)⟩

/-- ST I. 37.1, ad 2 A relation that remains in its subject. -/
theorem an_affection_can_belong_to_the_lover_while_really_referring_to_someone_else
    (Kind Person : Type)
    (affection : Kind)
    (lover beloved : Person)
    (bearer referent : Kind → Person)
    (subject : bearer affection = lover)
    (object : referent affection = beloved)
    (distinct : lover ≠ beloved)
    : bearer affection ≠ referent affection ∧ ¬ (∀ a, bearer a = referent a) := by
  have n : bearer affection ≠ referent affection := fun e => distinct (subject.symm.trans (e.trans object))
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 37.1, ad 3 In the middle in one respect. -/
theorem mutual_love_can_be_a_bond_between_two_subjects_while_its_origin_is_from_both
    (Person : Type)
    (father son spirit : Person)
    (loveBy : Person → Person → Person)
    (bond : Person → Person → Person → Prop)
    (fromSource : Person → Person → Prop)
    (outgoing : loveBy father son = spirit)
    (returning : loveBy son father = spirit)
    (concord : ∀ p x y, loveBy x y = p → loveBy y x = p → bond p x y)
    (origin : fromSource spirit father ∧ fromSource spirit son)
    : (bond spirit father son ∧ fromSource spirit father ∧ fromSource spirit son) ∧ ¬ (∀ x y z, bond x y z → ¬ fromSource x y) := by
  have h := Lombard.the_same_personal_love_can_ground_the_concord_of_father_and_son father son spirit loveBy bond outgoing returning concord
  exact ⟨⟨h.1,origin⟩,fun all => all _ _ _ h.1 origin.1⟩

/-- ST I. 37.1, ad 4 The Son’s knowledge and the Spirit’s love. -/
theorem the_spirit_loves_by_the_common_nature_without_originating_another_personal_love
    (Person Kind : Type)
    (father spirit : Person)
    (nature : Person → Kind)
    (loves : Kind → Prop)
    (spirates : Person → Prop)
    (unity : nature father = nature spirit)
    (love : loves (nature father))
    (active : spirates father)
    (proceeds : ¬ spirates spirit)
    : (loves (nature spirit) ∧ ¬ spirates spirit) ∧ ¬ (∀ p, loves (nature p) → spirates p) := by
  have h := the_son_is_intelligent_by_the_common_nature_without_begetting_a_further_word Person Kind father spirit nature loves spirates unity love active proceeds
  exact ⟨⟨h.1,proceeds⟩,h.2.2⟩

end Aquinas.Prima
