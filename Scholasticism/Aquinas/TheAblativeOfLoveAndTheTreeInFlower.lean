import Scholasticism.Aquinas.TheActOfLovingAndTheLoveWhichProceeds

namespace Aquinas.Prima

/-- ST I. 37.2, arg. 1 An argument from begotten wisdom. -/
theorem the_objection_by_analogy_requires_equal_causal_readings_for_begotten_wisdom_and_proceeding_love
    (wisdom being generated made love : Prop)
    (simplicity : wisdom → being)
    (modes : being → generated ∨ made)
    (unbegotten : ¬ generated)
    (unmade : ¬ made)
    (analogy : love → wisdom)
    : ¬ wisdom ∧ ¬ love := by
  have h := Lombard.wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode wisdom being generated made simplicity modes unbegotten unmade
  exact ⟨h.2,fun d => h.2 (analogy d)⟩

/-- ST I. 37.2, arg. 2 The two branches of the objection. -/
theorem eliminating_both_readings_of_to_love_requires_a_different_parallel_for_each
    (essential notional love knowsBySon spiratesBySpirit : Prop)
    (senses : love → essential ∨ notional)
    (first : essential → knowsBySon)
    (second : notional → spiratesBySpirit)
    (judgments : ¬ knowsBySon ∧ ¬ spiratesBySpirit)
    : ¬ love := fun h => (senses h).elim (fun e => judgments.1 (first e)) (fun n => judgments.2 (second n))

/-- ST I. 37.2, arg. 3 Does self-love imply self-origination. -/
theorem identifying_the_beloved_with_the_product_of_the_notional_act_would_forbid_divine_self_love_in_that_sense
    (Person : Type)
    (father son : Person)
    (lovesBy produces : Person → Person → Prop)
    (singleLove : lovesBy father son → lovesBy father father)
    (transfer : ∀ p q, lovesBy p q → produces p q)
    (noSelf : ¬ produces father father)
    : ¬ lovesBy father father ∧ ¬ lovesBy father son := by
  have h : ¬ lovesBy father father := fun l => noSelf (transfer _ _ l)
  exact ⟨h,fun l => h (singleLove l)⟩

/-- ST I. 37.2, arg. 3 The creature as another object. -/
theorem classifying_every_reference_to_a_creature_as_exclusively_essential_would_exclude_a_personal_love_of_creatures
    (Kind : Type)
    (love : Kind)
    (reachesCreature essential personal : Kind → Prop)
    (object : reachesCreature love)
    (category : ∀ x, reachesCreature x → essential x)
    (exclusive : ∀ x, essential x → ¬ personal x)
    : essential love ∧ ¬ personal love := ⟨category _ object,exclusive _ (category _ object)⟩

/-- ST I. 37.2, s. c. The reciprocal construction in Augustine. -/
theorem augustines_two_directions_of_loving_have_one_personal_bond_distinct_from_either_lover
    (Person : Type)
    (father son spirit : Person)
    (loveBy : Person → Person → Person)
    (bond : Person → Person → Person → Prop)
    (outgoing : loveBy father son = spirit)
    (returning : loveBy son father = spirit)
    (concord : ∀ p x y, loveBy x y = p → loveBy y x = p → bond p x y)
    (persons : spirit ≠ father ∧ spirit ≠ son)
    : bond spirit father son ∧ (loveBy father son ≠ father ∧ loveBy son father ≠ son) := by
  have h := Lombard.the_same_personal_love_can_ground_the_concord_of_father_and_son father son spirit loveBy bond outgoing returning concord
  exact ⟨h.1,fun e => persons.1 (outgoing.symm.trans e),fun e => persons.2 (returning.symm.trans e)⟩

/-- ST I. 37.2, co. The question left by the Master. -/
theorem rejecting_an_exclusively_causal_ablative_does_not_discharge_lombards_open_question_about_the_qualified_claim
    (Kind : Type)
    (earlier fuller : Kind)
    (intrinsic throughSpirit onlySpirit explains : Kind → Prop)
    (own : intrinsic earlier)
    (witness : throughSpirit earlier)
    (excludes : ∀ x, onlySpirit x → ¬ intrinsic x)
    (reserve : ¬ explains earlier)
    (adequacy : ∀ x, explains x → throughSpirit x)
    (proposal : explains fuller)
    : (throughSpirit earlier ∧ ¬ onlySpirit earlier) ∧ earlier ≠ fuller ∧ throughSpirit fuller := by
  have h := Lombard.excluding_exclusive_dependence_on_the_spirit_does_not_complete_every_part_of_the_explanation earlier fuller intrinsic throughSpirit onlySpirit explains own witness excludes reserve adequacy proposal
  exact ⟨⟨h.1.1,h.1.2.1⟩,fun e => h.1.2.2 (e.symm ▸ proposal),h.2.1⟩

/-- ST I. 37.2, co. The first two reported explanations. -/
theorem the_retraction_of_an_exclusively_causal_reading_of_wisdom_is_insufficient_to_retract_every_use_of_love
    (Kind : Type)
    (essential notional : Kind)
    (entailsBorrowing condemned : Kind → Prop)
    (division : entailsBorrowing essential)
    (alternate : ¬ entailsBorrowing notional)
    (reading : ∀ x, condemned x ↔ entailsBorrowing x)
    : (condemned essential ∧ ¬ condemned notional) ∧ essential ≠ notional := by
  have n : ¬ condemned notional := fun h => alternate ((reading _).mp h)
  exact ⟨⟨(reading _).mpr division,n⟩,fun e => alternate (e ▸ division)⟩

/-- ST I. 37.2, co. Sign, form and formal effect. -/
theorem a_sign_of_mutual_love_and_an_intrinsic_form_which_causes_the_loving_have_different_directions_of_dependence
    (Kind : Type)
    (spirit act : Kind)
    (comesFrom : Kind → Kind → Prop)
    (signifies : Kind → Kind → Prop)
    (effect : comesFrom spirit act)
    (sign : ∀ x y, comesFrom x y → signifies x y)
    (priority : ¬ comesFrom act spirit)
    : signifies spirit act ∧ ¬ (∀ x y, signifies x y → comesFrom y x) := by
  have s := sign _ _ effect
  exact ⟨s,fun all => priority (all _ _ s)⟩

/-- ST I. 37.2, co. A form in the order of naming. -/
theorem the_wearers_garment_supplies_a_denomination_without_being_an_intrinsic_form_of_the_wearer
    (Kind Person : Type)
    (cloth : Kind)
    (wearer : Person)
    (wears denominates intrinsicForm : Kind → Person → Prop)
    (dress : wears cloth wearer)
    (use : ∀ x p, wears x p → denominates x p)
    (exterior : ¬ intrinsicForm cloth wearer)
    : denominates cloth wearer ∧ ¬ (∀ x p, denominates x p → intrinsicForm x p) := by
  have d := use _ _ dress
  exact ⟨d,fun all => exterior (all _ _ d)⟩

/-- ST I. 37.2, co. The agent named from an internal term of its act. -/
theorem flowers_can_denominate_a_flowering_tree_although_they_proceed_from_it_and_do_not_make_it_a_tree
    (Kind Person : Type)
    (tree : Person)
    (flower : Kind)
    (produces : Person → Kind → Prop)
    (term denominates intrinsic : Kind → Person → Prop)
    (growth : produces tree flower)
    (included : term flower tree)
    (rule : ∀ e p, produces p e → term e p → denominates e p)
    (external : ¬ intrinsic flower tree)
    : (denominates flower tree ∧ produces tree flower) ∧ ¬ (∀ x p, denominates x p → intrinsic x p) := by
  have d := rule _ _ growth included
  exact ⟨⟨d,growth⟩,fun all => external (all _ _ d)⟩

/-- ST I. 37.2, co. Apply the rule of flowering to notional love. -/
theorem the_produced_person_can_supply_the_ablative_of_notional_loving_without_giving_the_lovers_their_essential_love
    (Kind Person : Type)
    (source : Person)
    (spirit : Kind)
    (produces : Person → Kind → Prop)
    (term denominates causesAct : Kind → Person → Prop)
    (origin : produces source spirit)
    (specified : term spirit source)
    (denomination : ∀ e p, produces p e → term e p → denominates e p)
    (inherent : ¬ causesAct spirit source)
    : denominates spirit source ∧ ¬ causesAct spirit source ∧ produces source spirit := by
  have h := flowers_can_denominate_a_flowering_tree_although_they_proceed_from_it_and_do_not_make_it_a_tree Kind Person source spirit produces term denominates causesAct origin specified denomination inherent
  exact ⟨h.1.1,inherent,h.1.2⟩

/-- ST I. 37.2, ad 1 Wisdom and love as verbs. -/
theorem a_second_notional_use_of_loving_blocks_the_unrestricted_analogy_with_being_wise
    (Kind : Type)
    (essential notional : Kind)
    (wisdom loving : Kind → Prop)
    (wise : ∀ x, wisdom x ↔ x = essential)
    (additional : loving notional)
    (distinction : notional ≠ essential)
    : ¬ wisdom notional ∧ ¬ (∀ x, loving x → wisdom x) := by
  have n : ¬ wisdom notional := fun h => distinction ((wise _).mp h)
  exact ⟨n,fun all => n (all _ additional)⟩

/-- ST I. 37.2, ad 2 Flowering by flowers and producing by production. -/
theorem the_terms_flowering_and_producing_differ_in_whether_the_particular_product_enters_the_verb
    (Kind : Type)
    (flower produce : Kind)
    (specifies admitsTerm marksAction : Kind → Prop)
    (content : specifies flower ∧ ¬ specifies produce)
    (denominator : ∀ v, admitsTerm v ↔ specifies v)
    (activities : marksAction flower ∧ marksAction produce)
    : (admitsTerm flower ∧ ¬ admitsTerm produce) ∧ ¬ (∀ v, marksAction v → admitsTerm v) := by
  have n : ¬ admitsTerm produce := fun h => content.2 ((denominator _).mp h)
  exact ⟨⟨(denominator _).mpr content.1,n⟩,fun all => n (all _ activities.2)⟩

/-- ST I. 37.2, ad 3 The originating person and the beloved object. -/
theorem the_fathers_loving_himself_by_proceeding_love_requires_no_origination_of_the_father
    (Person : Type)
    (father spirit : Person)
    (produces refers : Person → Person → Prop)
    (origin : produces father spirit)
    (object : refers spirit father)
    (noSelf : ¬ produces father father)
    : (∃ p, produces father p ∧ refers p father) ∧ ¬ (∀ p x, produces father p → refers p x → produces father x) := ⟨⟨spirit,origin,object⟩,fun h => noSelf (h _ _ origin object)⟩

/-- ST I. 37.2, ad 3 What reference to creatures contributes. -/
theorem love_of_first_goodness_can_extend_to_creatures_without_making_them_a_source_of_the_proceeding_person
    (Person : Type)
    (spirit creature : Person)
    (participates refers originates : Person → Prop)
    (good : participates creature)
    (scope : ∀ p, participates p → refers p)
    (created : ¬ originates creature)
    (personal : originates spirit)
    : (refers creature ∧ spirit ≠ creature) ∧ ¬ (∀ p, refers p → originates p) := by
  have r := scope _ good
  exact ⟨⟨r,fun eq => created (eq ▸ personal)⟩,fun h => created (h _ r)⟩

end Aquinas.Prima
