import Scholasticism.Aquinas.SharedBeingAndTheGoodnessOfCorporealCreatures

namespace Aquinas.Prima

/-- ST I. 65.2, arg. 1 The purpose expressed in Wisdom. -/
theorem creating_things_that_they_may_be_excludes_a_further_end_only_if_each_things_good_is_its_exclusive_end
    (Kind : Type)
    (body being goodness : Kind)
    (aimedAt : Kind → Kind → Prop)
    (wisdom : aimedAt body being)
    (objects : being ≠ goodness)
    (onlyOne : ∀ w x y, aimedAt w x → aimedAt w y → x = y)
    : aimedAt body being ∧ ¬ aimedAt body goodness := by
  exact ⟨wisdom,fun h => objects (onlyOne _ _ _ wisdom h)⟩

/-- ST I. 65.2, arg. 2 A higher created good. -/
theorem ordering_a_bodily_creature_to_a_higher_created_nature_excludes_its_divine_end_only_if_every_end_must_be_immediate
    (Kind : Type)
    (body spirit god : Kind)
    (nextEnd : Kind → Kind)
    (aimedAt : Kind → Kind → Prop)
    (rank : nextEnd body = spirit)
    (distinct : spirit ≠ god)
    (immediate : ∀ a e, aimedAt a e → nextEnd a = e)
    : ¬ aimedAt body god := by
  intro h
  exact distinct (rank.symm.trans (immediate _ _ h))

/-- ST I. 65.2, arg. 3 Equal treatment and unequal natures. -/
theorem an_inequality_in_first_gifts_requires_preceding_unequal_merits_only_after_a_rule_of_repayment_is_extended_to_original_institution
    (Person Kind : Type)
    (lower higher : Person)
    (allotment choice : Person → Kind)
    (merit : Person → Nat)
    (inequality : allotment lower ≠ allotment higher)
    (payment : ∀ p q, merit p = merit q → allotment p = allotment q)
    (voluntary : ∀ p q, choice p = choice q → merit p = merit q)
    : merit lower ≠ merit higher ∧ choice lower ≠ choice higher := by
  have m := fun e => inequality (payment _ _ e)
  exact ⟨m,fun e => m (voluntary _ _ e)⟩

/-- ST I. 65.2, s. c. Proverbs on the maker’s purpose. -/
theorem the_universal_scope_of_the_lords_work_for_himself_includes_a_corporeal_work_when_divine_goodness_is_its_ultimate_end
    (Kind : Type)
    (body : Kind)
    (made forHim aimsGoodness conscious : Kind → Prop)
    (work : made body)
    (proverb : ∀ x, made x → forHim x)
    (perfection : ∀ x, forHim x → aimsGoodness x)
    (material : ¬ conscious body)
    : (aimsGoodness body ∧ ¬ conscious body) ∧ ¬ (∀ x, aimsGoodness x → conscious x) := by
  have e := perfection _ (proverb _ work)
  exact ⟨⟨e,material⟩,fun all => material (all _ e)⟩

/-- ST I. 65.2, co. Why did God approve the creature?. -/
theorem genesis_conflicts_with_an_exclusively_penal_first_intention_once_its_judgment_of_goodness_is_read_as_a_reason_for_creation
    (Kind : Type)
    (creature itsGood anothersPenalty : Kind)
    (approved : Kind → Prop)
    (reason : Kind → Kind → Prop)
    (genesis : approved creature)
    (reading : ∀ c, approved c → reason c itsGood)
    (ends : itsGood ≠ anothersPenalty)
    : reason creature itsGood ∧ ¬ (∀ r, reason creature r → r = anothersPenalty) := by
  have g := reading _ genesis
  exact ⟨g,fun all => ends (all _ g)⟩

/-- ST I. 65.2, co. One sun or a hundred?. -/
theorem the_number_of_suns_would_follow_the_number_of_offenders_if_each_required_one_solar_body_and_no_further_sun_were_intended
    (countSuns : Nat → Nat)
    (emptyCase : countSuns 0 = 0)
    (oneEach : ∀ n, countSuns (n + 1) = countSuns n + 1)
    : (countSuns 1 = 1 ∧ countSuns 100 = 100) ∧ countSuns 1 ≠ countSuns 100 := by
  have big := (augustines_hundred_suns_follow_only_if_similar_prior_offenses_each_require_their_own_sun countSuns emptyCase oneEach).1
  have first : countSuns 1 = 1 := by simpa [emptyCase] using oneEach 0
  exact ⟨⟨first,big⟩,fun e => (by decide : (1:Nat) ≠ 100) (first.symm.trans (e.trans big))⟩

/-- ST I. 65.2, co. The scope of the reported view. -/
theorem an_assignment_of_different_bodies_to_prior_conditions_and_an_intended_good_of_the_material_universe_can_hold_together
    (Kind : Type)
    (allocation totality : Kind)
    (penal goodOfAll : Kind → Prop)
    (part : penal allocation)
    (order : goodOfAll totality)
    (purpose : ¬ penal totality)
    : (allocation ≠ totality ∧ goodOfAll totality) ∧ ¬ (∀ x, penal allocation → goodOfAll x → penal x) := by
  exact an_explanation_of_bodily_diversity_by_desert_need_not_make_punishment_the_only_end_of_the_entire_bodily_creation Kind allocation totality penal goodOfAll ⟨part,order⟩ purpose

/-- ST I. 65.2, co. Four levels of finality. -/
theorem the_good_of_each_operation_and_the_contribution_of_the_part_to_the_whole_can_have_one_further_end
    (Person Kind : Type)
    (body : Person)
    (act higher perfection god : Kind)
    (contribution : Person → Kind)
    (bodily : Person → Prop)
    (orderedTo : Kind → Kind → Prop)
    (perfectsWhole : Kind → Prop)
    (subject : bodily body)
    (itsAct : contribution body = act)
    (service : orderedTo act higher)
    (member : orderedTo higher perfection)
    (allParts : ∀ x, bodily x → perfectsWhole (contribution x))
    (finality : ∀ c, perfectsWhole c → orderedTo c god)
    : (orderedTo act higher ∧ orderedTo higher perfection) ∧ orderedTo act god := by
  have h := corporeal_creation_has_an_intended_final_good Person Kind god bodily contribution perfectsWhole orderedTo allParts finality body subject
  exact ⟨⟨service,member⟩,itsAct ▸ h⟩

/-- ST I. 65.2, co. Representation and attainment. -/
theorem representation_of_divine_goodness_by_a_body_and_rational_attainment_in_knowledge_and_love_are_distinct_ways_of_being_ordered_to_god
    (Person : Type)
    (body mind : Person)
    (represents rational knowsAndLoves ordered : Person → Prop)
    (images : represents body ∧ represents mind)
    (finality : ∀ x, represents x → ordered x)
    (special : knowsAndLoves mind)
    (requiresMind : ∀ x, knowsAndLoves x → rational x)
    (inanimate : ¬ rational body)
    : (ordered body ∧ ordered mind) ∧ knowsAndLoves mind ∧ ¬ knowsAndLoves body ∧ ¬ (∀ x, ordered x → knowsAndLoves x) := by
  have e := finality _ images.1
  have n := fun c => inanimate (requiresMind _ c)
  exact ⟨⟨e,finality _ images.2⟩,special,n,fun all => n (all _ e)⟩

/-- ST I. 65.2, ad 1 An end met through existence. -/
theorem a_creatures_being_can_be_willed_for_itself_and_as_a_representation_of_divine_goodness
    (Kind : Type)
    (creature : Kind)
    (intendedExists represents intentionForGoodness : Kind → Prop)
    (wisdom : intendedExists creature)
    (participation : intendedExists creature → represents creature)
    (ultimateReason : ∀ c, intendedExists c → represents c → intentionForGoodness c)
    : (intendedExists creature ∧ intentionForGoodness creature) ∧ ¬ (∀ c, intendedExists c → ¬ intentionForGoodness c) := by
  have h := ultimateReason _ wisdom (participation wisdom)
  exact ⟨⟨wisdom,h⟩,fun all => all _ wisdom h⟩

/-- ST I. 65.2, ad 2 Proximate and ultimate ends. -/
theorem an_immediate_end_in_the_service_of_a_spiritual_creature_can_convey_order_to_its_ultimate_good
    (Kind : Type)
    (body spirit god : Kind)
    (serves : Kind → Kind → Prop)
    (ultimate : Kind → Kind → Prop)
    (proximate : serves body spirit)
    (finalEnd : ultimate spirit god)
    (chain : ∀ a b c, serves a b → ultimate b c → ultimate a c)
    (distinction : spirit ≠ god)
    : (serves body spirit ∧ ultimate body god) ∧ spirit ≠ god := by
  exact ⟨⟨proximate,chain _ _ _ proximate finalEnd⟩,distinction⟩

/-- ST I. 65.2, ad 3 Equal stones, different positions. -/
theorem equal_stones_can_receive_different_positions_when_the_good_of_the_building_requires_distinct_places_before_any_merit
    (Kind : Type)
    (a b : Kind)
    (stoneKind position : Kind → Kind)
    (desert : Kind → Nat)
    (achievesPlan : Prop)
    (equalKinds : stoneKind a = stoneKind b)
    (antecedent : desert a = desert b)
    (whole : achievesPlan)
    (design : achievesPlan → position a ≠ position b)
    : (stoneKind a = stoneKind b ∧ position a ≠ position b) ∧ ¬ (∀ x y, position x ≠ position y → desert x ≠ desert y) := by
  have d := design whole
  exact ⟨⟨equalKinds,d⟩,fun all => all _ _ d antecedent⟩

end Aquinas.Prima
