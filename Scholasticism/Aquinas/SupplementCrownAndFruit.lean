import Scholasticism.Aquinas.SupplementThreeConditionsOfFruition

namespace Aquinas.Supplement

/-- ST Suppl. 96.1, arg. 1 Boethius on the perfect state. -/
theorem the_collection_of_all_goods_absorbs_the_added_crown_only_if_each_good_is_an_essential_constituent
    (Kind : Type)
    (crown : Kind)
    (heavenly essential : Kind → Prop)
    (reward : heavenly crown)
    (exhaustive : ∀ k, heavenly k → essential k)
    : essential crown := exhaustive _ reward

/-- ST Suppl. 96.1, arg. 2 More and less within one kind. -/
theorem difference_of_degree_alone_would_fail_to_distinguish_two_species_of_reward
    (Kind : Type)
    (counsel precept : Kind)
    (species grade : Kind → Nat)
    (sameKind : species counsel = species precept)
    (difference : grade precept < grade counsel)
    : species counsel = species precept ∧ grade counsel ≠ grade precept := ⟨sameKind,Ne.symm (Nat.ne_of_lt difference)⟩

/-- ST Suppl. 96.1, arg. 3 Charity and the wording of the objection. -/
theorem a_single_root_of_merit_yields_only_one_reward_if_no_other_respect_of_the_act_is_rewarded
    (Kind : Type)
    (rootReward golden : Kind)
    (reward fromRoot : Kind → Prop)
    (division : ∀ k, reward k → fromRoot k)
    (soleTitle : ∀ k, fromRoot k → k = rootReward)
    (identifies : rootReward = golden)
    : ∀ k, reward k → k = golden := fun k h => (soleTitle _ (division _ h)).trans identifies

/-- ST Suppl. 96.1, arg. 4 Gregory on the angelic orders. -/
theorem angels_sharing_every_kind_of_good_would_imply_the_same_of_humans_only_under_a_transfer_of_scope
    (Kind : Type)
    (humanReward angelReward shared : Kind → Prop)
    (assimilation : ∀ k, humanReward k → angelReward k)
    (gregory : ∀ k, angelReward k → shared k)
    : ∀ k, humanReward k → shared k := fun k h => gregory _ (assimilation _ h)

/-- ST Suppl. 96.1, arg. 5 A diminutive and works of counsel. -/
theorem calling_a_reward_lesser_would_be_inconsistent_with_ranking_it_above_the_common_reward_on_one_scale
    (extra common : Nat)
    (singleScale : common < extra)
    (diminutive : extra < common)
    : False := (Nat.lt_asymm singleScale) diminutive

/-- ST Suppl. 96.1, s. c. 1 A superimposed little crown. -/
theorem a_reward_granted_to_everyone_and_one_granted_only_to_some_have_different_extensions
    (Person : Type)
    (person : Person)
    (blessed common special : Person → Prop)
    (universality : ∀ p, blessed p → common p)
    (limited : blessed person ∧ ¬ special person)
    : ∃ p, common p ∧ ¬ special p := ⟨person,universality _ limited.1,limited.2⟩

/-- ST Suppl. 96.1, s. c. 2 The crown of the lawful contest. -/
theorem a_distinct_title_for_an_excellent_victory_supplies_a_special_crown_under_the_contest_analogy
    (Kind : Type)
    (act : Kind)
    (lawful exceptional specialCrown : Kind → Prop)
    (contest : lawful act ∧ exceptional act)
    (title : ∀ k, lawful k → exceptional k → specialCrown k)
    : specialCrown act := title _ contest.1 contest.2

/-- ST Suppl. 96.1, s. c. 3 Revelation 21 and the city. -/
theorem the_analogy_of_the_two_cities_transfers_the_principle_of_special_honors_only_for_a_corresponding_special_work
    (Kind : Type)
    (act : Kind)
    (honoredBelow counterpart honoredAbove : Kind → Prop)
    (earthly : honoredBelow act)
    (relation : counterpart act)
    (analogy : ∀ k, honoredBelow k → counterpart k → honoredAbove k)
    : honoredAbove act := analogy _ earthly relation

/-- ST Suppl. 96.1, co. Two titles and two objects of joy. -/
theorem one_work_can_be_referred_to_the_final_good_and_have_a_distinct_excellence_under_its_own_description
    (Kind : Type)
    (god victory : Kind)
    (directedTo rejoicesIn : Kind → Prop)
    (charity : directedTo god)
    (fruition : ∀ k, directedTo k → rejoicesIn k)
    (victoryJoy : rejoicesIn victory)
    (distinctObjects : god ≠ victory)
    : ∃ x y, x ≠ y ∧ rejoicesIn x ∧ rejoicesIn y := ⟨god,victory,distinctObjects,fruition _ charity,victoryJoy⟩

/-- ST Suppl. 96.1, co. The comparison with a coin owed. -/
theorem the_expanded_electronic_reply_rejects_identity_of_two_rewards_if_one_is_strictly_superadded_to_the_other
    (Kind : Type)
    (special common : Kind)
    (superadded : Kind → Kind → Prop)
    (gloss : superadded special common)
    (strict : ∀ k, ¬ superadded k k)
    : special ≠ common := fun h => strict _ (h ▸ gloss)

/-- ST Suppl. 96.1, ad 1 Necessary goods and a fitting addition. -/
theorem the_earlier_distinction_between_constituents_and_goods_ordered_to_happiness_allows_an_additional_ornament
    (Kind : Type)
    (crown : Kind)
    (orderedTo partOf : Kind → Prop)
    (ornament : orderedTo crown ∧ ¬ partOf crown)
    : ¬ (∀ k, orderedTo k → partOf k) := ordination_to_a_common_end_is_a_wider_relation_than_essential_constituency _ _ _ _ ornament

/-- ST Suppl. 96.1, ad 2 Counterexample to a single scale of merit. -/
theorem a_difference_in_the_type_of_work_does_not_fix_its_rank_by_charity
    (Person : Type)
    (keepsCounsel keepsPrecept : Person)
    (work charity : Person → Nat)
    (outward : work keepsPrecept < work keepsCounsel)
    (inward : charity keepsCounsel < charity keepsPrecept)
    : ¬ (∀ x y, work x < work y → charity x < charity y) := fun h => (Nat.lt_asymm inward) (h _ _ outward)

/-- ST Suppl. 96.1, ad 3 The first principle and its instrument. -/
theorem an_instrumental_contribution_to_merit_can_leave_room_for_a_reward_beside_the_one_from_charity
    (Kind : Type)
    (charity act : Kind)
    (principal instrumental : Kind → Prop)
    (first : principal charity)
    (instrument : instrumental act ∧ ¬ principal act)
    : charity ≠ act ∧ (∃ k, instrumental k) := ⟨fun h => instrument.2 (h ▸ first),⟨act,instrument.1⟩⟩

/-- ST Suppl. 96.1, ad 4 Another’s victory. -/
theorem sharing_anothers_joy_by_charity_does_not_make_the_observer_the_recipient_of_the_victors_crown
    (Person : Type)
    (observer victor : Person)
    (rejoices won crowned : Person → Prop)
    (communion : rejoices observer ∧ rejoices victor)
    (deeds : won victor ∧ ¬ won observer)
    (title : ∀ p, crowned p → won p)
    : rejoices observer ∧ ¬ crowned observer := ⟨communion.1,fun h => deeds.2 (title _ h)⟩

/-- ST Suppl. 96.1, ad 5 Why the added reward is called little. -/
theorem priority_of_the_end_over_what_is_ordered_to_it_yields_the_lesser_rank_under_the_articles_rule
    (common extra : Nat)
    (directedToEnd directedToMeans : Prop)
    (grounds : directedToEnd ∧ directedToMeans)
    (priority : directedToEnd → directedToMeans → extra < common)
    : extra < common := priority grounds.1 grounds.2

/-- ST Suppl. 96.2, arg. 1 The hundredfold fruit and virginity. -/
theorem one_meritorious_work_identifies_two_rewards_only_under_a_unique_reward_rule
    (Kind : Type)
    (fruit crown : Kind)
    (due : Kind → Prop)
    (sameWork : due fruit ∧ due crown)
    (uniqueness : ∀ x y, due x → due y → x = y)
    : fruit = crown := uniqueness _ _ sameWork.1 sameWork.2

/-- ST Suppl. 96.2, arg. 2 Augustine and the hundredfold fruit. -/
theorem two_rewards_due_to_the_same_classes_are_identical_only_if_recipient_extension_determines_reward_identity
    (Person Kind : Type)
    (fruit crown : Kind)
    (receives : Person → Kind → Prop)
    (scope : ∀ p, receives p fruit ↔ receives p crown)
    (identity : ∀ x y, (∀ p, receives p x ↔ receives p y) → x = y)
    : fruit = crown := identity _ _ scope

/-- ST Suppl. 96.2, arg. 3 Two broad classes of reward. -/
theorem identifying_every_accidental_reward_with_the_aureole_collapses_the_division_onto_a_single_added_kind
    (Kind : Type)
    (fruit crown : Kind)
    (essential added : Kind → Prop)
    (division : essential fruit ∨ added fruit)
    (notEssential : ¬ essential fruit)
    (exhaustive : ∀ k, added k → k = crown)
    : fruit = crown := division.elim (fun h => (notEssential h).elim) (exhaustive _)

/-- ST Suppl. 96.2, s. c. 1 Two divisions. -/
theorem a_difference_in_classification_can_distinguish_two_rewards_if_the_classes_are_exhaustive_and_exclusive
    (Kind : Type)
    (fruit crown : Kind)
    (classes : Kind → Nat)
    (differ : classes fruit ≠ classes crown)
    : fruit ≠ crown := fun h => differ (congrArg classes h)

/-- ST Suppl. 96.2, s. c. 2 The separating recipient. -/
theorem a_widows_fruit_without_a_special_crown_distinguishes_the_two_titles
    (Person : Type)
    (widow : Person)
    (receivesFruit receivesCrown : Person → Prop)
    (window : receivesFruit widow ∧ ¬ receivesCrown widow)
    : ¬ (∀ p, receivesFruit p ↔ receivesCrown p) := fun h => window.2 ((h _).mp window.1)

/-- ST Suppl. 96.2, co. The fruit of a planted word. -/
theorem the_divine_good_the_excellence_of_a_work_and_the_growth_of_its_agent_are_three_different_objects_of_joy
    (Kind : Type)
    (god victory growth : Kind)
    (finalGood excellentAct cultivatedState : Kind → Prop)
    (endState : finalGood god ∧ ¬ excellentAct god ∧ ¬ cultivatedState god)
    (deed : excellentAct victory ∧ ¬ cultivatedState victory)
    (disposition : cultivatedState growth)
    : god ≠ victory ∧ god ≠ growth ∧ victory ≠ growth := ⟨fun h => endState.2.1 (h ▸ deed.1),fun h => endState.2.2 (h ▸ disposition),fun h => deed.2 (h ▸ disposition)⟩

/-- ST Suppl. 96.2, ad 1 A single example with three grounds. -/
theorem different_aspects_of_one_work_can_support_three_titles_of_reward
    (Kind : Type)
    (act : Kind)
    (charity victory growth gold crown fruit : Kind → Prop)
    (oneAct : charity act ∧ victory act ∧ growth act)
    (finalEnd : ∀ k, charity k → gold k)
    (excellence : ∀ k, victory k → crown k)
    (disposition : ∀ k, growth k → fruit k)
    : gold act ∧ crown act ∧ fruit act := ⟨finalEnd _ oneAct.1,excellence _ oneAct.2.1,disposition _ oneAct.2.2⟩

/-- ST Suppl. 96.2, ad 2 The gloss on martyrdom. -/
theorem a_broad_hundredfold_recompense_need_not_carry_the_narrow_technical_title_of_fruit
    (Kind : Type)
    (martyrdom : Kind)
    (broad narrow : Kind → Prop)
    (gloss : broad martyrdom)
    (limitedSense : ¬ narrow martyrdom)
    : ¬ (∀ k, broad k → narrow k) := fun h => limitedSense (h _ gloss)

/-- ST Suppl. 96.2, ad 3 A proper inclusion. -/
theorem the_special_joy_of_a_victory_is_a_proper_subclass_of_the_accidental_rewards_once_a_distinct_fruit_is_admitted
    (Kind : Type)
    (fruit : Kind)
    (accidental aureole : Kind → Prop)
    (classification : ∀ k, aureole k → accidental k)
    (fruitCase : accidental fruit ∧ ¬ aureole fruit)
    : (∀ k, aureole k → accidental k) ∧ ¬ (∀ k, accidental k → aureole k) := ⟨classification,fun h => fruitCase.2 (h _ fruitCase.1)⟩

end Aquinas.Supplement
