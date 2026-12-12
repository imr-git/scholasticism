import Scholasticism.Aquinas.BeingAwakeBeingAsleepAndFormingAnInteriorWord

namespace Aquinas.Prima

/-- ST I. 93.8, arg. 1 The object missing from a structural analogy. -/
theorem the_same_formal_order_of_thought_and_love_can_apply_to_thoughts_with_different_objects
    (Act Object : Type)
    (first second : Act)
    (stone god : Object)
    (intended : Act → Object)
    (hasWordAndLove : Act → Prop)
    (order : hasWordAndLove first ∧ hasWordAndLove second)
    (objects : intended first = stone ∧ intended second = god)
    (distinct : stone ≠ god)
    : (hasWordAndLove first ∧ hasWordAndLove second) ∧ intended first ≠ intended second ∧ ¬ (∀ x y, hasWordAndLove x → hasWordAndLove y → intended x = intended y) := by
  have diff : intended first ≠ intended second := fun e => distinct (objects.1.symm.trans (e.trans objects.2))
  exact ⟨order,diff,fun rule => diff (rule _ _ order.1 order.2)⟩

/-- ST I. 93.8, arg. 2 Augustine’s search in the whole mind. -/
theorem an_inquiry_into_one_undivided_mind_does_not_distribute_the_proper_image_over_each_of_its_offices
    (Office Mind : Type)
    (temporal eternal : Office)
    (mind : Mind)
    (bearer : Office → Mind)
    (looksToEternal : Office → Prop)
    (same : bearer temporal = mind ∧ bearer eternal = mind)
    (roles : ¬ looksToEternal temporal ∧ looksToEternal eternal)
    : (bearer temporal = bearer eternal ∧ temporal ≠ eternal) ∧ ¬ (∀ x y, bearer x = bearer y → (looksToEternal x ↔ looksToEternal y)) := by
  have eq := same.1.trans same.2.symm
  exact ⟨⟨eq,fun e => roles.1 (e ▸ roles.2)⟩,fun every => roles.1 ((every _ _ eq).mpr roles.2)⟩

/-- ST I. 93.8, arg. 3 Grace and the aptitude toward God. -/
theorem the_need_of_grace_for_a_meritorious_act_does_not_remove_the_underlying_natural_capacity
    (Person : Type)
    (subject : Person)
    (capacity grace merits : Person → Prop)
    (mind : capacity subject)
    (absence : ¬ grace subject)
    (gift : ∀ x, merits x → grace x)
    : (capacity subject ∧ ¬ merits subject) ∧ ¬ (∀ x, capacity x → merits x) := by
  have no : ¬ merits subject := fun m => absence (gift _ m)
  exact ⟨⟨mind,no⟩,fun every => no (every _ mind)⟩

/-- ST I. 93.8, arg. 4 The things seen in glory. -/
theorem a_temporal_thing_can_be_known_in_glory_without_itself_becoming_the_divine_object_in_which_it_is_seen
    (Object : Type)
    (event god : Object)
    (seenIn : Object → Object → Prop)
    (temporal : Object → Prop)
    (vision : seenIn event god)
    (created : temporal event)
    (immutable : ¬ temporal god)
    : (seenIn event god ∧ event ≠ god) ∧ ¬ (∀ x y, seenIn x y → (temporal x ↔ temporal y)) := by
  exact ⟨⟨vision,fun e => immutable (e ▸ created)⟩,fun every => immutable ((every _ _ vision).mp created)⟩

/-- ST I. 93.8, s. c. Augustine’s explicit qualification. -/
theorem remembering_understanding_and_loving_oneself_do_not_identify_the_object_toward_which_the_created_mind_can_further_turn
    (Person Object : Type)
    (person : Person)
    (selfObject god : Object)
    (attends capable : Person → Object → Prop)
    (selfCase : attends person selfObject)
    (absent : ¬ attends person god)
    (ability : capable person god)
    : (attends person selfObject ∧ capable person god ∧ ¬ attends person god) ∧ selfObject ≠ god ∧ ¬ (∀ p, attends p selfObject → attends p god) := by
  exact ⟨⟨selfCase,ability,absent⟩,fun e => absent (e ▸ selfCase),fun all => absent (all _ selfCase)⟩

/-- ST I. 93.8, co. The stone and the horse. -/
theorem a_word_conceived_of_a_stone_and_one_conceived_of_a_horse_have_different_specific_objects_despite_a_common_process_of_formation
    (Word Object : Type)
    (stoneWord horseWord : Word)
    (stone horse : Object)
    (about : Word → Object)
    (formed : Word → Prop)
    (two : about stoneWord = stone ∧ about horseWord = horse)
    (distinct : stone ≠ horse)
    (origin : formed stoneWord ∧ formed horseWord)
    : stoneWord ≠ horseWord ∧ (about stoneWord ≠ about horseWord) ∧ ¬ (∀ x y, formed x → formed y → about x = about y) := by
  have d : about stoneWord ≠ about horseWord := fun e => distinct (two.1.symm.trans (e.trans two.2))
  exact ⟨fun e => d (congrArg about e),d,fun all => d (all _ _ origin.1 origin.2)⟩

/-- ST I. 93.8, co. The mirror and the passage beyond self-regard. -/
theorem a_mind_attending_to_itself_as_an_image_can_reach_its_exemplar_indirectly_without_identifying_itself_with_god
    (Being : Type)
    (mind god : Being)
    (imageOf beholds indirect : Being → Being → Prop)
    (selfCase : beholds mind mind)
    (exemplar : imageOf mind god)
    (mirror : ∀ x y z, beholds x y → imageOf y z → indirect x z)
    (distinct : mind ≠ god)
    : (beholds mind mind ∧ indirect mind god) ∧ ¬ (∀ x y, indirect x y → x = y) := by
  have reached := self_knowledge_can_reach_the_exemplar_indirectly Being mind god imageOf beholds indirect selfCase exemplar mirror
  exact ⟨⟨selfCase,reached⟩,fun every => distinct (every _ _ reached)⟩

/-- ST I. 93.8, ad 1 Indexing the comparison by object. -/
theorem what_proceeds_and_from_what_it_proceeds_are_both_required_to_compare_a_human_word_with_divine_self_knowledge
    (Word Object : Type)
    (thought : Word)
    (horse god : Object)
    (object : Word → Object)
    (fromKnowledge suitable : Word → Prop)
    (origin : fromKnowledge thought)
    (subject : object thought = horse)
    (distinct : horse ≠ god)
    (criterion : ∀ w, suitable w → object w = god)
    : (fromKnowledge thought ∧ ¬ suitable thought) ∧ ¬ (∀ w, fromKnowledge w → suitable w) := by
  have no : ¬ suitable thought := fun h => distinct (subject.symm.trans (criterion _ h))
  exact ⟨⟨origin,no⟩,fun all => no (all _ origin)⟩

/-- ST I. 93.8, ad 2 Present faith and remembered faith. -/
theorem the_future_memory_of_having_believed_is_a_different_triad_from_contemplating_the_faith_one_presently_possesses
    (Time : Type)
    (journey glory : Time)
    (faith remembersPast : Time → Prop)
    (pilgrim : faith journey)
    (vision : ¬ faith glory)
    (recollection : remembersPast glory)
    : (faith journey ∧ remembersPast glory ∧ ¬ faith glory) ∧ journey ≠ glory ∧ ¬ (∀ t, remembersPast t → faith t) := by
  exact ⟨⟨pilgrim,recollection,vision⟩,fun e => vision (e ▸ pilgrim),fun all => vision (all _ recollection)⟩

/-- ST I. 93.8, ad 3 The scope of nature and of merit. -/
theorem the_retained_capacity_for_god_can_be_present_in_a_mind_that_lacks_actual_use_or_meritorious_love
    (Person : Type)
    (unable unjust just : Person)
    (capable exercises meritorious : Person → Prop)
    (nature : ∀ x, capable x)
    (cases1 : ¬ exercises unable ∧ ¬ meritorious unjust ∧ meritorious just)
    : (capable unable ∧ ¬ exercises unable) ∧ (capable unjust ∧ ¬ meritorious unjust) ∧ (capable just ∧ meritorious just) ∧ unjust ≠ just := by
  exact ⟨⟨nature _,cases1.1⟩,⟨nature _,cases1.2.1⟩,⟨nature _,cases1.2.2⟩,fun e => cases1.2.1 (e ▸ cases1.2.2)⟩

/-- ST I. 93.8, ad 4 Seeing temporal things in God. -/
theorem a_changeable_thing_can_be_seen_through_its_unchanging_reason_in_the_word_without_becoming_unchangeable_in_itself
    (Object : Type)
    (event reason : Object)
    (immutable : Object → Prop)
    (seenThrough : Object → Object → Prop)
    (effect : ¬ immutable event)
    (model : immutable reason)
    (vision : seenThrough event reason)
    : (seenThrough event reason ∧ immutable reason ∧ ¬ immutable event) ∧ event ≠ reason ∧ ¬ (∀ x y, seenThrough x y → immutable y → immutable x) := by
  exact ⟨⟨vision,model,effect⟩,fun e => effect (e ▸ model),fun each => effect (each _ _ vision model)⟩

end Aquinas.Prima
