import Scholasticism.Aquinas.AThingItsPerfectionAndTheOrderOfTheWhole

namespace Aquinas.Prima

/-- ST I. 26.1, arg. 1 Boethius’s collection of all goods. -/
theorem a_simple_being_lacks_beatitude_if_every_collection_of_goods_is_a_composition_of_parts
    (Kind : Type)
    (god : Kind)
    (happy complete composed : Kind → Prop)
    (definitionOfHappiness : ∀ x, happy x → complete x)
    (mereology : ∀ x, complete x → composed x)
    (simplicity : ¬ composed god)
    : ¬ happy god := fun h => simplicity (mereology _ (definitionOfHappiness _ h))

/-- ST I. 26.1, arg. 2 Reward as a condition of happiness. -/
theorem a_being_without_merit_could_not_be_happy_if_all_happiness_had_to_be_earned
    (Kind : Type)
    (god : Kind)
    (happy rewarded merits : Kind → Prop)
    (generalization : ∀ p, happy p → rewarded p)
    (priorMerit : ∀ p, rewarded p → merits p)
    (unearned : ¬ merits god)
    : ¬ happy god := fun h => unearned (priorMerit _ (generalization _ h))

/-- ST I. 26.1, s. c. The doxology in the letter. -/
theorem the_blessed_sovereign_in_first_timothy_instantiates_blessedness_without_another_sovereign_above_him
    (Kind : Type)
    (god sovereign : Kind)
    (blessed : Kind → Prop)
    (above : Kind → Kind → Prop)
    (title : sovereign = god)
    (witness : blessed sovereign)
    (unique : ∀ p, ¬ above p sovereign)
    : blessed god ∧ ¬ (∀ x, blessed x → (∃ p, above p x)) := by
  subst sovereign
  refine ⟨witness,?_⟩
  intro r
  obtain ⟨p,h⟩ := r _ witness
  exact unique _ h

/-- ST I. 26.1, co. An intellect that recognizes its own sufficiency. -/
theorem self_knowledge_and_the_absence_of_a_missing_due_good_establish_the_complete_good_of_an_intellectual_subject
    (Person Kind : Type)
    (god : Person)
    (highestGood : Kind)
    (understands : Person → Kind → Prop)
    (ownGood : Person → Kind)
    (lacks blessed : Person → Prop)
    (identity : ownGood god = highestGood)
    (selfKnowing : understands god highestGood)
    (fullness : ¬ lacks god)
    (happiness : ∀ p, understands p (ownGood p) → ¬ lacks p → blessed p)
    : blessed god ∧ understands god (ownGood god) := by
  have knows : understands god (ownGood god) := identity.symm ▸ selfKnowing
  have h := perfect_good_of_an_intellectual_nature Person Kind god understands ownGood lacks blessed knows fullness happiness
  exact ⟨h,knows⟩

/-- ST I. 26.1, ad 1 What completeness requires in a simple being. -/
theorem the_many_perfections_of_created_subjects_can_be_present_in_one_simple_first_cause
    (Person Kind : Type)
    (god : Person)
    (creature simple : Person → Prop)
    (causes : Person → Person → Prop)
    (hasGood eminent : Person → Kind → Prop)
    (perfection : Kind → Prop)
    (first : ∀ p, creature p → causes god p)
    (likeness : ∀ c p f, causes c p → hasGood p f → hasGood c f ∨ eminent c f)
    (examples : ∀ f, perfection f → (∃ p, creature p ∧ hasGood p f))
    (simplicity : simple god)
    : simple god ∧ (∀ f, perfection f → hasGood god f ∨ eminent god f) := by
  have h := perfections_present_in_first_cause Person Kind god creature causes hasGood eminent first likeness
  refine ⟨simplicity,?_⟩
  intro f g
  obtain ⟨p,c,hf⟩ := examples _ g
  exact h p f c hf

/-- ST I. 26.1, ad 2 Existing without generation and being happy without earning. -/
theorem being_the_term_of_generation_and_being_a_reward_are_relative_to_acquisition
    (Kind : Type)
    (god : Kind)
    (existsAsBeing generated happy rewarded merits : Kind → Prop)
    (underived : existsAsBeing god ∧ ¬ generated god)
    (good : happy god)
    (unearned : ¬ merits god)
    (wages : ∀ p, rewarded p → merits p)
    : ¬ (∀ p, existsAsBeing p → generated p) ∧ ¬ (∀ p, happy p → rewarded p) := ⟨fun r => underived.2 (r _ underived.1),fun r => unearned (wages _ (r _ good))⟩

/-- ST I. 26.2, arg. 1 Boethius on goodness and being. -/
theorem referring_goodness_to_being_excludes_an_intellectual_account_only_if_the_two_explanations_are_exclusive
    (Kind : Type)
    (happiness : Kind)
    (highestGood throughEssence throughIntellect : Kind → Prop)
    (object : highestGood happiness)
    (attribution : ∀ g, highestGood g → throughEssence g)
    (exclusive : ∀ g, throughEssence g → ¬ throughIntellect g)
    : throughEssence happiness ∧ ¬ throughIntellect happiness := by
  have h := attribution _ object
  exact ⟨h,exclusive _ h⟩

/-- ST I. 26.2, arg. 2 The will’s object. -/
theorem the_end_as_object_of_desire_determines_the_faculty_of_beatitude_only_under_an_identity_of_object_and_act
    (Kind : Type)
    (happiness : Kind)
    (ultimate desired actOfWill : Kind → Prop)
    (endGood : ultimate happiness)
    (appetite : ∀ g, ultimate g → desired g)
    (identification : ∀ g, desired g → actOfWill g)
    : desired happiness ∧ actOfWill happiness := by
  have h := appetite _ endGood
  exact ⟨h,identification _ h⟩

/-- ST I. 26.2, s. c. Job’s glory and the psalm’s promised vision. -/
theorem gregorys_self_enjoyment_and_augustines_vision_yield_the_intellectual_reading_through_a_further_bridge
    (Person Kind : Type)
    (god blessedPerson : Person)
    (divineGood : Kind)
    (enjoys sees : Person → Kind → Prop)
    (needsPraise : Person → Prop)
    (gregory : enjoys god divineGood ∧ ¬ needsPraise god)
    (augustine : sees blessedPerson divineGood)
    (analogy : ∀ p, enjoys p divineGood → sees blessedPerson divineGood → sees p divineGood)
    : sees god divineGood ∧ ¬ needsPraise god ∧ sees blessedPerson divineGood := ⟨analogy _ gregory.1 augustine,gregory.2,augustine⟩

/-- ST I. 26.2, co. The perfection of an intellectual nature. -/
theorem intellectual_operation_explains_beatitude_even_when_divine_understanding_is_identical_in_reality_with_divine_being
    (Person Kind : Type)
    (god : Person)
    (blessedness highest understanding being : Person → Kind)
    (endGood : blessedness god = highest god)
    (operation : ∀ p, highest p = understanding p)
    (simplicity : understanding god = being god)
    : blessedness god = understanding god ∧ blessedness god = being god := by
  have h := beatitude_considered_as_intellectual_act Person Kind god highest understanding being operation simplicity
  exact ⟨endGood.trans h.1,endGood.trans h.2⟩

/-- ST I. 26.2, ad 1 One reality considered under two concepts. -/
theorem sharing_a_referent_does_not_settle_under_which_sense_happiness_is_explained
    (Person Kind : Type)
    (god : Person)
    (essence intellect : Kind)
    (reference : Kind → Person)
    (sense : Kind → Kind)
    (synonymous : Kind → Kind → Prop)
    (first : reference essence = god)
    (second : reference intellect = god)
    (distinction : sense essence ≠ sense intellect)
    (synonymy : ∀ a c, synonymous a c → sense a = sense c)
    : reference essence = reference intellect ∧ ¬ synonymous essence intellect ∧ essence ≠ intellect := by
  have h := one_referent_diverse_conceptions Person Kind Kind god essence intellect reference sense synonymous first second distinction synonymy
  exact ⟨h.1,h.2,fun e => distinction (congrArg sense e)⟩

/-- ST I. 26.2, ad 2 The will at rest in a good already possessed. -/
theorem the_act_of_will_resting_in_happiness_presupposes_its_object_in_explanation
    (Kind : Type)
    (happiness rest vision : Kind)
    (priorInAccount : Kind → Kind → Prop)
    (objectivePriority : priorInAccount happiness rest)
    (strictness : ∀ x, ¬ priorInAccount x x)
    (alternatives : happiness = rest ∨ happiness = vision)
    : happiness ≠ rest ∧ happiness = vision := by
  have n : happiness ≠ rest := fun e => strictness _ (e ▸ objectivePriority)
  exact ⟨n,alternatives.resolve_left n⟩

end Aquinas.Prima
