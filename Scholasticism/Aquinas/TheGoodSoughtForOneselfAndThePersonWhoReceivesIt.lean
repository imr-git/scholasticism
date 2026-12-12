import Scholasticism.Aquinas.LoveOfTheEndAndChoiceOfGoodsForItsSake
import Scholasticism.Aquinas.TheGoodWilledAndItsBeneficiary

namespace Aquinas.Prima

/-- ST I. 60.3, arg. 1 End and means under one description. -/
theorem the_same_good_cannot_be_end_and_means_in_the_same_respect_under_the_objectors_exclusivity_premise
    (Person Kind : Type)
    (self : Person)
    (respect : Kind)
    (asEnd asMeans : Person → Kind → Prop)
    (endCase : asEnd self respect)
    (excludes : ∀ x r, asEnd x r → ¬ asMeans x r)
    : ¬ asMeans self respect ∧ ¬ (asEnd self respect ∧ asMeans self respect) := by
  have n := excludes _ _ endCase
  exact ⟨n,fun h => n h.2⟩

/-- ST I. 60.3, arg. 2 The uniting power. -/
theorem a_relation_defined_as_joining_previously_distinct_subjects_cannot_relate_a_subject_to_itself
    (Person : Type)
    (loves joins : Person → Person → Prop)
    (union : ∀ a b, loves a b → joins a b)
    (previouslyTwo : ∀ a b, joins a b → a ≠ b)
    : ∀ x, ¬ loves x x := by
  intro x l
  exact previouslyTwo _ _ (union _ _ l) rfl

/-- ST I. 60.3, arg. 3 The end of a movement. -/
theorem treating_every_movement_of_love_as_a_transition_to_another_subject_would_rule_out_both_claimed_modes_of_self_love
    (Person : Type)
    (natural elective towardAnother : Person → Person → Prop)
    (motion : ∀ a b, natural a b ∨ elective a b → towardAnother a b)
    (different : ∀ a b, towardAnother a b → a ≠ b)
    : ∀ x, ¬ natural x x ∧ ¬ elective x x := by
  intro x
  exact ⟨fun n => different _ _ (motion _ _ (Or.inl n)) rfl,fun e => different _ _ (motion _ _ (Or.inr e)) rfl⟩

/-- ST I. 60.3, s. c. The friend as another self. -/
theorem taking_one_own_good_as_a_pattern_for_friendship_requires_the_self_directed_relation_that_an_unrestricted_prohibition_denies
    (Person : Type)
    (agent friend : Person)
    (goodwill : Person → Person → Prop)
    (friendship : goodwill agent friend)
    (pattern : ∀ a b, goodwill a b → goodwill a a)
    : goodwill agent agent ∧ ¬ (∀ p, ¬ goodwill p p) := by
  have self := pattern _ _ friendship
  exact ⟨self,fun none => none _ self⟩

/-- ST I. 60.3, co. Knowledge as a good to possess. -/
theorem wanting_knowledge_for_oneself_preserves_the_distinction_between_a_subsistent_recipient_and_the_good_desired_for_that_recipient
    (Person Kind : Type)
    (learner : Person)
    (knowledge : Kind)
    (wills : Person → Kind → Person → Prop)
    (asGood : Person → Kind → Prop)
    (forWhom : Person → Person → Prop)
    (study : wills learner knowledge learner)
    (objectRule : ∀ a g b, wills a g b → asGood a g)
    (beneficiary : ∀ a g b, wills a g b → forWhom a b)
    : (asGood learner knowledge ∧ forWhom learner learner) ∧ (∃ g, wills learner g learner) := by
  have k := Aquinas.TheGoodWilledAndItsBeneficiary.willing_something_good_for_oneself_still_has_both_termini wills asGood forWhom learner knowledge study objectRule beneficiary
  exact ⟨⟨k.1,k.2.1⟩,k.2.2⟩

/-- ST I. 60.3, co. The ground for both kinds of self-love. -/
theorem natural_self_love_and_elective_self_love_can_concern_two_different_goods_desired_for_the_same_angel
    (Person Kind : Type)
    (angel : Person)
    (perfection chosenGift : Kind)
    (natural elected goodFor : Kind → Person → Prop)
    (wants : Person → Kind → Prop)
    (first : natural perfection angel)
    (second : elected chosenGift angel ∧ ¬ natural chosenGift angel)
    (inclination : ∀ g, natural g angel → wants angel g ∧ goodFor g angel)
    (choice : ∀ g, elected g angel → wants angel g ∧ goodFor g angel)
    : (wants angel perfection ∧ goodFor perfection angel) ∧ (wants angel chosenGift ∧ goodFor chosenGift angel) ∧ perfection ≠ chosenGift := by
  have k := self_love_in_natural_and_chosen_goods Person Kind angel natural elected goodFor wants inclination choice
  exact ⟨k _ (Or.inl first),k _ (Or.inr second.1),fun e => second.2 (e ▸ first)⟩

/-- ST I. 60.3, ad 1 The respect varies with the good. -/
theorem the_identity_of_the_beneficiary_does_not_make_the_natural_and_chosen_gifts_the_same_good
    (Person Kind : Type)
    (self : Person)
    (endAct meansAct : Kind)
    (recipient : Kind → Person)
    (gift : Kind → Kind)
    (one : recipient endAct = self ∧ recipient meansAct = self)
    (distinct : gift endAct ≠ gift meansAct)
    : recipient endAct = recipient meansAct ∧ endAct ≠ meansAct ∧ ¬ (∀ a b, recipient a = recipient b → gift a = gift b) := by
  have r := one.1.trans one.2.symm
  exact ⟨r,fun e => distinct (congrArg gift e),fun all => distinct (all _ _ r)⟩

/-- ST I. 60.3, ad 2 Unity and the derivation of union. -/
theorem self_unity_can_ground_a_union_with_someone_else_without_self_unity_itself_being_an_acquired_union
    (Person : Type)
    (lover friend : Person)
    (united : Person → Person → Prop)
    (bond : united lover friend)
    (acquisition : ∀ a b, united a b → a ≠ b)
    : lover ≠ friend ∧ ¬ united lover lover ∧ (∃ other, united lover other) := by
  exact ⟨acquisition _ _ bond,fun u => acquisition _ _ u rfl,friend,bond⟩

/-- ST I. 60.3, ad 3 Reflexive action. -/
theorem an_immanent_act_may_return_to_its_own_subject_without_requiring_two_subjects_of_the_act
    (Person Kind : Type)
    (self : Person)
    (gift : Kind)
    (ownForm : Person → Kind)
    (intelligible present knowsThrough : Kind → Person → Prop)
    (willsFor : Person → Kind → Person → Prop)
    (love : Person → Person → Prop)
    (nature : intelligible (ownForm self) self)
    (subsistence : present (ownForm self) self)
    (understanding : ∀ f a, intelligible f a → present f a → knowsThrough f a)
    (care : willsFor self gift self)
    (beneficiary : ∀ a g b, willsFor a g b → love a b)
    : knowsThrough (ownForm self) self ∧ love self self ∧ ¬ (∀ a b, love a b → a ≠ b) := by
  have k := an_immaterial_subsistent_form_knows_itself Person Kind self ownForm intelligible present knowsThrough nature subsistence understanding
  have l := beneficiary _ _ _ care
  exact ⟨k,l,fun ext => ext _ _ l rfl⟩

end Aquinas.Prima
