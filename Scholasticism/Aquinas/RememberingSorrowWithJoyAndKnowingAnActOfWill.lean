import Scholasticism.Aquinas.ThinkingOfAStoneAndThinkingThatOneThinksOfIt

namespace Aquinas.Prima

/-- ST I. 87.4, arg. 1 Distinct powers in one subject. -/
theorem distinct_powers_can_have_one_bearer_leaving_open_the_intellectual_presence_of_an_act_of_will
    (Faculty Mind : Type)
    (will intellect : Faculty)
    (self : Mind)
    (bearer : Faculty → Mind)
    (distinct : will ≠ intellect)
    (source : bearer will = self)
    (cognition : bearer intellect = self)
    : (∃ f g, f ≠ g ∧ bearer f = bearer g) ∧ ¬ (∀ f g, f ≠ g → bearer f ≠ bearer g) := by
  have h := Lombard.distinct_faculties_can_belong_to_one_mind will intellect self bearer distinct source cognition
  exact ⟨h,fun all => all _ _ distinct (source.trans cognition.symm)⟩

/-- ST I. 87.4, arg. 2 The specificity of an act. -/
theorem different_formal_objects_can_apply_to_the_same_thing_as_understood_and_as_desirable
    (Thing : Type)
    (endGood : Thing)
    (knownAsTrue desiredAsGood : Thing → Prop)
    (objectCase : knownAsTrue endGood ∧ desiredAsGood endGood)
    : (∃ x, knownAsTrue x ∧ desiredAsGood x) ∧ ¬ (∀ x, knownAsTrue x → ¬ desiredAsGood x) := by
  exact ⟨⟨endGood,objectCase⟩,fun all => all _ objectCase.1 objectCase.2⟩

/-- ST I. 87.4, arg. 3 Augustine’s memory of sorrow. -/
theorem a_joyful_remembrance_of_an_earlier_sorrow_need_not_reproduce_the_original_affection
    (Time : Type)
    (before now : Time)
    (sad glad remembersSorrow : Time → Prop)
    (past : sad before)
    (recollection : glad now ∧ remembersSorrow now)
    (opposition : ∀ t, glad t → ¬ sad t)
    : (remembersSorrow now ∧ ¬ sad now) ∧ before ≠ now ∧ ¬ (∀ t, remembersSorrow t → sad t) := by
  have h := opposition _ recollection.1
  exact ⟨⟨recollection.2,h⟩,fun e => h (e ▸ past),fun all => h (all _ recollection.2)⟩

/-- ST I. 87.4, s. c. I understand that I will. -/
theorem understanding_that_one_wills_something_gives_an_intellectual_object_distinct_from_the_thing_willed
    (Item : Type)
    (endGood volition : Item)
    (wants knows : Item → Prop)
    (isActToward : Item → Item → Prop)
    (intention : wants endGood ∧ isActToward volition endGood)
    (reflection : knows volition)
    (distinction : volition ≠ endGood)
    : (∃ a g, knows a ∧ wants g ∧ isActToward a g ∧ a ≠ g) ∧ ¬ (∀ a g, knows a → isActToward a g → a = g) := by
  exact ⟨⟨volition,endGood,reflection,intention.1,intention.2,distinction⟩,fun all => distinction (all _ _ reflection intention.2)⟩

/-- ST I. 87.4, co. Rational appetite. -/
theorem the_inclination_following_an_understood_good_can_itself_be_known_by_the_intellectual_subject
    (Mind Act : Type)
    (mind : Mind)
    (choice : Act)
    (followsReason intelligiblyPresent apprehends : Mind → Act → Prop)
    (volition : followsReason mind choice)
    (mode : ∀ s a, followsReason s a → intelligiblyPresent s a)
    (access : ∀ s a, intelligiblyPresent s a → apprehends s a)
    : (apprehends mind choice ∧ intelligiblyPresent mind choice) ∧ (∃ a, followsReason mind a ∧ apprehends mind a) := by
  have h := a_rational_inclination_is_intelligible_to_its_subject Mind Act mind choice followsReason intelligiblyPresent apprehends volition mode access
  exact ⟨⟨h,mode _ _ volition⟩,⟨choice,volition,h⟩⟩

/-- ST I. 87.4, co. Two questions concerning an act of will. -/
theorem recognizing_that_one_now_wills_and_knowing_the_nature_of_willing_have_different_requirements
    (Stage : Type)
    (immediate studied : Stage)
    (perceivesVolition explainsVolition understandsPrinciple : Stage → Prop)
    (first : perceivesVolition immediate ∧ ¬ explainsVolition immediate)
    (later : explainsVolition studied)
    (consequence : ∀ s, explainsVolition s → understandsPrinciple s)
    : (perceivesVolition immediate ∧ understandsPrinciple studied) ∧ immediate ≠ studied ∧ ¬ (∀ s, perceivesVolition s → explainsVolition s) := by
  exact ⟨⟨first.1,consequence _ later⟩,fun e => first.2 (e.symm ▸ later),fun all => first.2 (all _ first.1)⟩

/-- ST I. 87.4, ad 1 Shared subject and intelligible source. -/
theorem the_same_person_can_know_an_act_of_one_faculty_by_another_when_the_act_has_an_intelligible_principle_in_that_person
    (Mind Faculty Act : Type)
    (will intellect : Faculty)
    (soul : Mind)
    (act : Act)
    (bearer : Faculty → Mind)
    (inPower : Act → Faculty → Prop)
    (intelligibleOrigin knows : Mind → Act → Prop)
    (single : bearer will = soul ∧ bearer intellect = soul)
    (voluntary : inPower act will)
    (origin : intelligibleOrigin soul act)
    (access : ∀ x f a, bearer f = x → inPower a f → intelligibleOrigin x a → knows x a)
    : (knows (bearer intellect) act ∧ inPower act will) ∧ bearer intellect = bearer will := by
  have h := access _ _ _ single.1 voluntary origin
  exact ⟨⟨single.2.symm ▸ h,voluntary⟩,single.2.trans single.1.symm⟩

/-- ST I. 87.4, ad 2 Reciprocal inclusion under different accounts. -/
theorem understanding_a_good_and_desiring_a_truth_defeat_a_division_of_their_objects_into_disjoint_classes
    (Respect : Type)
    (truth good : Respect)
    (knowable desirable : Respect → Prop)
    (understands longsFor : Respect → Respect → Prop)
    (intelligible : knowable good)
    (aim : desirable truth)
    (knowledge : ∀ k, knowable k → understands truth k)
    (inclination : ∀ k, desirable k → longsFor good k)
    : (understands truth good ∧ longsFor good truth) ∧ ¬ (∀ r, knowable r → ¬ understands truth r) := by
  have h := the_good_can_be_known_as_true_and_truth_itself_can_be_desired_as_the_intellects_good Respect truth good knowable desirable understands longsFor intelligible aim knowledge inclination
  exact ⟨h,fun all => all _ intelligible h.1⟩

/-- ST I. 87.4, ad 3 The principle in which a volition is known. -/
theorem an_affection_known_in_its_intellectual_principle_need_be_neither_a_bodily_image_nor_an_art_inhering_in_its_subject
    (Item : Type)
    (affection good : Item)
    (follows : Item → Item → Prop)
    (conceived knownByOrigin imageOfBody residentArt : Item → Prop)
    (origin : follows affection good ∧ conceived good)
    (reflection : ∀ a g, follows a g → conceived g → knownByOrigin a)
    (difference : ¬ imageOfBody affection ∧ ¬ residentArt affection)
    : knownByOrigin affection ∧ ¬ (∀ a, knownByOrigin a → imageOfBody a ∨ residentArt a) := by
  have h := reflection _ _ origin.1 origin.2
  exact ⟨h,fun all => (all _ h).elim difference.1 difference.2⟩

end Aquinas.Prima
