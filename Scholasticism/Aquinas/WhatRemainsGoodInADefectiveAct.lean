import Scholasticism.Aquinas.BeingAndGoodness
import Scholasticism.Aquinas.MoralGoodness

namespace Aquinas.WhatRemainsGoodInADefectiveAct

/-- I–II.18.1 arg. 1. Dionysius traces the efficacy of even a deficient cause to what is good in it. Excluding every evil act requires the objector’s additional prohibition on bad actions arising from such power. -/
theorem excluding_defective_actions_from_good_causal_power_requires_a_further_premise {Deed : Type}
    (acts possessesGoodPower evilAct : Deed → Prop)
    (dionysius : ∀ a, acts a → possessesGoodPower a)
    (prohibition : ∀ a, possessesGoodPower a → ¬ evilAct a) :
    ∀ a, acts a → ¬ evilAct a := by
  exact fun a h => prohibition a (dionysius a h)

/-- I–II.18.1 co. The being of the living person and the actuality of the deed supply two qualified goods. Apply I.5.1 to the subject and I–II.18.1 to the act, allowing the features due to subjects and to actions to differ. -/
theorem a_living_subject_and_a_real_deed_can_each_lack_a_perfection_due_in_its_own_order {Circumstance Deed Power Subject : Type}
    (person : Subject)
    (a : Deed)
    (sight : Power)
    (measure : Circumstance)
    (alive existsSimply goodAsLiving completeLife : Subject → Prop)
    (duePower hasPower : Subject → Power → Prop)
    (actual goodAsAct goodAct : Deed → Prop)
    (dueCirc observed : Deed → Circumstance → Prop)
    (life : alive person)
    (being : ∀ x, alive x → existsSimply x)
    (vitalGood : ∀ x, alive x → goodAsLiving x)
    (personWhole : ∀ x, completeLife x → ∀ f, duePower x f → hasPower x f)
    (blind : duePower person sight ∧ ¬ hasPower person sight)
    (actGood : ∀ x, actual x → goodAsAct x)
    (actWhole : ∀ x f, goodAct x → dueCirc x f → observed x f)
    (performance : actual a)
    (owed : dueCirc a measure)
    (lack : ¬ observed a measure) :
    (existsSimply person ∧ goodAsLiving person ∧ ¬ completeLife person) ∧ (goodAsAct a ∧ ¬ goodAct a) := by
  have patient := Aquinas.BeingAndGoodness.a_substance_can_exist_without_qualification_while_still_awaiting_its_final_good person alive existsSimply duePower hasPower goodAsLiving completeLife life being vitalGood personWhole ⟨sight,blind⟩
  have deed := Aquinas.MoralGoodness.privation_and_goodness_in_a_respect actual goodAsAct goodAct dueCirc observed a measure actGood actWhole performance owed lack
  exact ⟨patient,deed⟩

/-- I–II.18.1 ad 1. What lacked every good would lack existence and power to act. A fully good cause would have no defect in the respect in question. The case in between is an actual deficient good. -/
theorem a_defective_cause_needs_some_good_to_act_and_may_fail_a_due_condition {Deed : Type}
    (act : Deed)
    (operates existsInAct goodInSomeRespect hasDefect goodWithoutQualification : Deed → Prop)
    (real : operates act)
    (operationPresupposesBeing : ∀ a, operates a → existsInAct a)
    (beingIsGood : ∀ a, existsInAct a → goodInSomeRespect a)
    (fault : hasDefect act)
    (integrity : ∀ a, goodWithoutQualification a → ¬ hasDefect a) :
    goodInSomeRespect act ∧ ¬ goodWithoutQualification act ∧ ¬ (∀ a, goodInSomeRespect a → goodWithoutQualification a) := by
  have good := beingIsGood _ (operationPresupposesBeing _ real)
  have lack : ¬ goodWithoutQualification act := fun h => integrity _ h fault
  exact ⟨good,lack,fun all => lack (all _ good)⟩

/-- I–II.18.1 arg. 2 and ad 2. The example grants a power of locomotion and a missing directive power. Aquinas’s stated case of stumbling is an exercise of the former in which a due orientation is lacking. -/
theorem having_the_power_to_walk_does_not_imply_having_every_power_that_directs_walking {Agent Power : Type}
    (walker : Agent)
    (locomotion vision : Power)
    (has directs : Agent → Power → Prop)
    (walks : Agent → Prop)
    (motor : has walker locomotion)
    (act : walks walker)
    (guide : directs walker vision)
    (blind : ¬ has walker vision) :
    locomotion ≠ vision ∧ (∃ x, walks x ∧ (∃ f, has x f) ∧ (∃ f, directs x f ∧ ¬ has x f)) := by
  exact ⟨fun same => blind (same ▸ motor), ⟨walker,act,⟨locomotion,motor⟩,⟨vision,guide,blind⟩⟩⟩

/-- I–II.18.1 arg. 3 and ad 3. The activity can have a per se effect through its natural power while the privation of due rational order contributes no such efficacy. Aquinas uses the example of generation from an adulterous union. -/
theorem an_act_can_cause_generation_in_one_respect_while_its_moral_disorder_does_not_generate {Aspect Deed Effect : Type}
    (union : Deed)
    (generative disorder : Aspect)
    (child : Effect)
    (directEffectBy : Deed → Aspect → Effect → Prop)
    (morallyDefective : Deed → Prop)
    (physical : directEffectBy union generative child)
    (rational : morallyDefective union)
    (privation : ¬ directEffectBy union disorder child) :
    generative ≠ disorder ∧ ¬ (∀ a, morallyDefective a → ¬ (∃ r e, directEffectBy a r e)) := by
  exact ⟨fun same => privation (same ▸ physical),fun rule => rule union rational ⟨generative,child,physical⟩⟩

/-- I–II.18.1 s.c. John 3:20 states a rule about people doing evil. The preceding verse describes actual evil deeds. Introducing that existential premise yields an actual deed and a doer who hates the light. -/
theorem the_deeds_reported_in_john_supply_an_instance_for_the_saying_about_light {Deed Person : Type}
    (does : Person → Deed → Prop)
    (evil : Deed → Prop)
    (hatesLight : Person → Prop)
    (precedingVerse : ∃ p a, does p a ∧ evil a)
    (saying : ∀ p a, does p a → evil a → hatesLight p) :
    ∃ p a, does p a ∧ evil a ∧ hatesLight p := by
  obtain ⟨p,a,h,e⟩ := precedingVerse
  exact ⟨p,a,h,e,saying p a h e⟩

/-- The universal saying by itself has a model in which its condition has no instances. -/
theorem the_saying_about_light_alone_does_not_force_an_evil_deed :
    ∃ (evil hatesLight : Unit → Prop),
      (∀ x, evil x → hatesLight x) ∧ ¬ (∃ x, evil x) :=
  ⟨fun _ => False, fun _ => False, fun _ h => h, fun ⟨_,h⟩ => h⟩

end Aquinas.WhatRemainsGoodInADefectiveAct
