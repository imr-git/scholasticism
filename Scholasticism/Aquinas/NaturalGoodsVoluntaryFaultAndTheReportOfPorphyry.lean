import Scholasticism.Aquinas.TheClaimToDivineLikenessAndTwoWaysOfSeekingTheLastEnd
import Scholasticism.Lombard.FirstEvilAndPrivationArguments

namespace Aquinas.Prima

/-- ST I. 63.4, arg. 1 What Porphyry reports to Anebo. -/
theorem a_kind_of_spirit_essentially_disposed_to_deceive_would_be_naturally_evil_if_deceit_were_already_a_fault_of_its_nature
    (Person : Type)
    (deceivingKind naturallyDeceives naturallyEvil : Person → Prop)
    (hypothesis : ∃ p, deceivingKind p)
    (nature : ∀ p, deceivingKind p → naturallyDeceives p)
    (evaluation : ∀ p, naturallyDeceives p → naturallyEvil p)
    : ∃ p, deceivingKind p ∧ naturallyEvil p := by
  obtain ⟨p,h⟩ := hypothesis
  exact ⟨p,h,evaluation _ (nature _ h)⟩

/-- ST I. 63.4, arg. 2 The word natural in Wisdom. -/
theorem wisdoms_description_of_some_human_beings_reaches_angelic_nature_only_if_an_innate_fault_transfers_between_created_kinds
    (Kind : Type)
    (human angel : Kind)
    (creature admitsNaturalFault : Kind → Prop)
    (created : creature human ∧ creature angel)
    (interpretation : admitsNaturalFault human)
    (transfer : ∀ x y, creature x → creature y → admitsNaturalFault x → admitsNaturalFault y)
    : admitsNaturalFault human ∧ admitsNaturalFault angel := by
  exact ⟨interpretation,transfer _ _ created.1 created.2 interpretation⟩

/-- ST I. 63.4, arg. 3 The fox and the wolf. -/
theorem the_fox_and_wolf_supply_examples_of_inborn_conduct_while_an_inference_to_inborn_moral_fault_requires_a_further_evaluation
    (Person Kind : Type)
    (fox wolf : Person)
    (craft rapacity : Kind)
    (created : Person → Prop)
    (characteristic calledVicious : Person → Kind → Prop)
    (creatures : created fox ∧ created wolf)
    (examples : characteristic fox craft ∧ characteristic wolf rapacity)
    (moralLabel : calledVicious fox craft ∧ calledVicious wolf rapacity)
    : (∃ p k, created p ∧ characteristic p k ∧ calledVicious p k) ∧ (∃ p, created p ∧ characteristic p rapacity) := by
  exact ⟨⟨fox,craft,creatures.1,examples.1,moralLabel.1⟩,⟨wolf,creatures.2,examples.2⟩⟩

/-- ST I. 63.4, s. c. Dionysius on a loss of angelic virtue. -/
theorem the_evil_of_a_fallen_spirit_as_a_loss_of_its_proper_exercise_presupposes_a_good_nature_to_undergo_the_loss
    (Person : Type)
    (fallen : Person)
    (natureGood privation wicked : Person → Prop)
    (fault : wicked fallen)
    (corruption : ∀ p, wicked p → privation p)
    (subject : ∀ p, privation p → natureGood p)
    : (natureGood fallen ∧ privation fallen) ∧ ¬ (∀ p, wicked p → ¬ natureGood p) := by
  have h := Lombard.a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked fallen natureGood privation wicked fault corruption subject
  exact ⟨⟨h.1.1,corruption _ h.1.2⟩,h.2⟩

/-- ST I. 63.4, co. The incidental harm of fire. -/
theorem fire_can_naturally_seek_its_own_effect_and_consume_another_thing_without_having_destruction_as_its_natural_object
    (Kind : Type)
    (heating destruction : Kind)
    (sought followsEffect : Kind → Prop)
    (proper : sought heating)
    (accompanying : followsEffect destruction)
    (objects : heating ≠ destruction)
    (uniqueEnd : ∀ k, sought k → k = heating)
    : (sought heating ∧ followsEffect destruction) ∧ ¬ sought destruction ∧ ¬ (∀ k, followsEffect k → sought k) := by
  have n := fun h => objects (uniqueEnd _ h).symm
  exact ⟨⟨proper,accompanying⟩,n,fun all => n (all _ accompanying)⟩

/-- ST I. 63.4, co. The object of the intellectual appetite. -/
theorem the_intellectual_natures_orientation_to_good_under_its_universal_description_excludes_an_intrinsically_evil_nature
    (Person : Type)
    (spirit : Person)
    (demon intellect universalGood essentiallyEvil voluntarilyWrong : Person → Prop)
    (subject : demon spirit)
    (nature : ∀ p, demon p → intellect p)
    (object : ∀ p, intellect p → universalGood p)
    (incompatibility : ∀ p, essentiallyEvil p → ¬ universalGood p)
    (fall : voluntarilyWrong spirit)
    : (universalGood spirit ∧ ¬ essentiallyEvil spirit) ∧ ¬ (∀ p, voluntarilyWrong p → essentiallyEvil p) := by
  have n := a_demon_is_not_evil_by_nature Person demon intellect universalGood essentiallyEvil nature object incompatibility spirit subject
  exact ⟨⟨object _ (nature _ subject),n⟩,fun all => n (all _ fall)⟩

/-- ST I. 63.4, ad 1 The force of Augustine’s qualification. -/
theorem reporting_the_hypothesis_of_an_inherently_deceitful_kind_leaves_open_the_reporters_assent_to_it
    (Person Kind : Type)
    (porphyry adherent : Person)
    (doctrine : Kind)
    (reports affirms : Person → Kind → Prop)
    (doubts : Person → Kind → Prop)
    (citation : reports porphyry doctrine)
    (hesitant : doubts porphyry doctrine)
    (unconfirmed : ∀ p k, doubts p k → ¬ affirms p k)
    (others : affirms adherent doctrine)
    : (reports porphyry doctrine ∧ ¬ affirms porphyry doctrine) ∧ porphyry ≠ adherent ∧ ¬ (∀ p k, reports p k → affirms p k) := by
  have n := unconfirmed _ _ hesitant
  exact ⟨⟨citation,n⟩,fun eq => n (eq ▸ others),fun all => n (all _ _ citation)⟩

/-- ST I. 63.4, ad 2 Custom as second nature. -/
theorem a_settled_habit_and_a_sensory_proclivity_are_two_grounds_for_natural_language_without_an_innately_evil_intellect
    (Kind : Type)
    (habit temperament : Kind)
    (settled sensitive calledNatural intellectualFault : Kind → Prop)
    (first : settled habit ∧ ¬ intellectualFault habit)
    (second : sensitive temperament ∧ ¬ intellectualFault temperament)
    (usage : ∀ k, settled k ∨ sensitive k → calledNatural k)
    : (calledNatural habit ∧ calledNatural temperament) ∧ ¬ (∀ k, calledNatural k → intellectualFault k) := by
  have h := usage _ (Or.inl first.1)
  exact ⟨⟨h,usage _ (Or.inr second.1)⟩,fun all => first.2 (all _ h)⟩

/-- ST I. 63.4, ad 3 What it is for a guard dog to do well. -/
theorem a_guard_dogs_welcome_to_its_owner_and_resistance_to_a_stranger_can_both_realize_the_same_protective_capacity
    (Person : Type)
    (owner stranger : Person)
    (welcomes repels : Person → Prop)
    (household : welcomes owner ∧ ¬ repels owner)
    (guarding : repels stranger)
    (restraint : ∀ p, repels p → ¬ welcomes p)
    : (welcomes owner ∧ ¬ welcomes stranger) ∧ owner ≠ stranger ∧ ¬ (∀ p, welcomes p) := by
  have n := restraint _ guarding
  exact ⟨⟨household.1,n⟩,fun eq => n (eq ▸ household.1),fun all => n (all _)⟩

end Aquinas.Prima
