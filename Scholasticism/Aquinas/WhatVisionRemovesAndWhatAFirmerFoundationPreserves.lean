import Scholasticism.Aquinas.MoralVirtuesInGlory
import Scholasticism.Aquinas.AngelicKnowledge

namespace Aquinas.WhatVisionRemovesAndWhatAFirmerFoundationPreserves

/-- I-II.67.3 arg. 1 and ad 1. The faith/science comparison by dignity
of the object does not transfer compatibility with vision. -/
theorem an_order_of_objects_does_not_transfer_compatibility_with_vision :
    ∃ (nobility : Bool → Nat) (compatible : Bool → Prop),
      nobility false < nobility true ∧ compatible false ∧ ¬ compatible true ∧
      ¬ (∀ x y, nobility x < nobility y → compatible x → compatible y) := by
  exact ⟨fun faith => if faith then 2 else 1, (· = false), by decide, rfl,
    Bool.noConfusion, fun all => Bool.noConfusion (all false true (by decide) rfl)⟩

/-- I-II.67.3 arg. 2 and ad 2. The prior assent and the eventual vision
can both perform the cognitive office of a foundation. The constitutive
condition of not seeing ceases while the founded work still has support. -/
theorem a_foundation_in_knowledge_can_survive_the_cessation_of_unseen_assent
    {S : Type} (way glory : S) (faith sees knows supported : S → Prop)
    (believes : faith way) (sight : sees glory) (obscure : ∀ s, faith s → ¬ sees s)
    (assent : ∀ s, faith s → knows s) (intuitive : ∀ s, sees s → knows s)
    (foundation : ∀ s, knows s → supported s) :
    (supported way ∧ supported glory) ∧ ¬ faith glory :=
  ⟨⟨foundation way (assent way believes), foundation glory (intuitive glory sight)⟩,
    fun later => obscure glory later sight⟩

/-- I-II.67.3 co. A defining privation is inseparable from instances of
the kind. Sleep, by contrast, can impede the use of reason without
changing the kind of the sleeper. -/
theorem removal_of_an_essential_privation_and_waking_from_sleep_have_different_consequences
    {S : Type} (earlier later : S) (kind lacks : S → Prop)
    (definition : ∀ s, kind s → lacks s) (removed : ¬ lacks later)
    (human usesReason : S → Prop) (sleeper : human earlier ∧ ¬ usesReason earlier)
    (awakened : human later ∧ usesReason later) :
    ¬ kind later ∧ (human earlier ∧ human later) ∧ ¬ (∀ s, human s → usesReason s) :=
  ⟨fun stays => removed (definition later stays), ⟨sleeper.1, awakened.1⟩,
    fun all => sleeper.2 (all earlier sleeper.1)⟩

/-- I-II.67.3 arg. 3 and co. In angelic knowledge the same creature
can be known under its exemplar in the Word and in its created nature. -/
theorem morning_and_evening_can_concern_one_creature_under_distinct_respects
    {A O : Type} (creature : A) (inWord createdNature : O)
    (origin realization morning evening : A → O → Prop)
    (source : origin creature inWord) (realized : realization creature createdNature)
    (first : ∀ a o, origin a o → morning a o) (second : ∀ a o, realization a o → evening a o)
    (different : inWord ≠ createdNature) :
    ∃ a b, a ≠ b ∧ morning creature a ∧ evening creature b := by
  have both := Prima.morning_and_evening_knowledge_of_one_creature
    A O creature inWord createdNature origin realization morning evening source realized first second
  exact ⟨inWord, createdNature, different, both⟩

/-- I-II.67.3 arg. 3 and co. The same person may have a probable reason
and a demonstration of one conclusion. In the distinction by medium,
a difference of grounds is sufficient to avoid contradiction. -/
theorem two_arguments_for_a_single_conclusion_need_not_be_one_and_the_same_ground :
    ∃ (supports : Bool → Unit → Prop) (conclusive : Bool → Prop),
      (supports false () ∧ ¬ conclusive false) ∧ (supports true () ∧ conclusive true) ∧
      ¬ (∀ a b c, supports a c → supports b c → a = b) :=
  ⟨fun _ _ => True, (· = true), ⟨True.intro, Bool.noConfusion⟩, ⟨True.intro,rfl⟩,
    fun all => Bool.noConfusion (all false true () True.intro True.intro)⟩

/-- I-II.67.3 s.c. and co. Firm assent distinguishes faith from opinion.
Its absence of vision distinguishes it from science. The vision of the
beatifying object in the same person therefore excludes faith in it. -/
theorem firm_assent_without_vision_cannot_be_the_beatified_subjects_vision
    {A O : Type} (faith sees enjoys firm opinion : A → O → Prop) (p : A) (g : O)
    (glory : enjoys p g) (vision : ∀ a o, enjoys a o → sees a o)
    (unseen : ∀ a o, faith a o → ¬ sees a o) (steadfast : ∀ a o, faith a o → firm a o)
    (hesitates : ∀ a o, opinion a o → ¬ firm a o) :
    (sees p g ∧ ¬ faith p g) ∧ (∀ a o, faith a o → ¬ opinion a o) := by
  have excluded := MoralVirtuesInGlory.faith_and_vision_exclude_each_other_for_the_same_object
    faith sees enjoys p g glory vision unseen
  exact ⟨⟨vision _ _ glory, excluded⟩,
    fun a o belief uncertain => hesitates a o uncertain (steadfast a o belief)⟩

end Aquinas.WhatVisionRemovesAndWhatAFirmerFoundationPreserves
