import Scholasticism.Aquinas.MoralDelightCauses
import Scholasticism.Aquinas.MoralHatred
import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments

namespace Aquinas.WhenTearsAreBread

/-- I-II.32.4 s.c., ad 1. The psalm supplies tears as bread, while
the interpretation of bread as refreshment mediates the inference.
A two-step route can link grief and delight without a direct causal
claim under the aspect in which they are contraries. -/
theorem the_reading_of_tears_as_bread_can_mediate_between_grief_and_refreshment
    {E : Type} (grief tears refreshment : E) (produces refreshes direct : E → E → Prop)
    (weeping : produces grief tears) (bread : refreshes tears refreshment)
    (opposition : ¬ direct grief refreshment) :
    (∃ link, produces grief link ∧ refreshes link refreshment) ∧ ¬ direct grief refreshment :=
  ⟨⟨tears,weeping,bread⟩,opposition⟩

/-- I-II.32.4 co. In present grief over someone's absence, the grief
may call the beloved to mind. His absence and his presence to thought
can occasion sorrow and enjoyment at the same time. -/
theorem a_beloved_absent_in_fact_can_be_present_in_the_thought_aroused_by_grief
    {G : Type} (friend : G) (loved missing grieves remembers glad : G → Prop)
    (affection : loved friend) (away : missing friend)
    (loss : ∀ g, loved g → missing g → grieves g)
    (recall : ∀ g, grieves g → remembers g)
    (presence : ∀ g, loved g → remembers g → glad g) :
    grieves friend ∧ remembers friend ∧ glad friend ∧ ¬ (∀ g, glad g → ¬ missing g) := by
  have sorrow := loss _ affection away
  have memory := recall _ sorrow
  have joy := presence _ affection memory
  exact ⟨sorrow,memory,joy,fun all => all friend joy away⟩

/-- I-II.32.4 co., ad 2. The survivor can recognize the escape in
remembering an earlier danger without undergoing the original pain
again. Aquinas includes gratitude in the sentence he attributes to
Augustine. The Leonine margin points to Gregory, Moralia IV.36. -/
theorem one_can_remember_suffering_with_gratitude_without_suffering_it_again
    {E : Type} (e : E) (remembers escaped aware glad painNow grateful : E → Prop)
    (past : remembers e) (safe : escaped e) (healed : ¬ painNow e)
    (recognition : ∀ x, remembers x → escaped x → aware x)
    (relief : ∀ x, aware x → glad x) (thanks : ∀ x, aware x → grateful x) :
    glad e ∧ grateful e ∧ ¬ painNow e ∧ ¬ (∀ x, remembers x → painNow x) := by
  have joy := Aquinas.MoralDelightCauses.remembered_sorrow_can_cause_present_delight
    remembers escaped aware glad e past safe recognition relief
  exact ⟨joy, thanks e (recognition e past safe), healed, fun h => healed (h e past)⟩

/-- I-II.32.4 arg. 2, ad 2. A remembered pain can signify escape,
while a remembered pleasure can signify loss. Earlier affect alone
is insufficient to predict the affect occasioned by remembrance. -/
theorem recollecting_what_was_painful_can_gladden_and_recollecting_what_was_pleasant_can_grieve :
    ∃ (onceGlad nowGlad escaped lost : Bool → Prop),
      (¬ onceGlad false ∧ escaped false ∧ nowGlad false) ∧
      (onceGlad true ∧ lost true ∧ ¬ nowGlad true) ∧ ¬ (∀ x, nowGlad x ↔ onceGlad x) := by
  refine ⟨fun x => x = true, fun x => x = false, fun x => x = false, fun x => x = true,
    ⟨by decide,rfl,rfl⟩, ⟨rfl,rfl,by decide⟩, ?_⟩
  exact fun all => Bool.noConfusion ((all false).mp rfl)

/-- I-II.32.4 arg. 3, ad 3. Prior love accounts for what makes the
common obstacle hateful. Sharing that aversion may in turn occasion
an attachment between the two agents. The goods and orders differ. -/
theorem a_shared_aversion_can_occasion_friendship_while_each_hatred_presupposes_a_loved_good
    {P G : Type} (first second : P) (bad : G) (hates loves fitting : P → G → Prop)
    (obstructs : G → G → Prop) (bonds : P → P → Prop)
    (repels : ∀ p g, hates p g → ∃ z, obstructs g z ∧ fitting p z)
    (affection : ∀ p z, fitting p z → loves p z)
    (one : hates first bad) (two : hates second bad)
    (occasion : hates first bad → hates second bad → bonds first second) :
    (∃ g, loves first g ∧ obstructs bad g) ∧ (∃ g, loves second g ∧ obstructs bad g) ∧ bonds first second :=
  ⟨Aquinas.MoralHatred.hatred_presupposes_a_loved_good hates loves fitting obstructs first bad repels affection one,
   Aquinas.MoralHatred.hatred_presupposes_a_loved_good hates loves fitting obstructs second bad repels affection two,
   occasion one two⟩

/-- I-II.32.4 s.c. Being enjoyable and bringing about another enjoyable
event are different predicates. Leonine VI p. 226 gives the two
readings at the conclusion of the biblical argument. -/
theorem a_report_that_tears_cause_delight_does_not_alone_ascribe_delight_to_the_tears :
    ∃ (pleasant : Bool → Prop) (causes : Bool → Bool → Prop),
      causes false true ∧ pleasant true ∧ ¬ pleasant false ∧
      ¬ (∀ e f, causes e f → pleasant f → pleasant e) := by
  refine ⟨fun e => e = true, fun e f => e = false ∧ f = true, ⟨rfl,rfl⟩,rfl,by decide,?_⟩
  exact fun h => Bool.noConfusion (h false true ⟨rfl,rfl⟩ rfl)

/-- I-II.32.4 co. and Lombard IV.43.5. If one praises mercy by
recalling a deliverance and remains blessed in doing so, knowledge of
past misery excludes neither present peace nor the joy of gratitude. -/
theorem the_praise_of_mercy_can_preserve_knowledge_of_affliction_together_with_grateful_joy
    {P : Type} (saint : P) (praises remembers blessed afflicted thankful glad : P → Prop)
    (song : praises saint) (memory : ∀ p, praises p → remembers p)
    (glory : blessed saint) (peace : ∀ p, blessed p → ¬ afflicted p)
    (gratitude : ∀ p, praises p → remembers p → thankful p)
    (joy : ∀ p, thankful p → glad p) :
    remembers saint ∧ ¬ afflicted saint ∧ thankful saint ∧ glad saint := by
  have h := Lombard.remembered_misery_can_explain_praise_without_renewing_the_affliction
    saint praises remembers blessed afflicted song memory glory peace
  have thanks := gratitude _ song h.1
  exact ⟨h.1,h.2,thanks,joy _ thanks⟩

end Aquinas.WhenTearsAreBread
