import Scholasticism.Aquinas.AngelicKnowledge
import Scholasticism.Aquinas.AngelicEnd
import Scholasticism.Aquinas.MoralLoveEffects

namespace Aquinas.TheOrderOfInquiryAboutAngels

/-- I.54, 56–57 prologues, read with I.57.5. The inquiry into objects reaches mysteries whose truth depends on divine will. An angel may receive one such disclosure and lack another. This yields two distinct limits, one concerning natural capacity and one concerning the extent of revelation. -/
theorem knowing_a_revealed_mystery_does_not_set_the_range_of_natural_angelic_knowledge {Mystery Subject : Type}
    (angel : Subject)
    (first other : Mystery)
    (natural given graced : Subject → Mystery → Prop)
    (hidden : ¬ natural angel first)
    (manifest : given angel first)
    (reception : ∀ a x, given a x → graced a x)
    (condition : ∀ a x, graced a x → given a x)
    (undisclosed : ¬ given angel other) :
    (graced angel first ∧ ¬ natural angel first) ∧ ¬ graced angel other ∧ first ≠ other := by
  obtain ⟨g,n⟩ := Aquinas.Prima.graced_disclosure_of_hidden_mysteries Subject Mystery angel first natural given graced hidden manifest reception
  exact ⟨⟨g,n⟩,fun h => undisclosed (condition _ _ h),fun eq => undisclosed (eq ▸ manifest)⟩

/-- I.59–60 prologues. The stated reason for treating love is its priority to the acts of appetite. Applying the proof of I–II.28.6 twice gives a loved end for each action. If the end is fixed throughout this inquiry, both acts have the same loved end while remaining distinct. -/
theorem several_elective_acts_can_derive_from_love_of_the_same_end {Act Good Subject : Type}
    (agent : Subject)
    (first second : Act)
    (endGood : Good)
    (acts : Subject → Act → Prop)
    (forEnd : Subject → Act → Good → Prop)
    (loved : Subject → Good → Prop)
    (one : acts agent first)
    (two : acts agent second)
    (distinct : first ≠ second)
    (finality : ∀ a b, acts a b → ∃ g, forEnd a b g)
    (affection : ∀ a b g, forEnd a b g → loved a g)
    (common : ∀ act g, forEnd agent act g → g = endGood) :
    (forEnd agent first endGood ∧ forEnd agent second endGood ∧ loved agent endGood) ∧ ¬ (∀ x y, forEnd agent x endGood → forEnd agent y endGood → x = y) := by
  obtain ⟨g,a,h⟩ := Aquinas.MoralLoveEffects.all_agency_has_a_loved_end acts forEnd loved agent first one finality affection
  obtain ⟨k,b,_⟩ := Aquinas.MoralLoveEffects.all_agency_has_a_loved_end acts forEnd loved agent second two finality affection
  have f := common first g a
  have s := common second k b
  have leftAct : forEnd agent first endGood := f ▸ a
  have rightAct : forEnd agent second endGood := s ▸ b
  exact ⟨⟨leftAct,rightAct,f ▸ h⟩,fun all => distinct (all _ _ leftAct rightAct)⟩

/-- I.61, 63–64 prologues read with I.64.1. The inquiry distinguishes created nature, its elevation, and fault and punishment. Aquinas distinguishes intact natural cognition, diminished disclosure of divine secrets, and the loss of affective cognition rooted in charity. -/
theorem loss_of_charity_and_limited_disclosure_leave_a_fallen_angels_natural_knowledge_intact {Mystery Subject : Type}
    (subject : Subject)
    (admitted withheld : Mystery)
    (fallen capacity science charity affective : Subject → Prop)
    (disclosed speculative : Subject → Mystery → Prop)
    (nature : ∀ x, fallen x → capacity x)
    (knowledge : ∀ x, capacity x → science x)
    (loss : ∀ x, fallen x → ¬ charity x)
    (friendship : ∀ x, affective x → charity x)
    (fault : fallen subject)
    (partialGift : disclosed subject admitted ∧ ¬ disclosed subject withheld)
    (receives : ∀ a m, speculative a m ↔ disclosed a m) :
    (science subject ∧ ¬ affective subject) ∧ speculative subject admitted ∧ ¬ speculative subject withheld ∧ admitted ≠ withheld := by
  obtain ⟨n,a⟩ := Aquinas.Prima.loss_of_charity_and_retention_of_natural_science Subject fallen capacity science charity affective nature knowledge loss friendship subject fault
  exact ⟨⟨n,a⟩,(receives _ _).2 partialGift.1,fun h => partialGift.2 ((receives _ _).1 h),fun h => partialGift.2 (h ▸ partialGift.1)⟩

end Aquinas.TheOrderOfInquiryAboutAngels
