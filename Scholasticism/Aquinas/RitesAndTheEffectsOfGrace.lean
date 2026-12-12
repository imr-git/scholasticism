import Scholasticism.Aquinas.MoralRitualReasons
import Scholasticism.Aquinas.MoralGraceDivisions
import Scholasticism.Aquinas.MoralMerit

namespace Aquinas.RitesAndTheEffectsOfGrace

/-- I–II.101–102 prologues and 102.2. Office determines which rites are under consideration. In a single sacrifice both the contemporary worship and its Christological signification can explain the rite. Counting its office cannot force a choice between these explanations. -/
theorem classifying_a_rite_by_its_office_leaves_both_its_historical_and_figurative_ends_available {Office Rite : Type}
    (offering : Rite)
    (office : Rite → Office)
    (sacrifice : Office)
    (worship figures literal figurative : Rite → Prop)
    (kind : office offering = sacrifice)
    (twoEnds : worship offering ∧ figures offering)
    (historical : ∀ r, worship r → literal r)
    (typological : ∀ r, figures r → figurative r) :
    (∃ r, office r = sacrifice ∧ literal r ∧ figurative r) ∧ ¬ (∀ r, office r = sacrifice → literal r → ¬ figurative r) := by
  obtain ⟨lit,fig⟩ := Aquinas.MoralRitualReasons.a_rite_can_admit_literal_and_figurative_reasons worship figures literal figurative offering twoEnds historical typological
  exact ⟨⟨offering,kind,lit,fig⟩, fun exclusive => exclusive offering kind lit fig⟩

/-- I–II.113 prologue with 111.2. The headings operating and cooperating distinguish two effects assigned to grace. One habitual gift can ground both. This gives a witness against dividing the gifts into disjoint classes on the strength of those headings. -/
theorem justification_and_meritorious_work_can_exhibit_two_offices_of_the_same_habitual_gift {Gift : Type}
    (gift : Gift)
    (heals supports operative cooperative : Gift → Prop)
    (justifies bearsMerit : Gift → Prop)
    (twoEffects : justifies gift ∧ bearsMerit gift)
    (healing : ∀ g, justifies g → heals g)
    (assistance : ∀ g, bearsMerit g → supports g)
    (firstOffice : ∀ g, heals g → operative g)
    (secondOffice : ∀ g, supports g → cooperative g) :
    (∃ g, justifies g ∧ bearsMerit g ∧ operative g ∧ cooperative g) ∧ ¬ (∀ g, operative g → ¬ cooperative g) := by
  have effects := Aquinas.MoralGraceDivisions.one_habitual_gift_can_operate_and_cooperate_under_different_effects heals supports operative cooperative gift ⟨healing _ twoEffects.1, assistance _ twoEffects.2⟩ firstOffice secondOffice
  exact ⟨⟨gift, twoEffects.1, twoEffects.2, effects⟩, fun split => split gift effects.1 effects.2⟩

/-- I–II.114 prologue with 114.5. If a person receives a further gift as the reward of a graced act, the recipient’s first grace can ground that act without being its reward. The conditional argument leaves open which particular further gifts can be merited. -/
theorem a_gift_enabling_merit_and_a_gift_earned_through_it_have_different_positions_in_the_order {Gift : Type}
    (initial reward : Gift)
    (first earned hasEarlier : Gift → Prop)
    (beginning : first initial)
    (rewarded : earned reward)
    (priority : ∀ g, first g → ¬ hasEarlier g)
    (graced : ∀ g, earned g → hasEarlier g) :
    ¬ earned initial ∧ ¬ first reward ∧ initial ≠ reward := by
  have freeGift := Aquinas.MoralMerit.first_grace_cannot_be_the_reward_of_an_earlier_graced_work first earned hasEarlier initial beginning priority graced
  exact ⟨freeGift, fun h => priority _ h (graced _ rewarded), fun eq => freeGift (eq ▸ rewarded)⟩

end Aquinas.RitesAndTheEffectsOfGrace
