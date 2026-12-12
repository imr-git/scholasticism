import Scholasticism.Aquinas.MoralVirtueDivision
import Scholasticism.Aquinas.PrudenceInAction

namespace Aquinas.TheEndThatAppearsGoodAndTheSmithWithoutIron

/-- Universal principles may still be known by a person whose appetite
misrepresents the good of this act. Prudence requires habitual rectitude
in the particular judgments about ends from which it reasons. -/
theorem universal_knowledge_can_remain_when_the_particular_end_appears_wrongly
    {P : Type} (prudence knows judges endRight moral : P → Prop) (wise tempted : P)
    (practical : prudence wise) (cases : ∀ p, prudence p → judges p)
    (ends : ∀ p, judges p → endRight p) (habit : ∀ p, endRight p → moral p)
    (rule : knows tempted) (appearance : ¬ endRight tempted) :
    (moral wise ∧ endRight wise) ∧ (knows tempted ∧ ¬ prudence tempted) ∧
    ¬ (∀ p, knows p → prudence p) := by
  have stable := MoralVirtueDivision.practical_reason_requires_well_disposed_ends prudence judges endRight moral
    wise practical cases ends habit
  have fails := fun h => appearance (ends tempted (cases tempted h))
  exact ⟨⟨stable,ends wise (cases wise practical)⟩,⟨rule,fails⟩,fun all => fails (all tempted rule)⟩

/-- Apprehension of the end precedes appetite for it, which in turn
precedes reasoning toward a choice of means. Two different operations
of reason occur on opposite sides of the one appetitive act. -/
theorem the_priority_of_apprehension_over_appetite_need_not_extend_to_all_rational_operations :
    let rational := fun (stage : Nat) => stage = 0 ∨ stage = 2
    let desires := fun (stage : Nat) => stage = 1
    (rational 0 ∧ desires 1 ∧ rational 2) ∧ (0 < 1 ∧ 1 < (2 : Nat)) ∧
    ¬ (∀ r a, rational r → desires a → r < a) := by
  exact ⟨⟨Or.inl rfl,rfl,Or.inr rfl⟩,⟨by decide,by decide⟩,
    fun h => (by decide : ¬ 2 < 1) (h 2 1 (Or.inr rfl) rfl)⟩

/-- Iron is an external material for the smith. Its present absence is
compatible with the possession of art. No parallel inference can remove
the rectitude required in a prudent assessment of the agent's end. -/
theorem the_smiths_persistent_skill_and_the_prudent_agents_end_have_different_conditions
    {P : Type} (skilled hasIron canForge prudent upright : P → Prop) (smith agent : P)
    (trained : skilled smith) (emptyShop : ¬ hasIron smith)
    (uses : ∀ p, canForge p → hasIron p) (choice : prudent agent) (ends : ∀ p, prudent p → upright p) :
    (skilled smith ∧ ¬ canForge smith) ∧ upright agent ∧ ¬ (∀ p, skilled p → hasIron p) := by
  exact ⟨⟨trained,fun h => emptyShop (uses smith h)⟩,ends agent choice,fun h => emptyShop (h smith trained)⟩

/-- The agent can give good advice and even judge a particular point
correctly while willingly choosing an evil end. That defeats an inference
from a successful counsel to the complete directive habit. -/
theorem good_counsel_about_means_can_coexist_with_the_absence_of_prudence
    {P : Type} (counsels judges rightEnd prudent : P → Prop) (adviser : P)
    (advice : counsels adviser) (insight : judges adviser) (wrong : ¬ rightEnd adviser)
    (requiresEnd : ∀ p, prudent p → rightEnd p) :
    (counsels adviser ∧ judges adviser ∧ ¬ prudent adviser) ∧ ¬ (∀ p, counsels p → prudent p) := by
  have distinction := PrudenceInAction.right_judgment_without_right_appetite_does_not_establish_prudence
    judges rightEnd prudent adviser insight wrong requiresEnd
  exact ⟨⟨advice,distinction.1,distinction.2⟩,fun all => distinction.2 (all adviser advice)⟩

end Aquinas.TheEndThatAppearsGoodAndTheSmithWithoutIron
