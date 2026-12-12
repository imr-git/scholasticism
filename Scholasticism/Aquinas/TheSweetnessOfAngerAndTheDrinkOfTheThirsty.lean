import Scholasticism.Aquinas.MoralAngerEffects
import Scholasticism.Aquinas.MoralSorrowRemedies

namespace Aquinas.TheSweetnessOfAngerAndTheDrinkOfTheThirsty

/-- The passions can be present at once even under the hypothesis that one and the
same object in the same respect cannot both grieve and delight the subject. -/
theorem grief_at_the_injury_and_joy_at_imagined_redress_can_have_distinct_objects
    {O : Type} (grieves enjoys : O → Prop) (injury redress : O)
    (hurt : grieves injury) (hope : enjoys redress) (contrary : ∀ x, grieves x → ¬ enjoys x) :
    injury ≠ redress ∧ (∃ x, grieves x) ∧ (∃ x, enjoys x) := by
  exact ⟨fun equal => contrary redress (equal ▸ hurt) hope, ⟨injury, hurt⟩, ⟨redress, hope⟩⟩

/-- Both hope and dwelling on the imagined scene can give an absent object a presence
to thought. Dreaming supplies an independent illustration of enjoyment without possession. -/
theorem hope_and_repeated_thought_can_present_redress_before_the_grievance_is_settled
    {E : Type} (hopes dwells presented enjoys actual settled : E → Prop) (e : E)
    (byHope : ∀ x, hopes x → presented x) (byThought : ∀ x, dwells x → presented x)
    (sweet : ∀ x, presented x → enjoys x) (requires : ∀ x, settled x → actual x)
    (anticipation : hopes e ∨ dwells e) (absent : ¬ actual e) :
    enjoys e ∧ ¬ settled e ∧ ¬ (∀ x, enjoys x → actual x) := by
  have here := anticipation.elim (byHope e) (byThought e)
  have imperfect := MoralAngerEffects.imagined_redress_gives_incomplete_delight
    presented enjoys actual settled e here sweet absent requires
  exact ⟨imperfect.1, imperfect.2, fun h => absent (h e imperfect.1)⟩

/-- The objection from punishment presupposes actual attainment. The comparison
with anticipation supplies a counterexample to transferring its conclusion to every pleasure. -/
theorem the_pleasure_of_fulfilled_redress_can_calm_an_anger_which_anticipated_pleasure_accompanies
    {E : Type} (actual full enjoys sad angry : E → Prop) (before after : E)
    (attained : actual after) (finish : ∀ x, actual x → full x)
    (joy : ∀ x, full x → enjoys x) (ends : ∀ x, full x → ¬ sad x)
    (depends : ∀ x, angry x → sad x) (prospect : enjoys before ∧ angry before) :
    (enjoys after ∧ ¬ angry after) ∧ (sad before ∧ before ≠ after) ∧
    ¬ (∀ x, enjoys x → ¬ angry x) := by
  have completed := finish after attained
  have quiet := fun h => ends after completed (depends after h)
  exact ⟨⟨joy after completed, quiet⟩, ⟨depends before prospect.2, fun eq => quiet (eq ▸ prospect.2)⟩,
    fun h => h before prospect.1 prospect.2⟩

/-- A drink is more keenly enjoyed when it relieves greater thirst. The relevant
inequality concerns perceived pleasure, while the drink can remain the same. -/
theorem greater_thirst_can_make_the_same_drink_more_pleasant_as_a_remedy
    {E G : Type} (model : MoralSorrowRemedies.Account E) (drink : E → G)
    (need feltPleasure : E → Nat) (thirsty other : E) (same : drink thirsty = drink other)
    (both : model.pleasant thirsty ∧ model.pleasant other) (greater : need other < need thirsty)
    (remedy : ∀ a b, drink a = drink b → model.relievesSorrow a → model.relievesSorrow b →
      need b < need a → feltPleasure b < feltPleasure a) :
    feltPleasure other < feltPleasure thirsty ∧ ¬ (∀ a b, drink a = drink b → feltPleasure a = feltPleasure b) := by
  have more := remedy thirsty other same (MoralSorrowRemedies.pleasure_as_rest model both.1)
    (MoralSorrowRemedies.pleasure_as_rest model both.2) greater
  exact ⟨more, fun h => Nat.ne_of_lt more (h other thirsty same.symm)⟩

/-- An antecedent pleasure can head off the grieving that would start anger. The
pleasure of the angry person's imagined satisfaction occupies a different causal position. -/
theorem a_pleasure_which_heads_off_anger_and_one_caused_by_anger_have_different_positions
    {E : Type} (pleasant preventsSorrow preventsAnger fromAnger : E → Prop)
    (prior later : E) (first : pleasant prior ∧ preventsSorrow prior)
    (second : pleasant later ∧ fromAnger later) (blocks : ∀ x, preventsSorrow x → preventsAnger x)
    (sameEpisode : ∀ x, fromAnger x → ¬ preventsAnger x) :
    preventsAnger prior ∧ ¬ preventsAnger later ∧ prior ≠ later ∧
    ¬ (∀ x, pleasant x → preventsAnger x) := by
  have avoided := blocks prior first.2
  have arises := sameEpisode later second.2
  exact ⟨avoided, arises, fun eq => arises (eq ▸ avoided), fun h => arises (h later second.1)⟩

/-- In the Homeric context Achilles finds the anger sweet and wishes such strife
would perish. An agreeable affect is compatible with repudiating it on reflection. -/
theorem the_sweetness_of_achilles_anger_can_coexist_with_his_wish_to_be_free_of_it
    {E : Type} (tastesSweet wantsGone endorsed : E → Prop) (quarrel : E)
    (experience : tastesSweet quarrel) (regret : wantsGone quarrel)
    (repudiation : ∀ x, wantsGone x → ¬ endorsed x) :
    (tastesSweet quarrel ∧ wantsGone quarrel) ∧ ¬ (∀ x, tastesSweet x → endorsed x) :=
  ⟨⟨experience, regret⟩, fun h => repudiation quarrel regret (h quarrel experience)⟩

end Aquinas.TheSweetnessOfAngerAndTheDrinkOfTheThirsty
