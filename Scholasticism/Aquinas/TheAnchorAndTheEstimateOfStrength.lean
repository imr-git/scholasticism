import Scholasticism.Aquinas.WhatPracticeAndDefeatCanTeach

namespace Aquinas.TheAnchorAndTheEstimateOfStrength

inductive Ground where
  | longerFuture | bodilyArdor | unconsideredObstacles
  deriving DecidableEq

def attributedToYouth (_ : Ground) : Prop := True
def attributedToWine (g : Ground) : Prop := g ≠ .longerFuture

/-- Aquinas counts three explanations for the young and explicitly only
two for the intoxicated. The exclusion concerns the given explanation:
wine does not extend the amount of life ahead. -/
theorem the_two_explanations_shared_with_wine_leave_the_temporal_explanation_specific_to_youth :
    (∀ g, attributedToWine g → attributedToYouth g) ∧
    (∀ g, attributedToWine g ↔ g = .bodilyArdor ∨ g = .unconsideredObstacles) ∧
    (attributedToYouth .longerFuture ∧ ¬ attributedToWine .longerFuture) := by
  refine ⟨fun _ _ => trivial,?_,⟨trivial,fun h => h rfl⟩⟩
  intro g
  cases g <;> simp [attributedToWine]

/-- Memory and anticipation have different temporal ranges. In this
illustration both agents have the same fixed lifespan, so the contrast
depends on position in it, not on an extrapolation from their hopes. -/
theorem a_shorter_elapsed_life_leaves_more_of_a_common_span_ahead
    (young older span : Nat) (apart : young < older) (within : older ≤ span) :
    young < older ∧ span - older < span - young := by
  omega

/-- The causal premise about heat and spirits belongs to the physiology
reported in the text. Its conclusion here reaches a disposition to
attempt a difficulty, without determining whether the good will be won. -/
theorem the_reported_bodily_account_reaches_readiness_without_guaranteeing_success
    {P : Type} (p : P) (warm abundant expanded ready succeeds : P → Prop)
    (heat : warm p) (physiology : ∀ x, warm x → abundant x) (heart : ∀ x, abundant x → expanded x)
    (inclination : ∀ x, expanded x → ready x) (setback : ¬ succeeds p) :
    (expanded p ∧ ready p) ∧ ¬ (∀ x, ready x → succeeds x) := by
  have enlarged := heart p (physiology p heat)
  have disposition := inclination p enlarged
  exact ⟨⟨enlarged,disposition⟩,fun all => setback (all p disposition)⟩

/-- An inexperienced person can feel sure of obtaining a difficult good
at a moment of weakness. Lack of experience, viewed simply as an absence,
is not by itself sufficient for hope. -/
theorem the_inexperienced_persons_firm_estimate_can_coexist_with_actual_weakness
    {P : Type} (y : P) (inexperienced expects interested hopes hasPower : P → Prop)
    (untried : inexperienced y) (aim : interested y) (weak : ¬ hasPower y)
    (optimism : ∀ p, inexperienced p → expects p) (move : ∀ p, interested p → expects p → hopes p) :
    (expects y ∧ hopes y ∧ ¬ hasPower y) ∧ ¬ (∀ p, hopes p → hasPower p) := by
  have hopeful := MoralHope.inexperience_can_raise_expectation inexperienced expects interested hopes y untried aim optimism move
  exact ⟨⟨optimism y untried,hopeful,weak⟩,fun all => weak (all y hopeful)⟩

/-- The first reply distinguishes present confidence from actual
stability. The anchor in Hebrews has a further ground in God's promise. -/
theorem a_changeable_estimate_of_success_differs_from_reliance_on_an_irrevocable_promise
    {T : Type} (early late : T) (expects relies secure : T → Prop)
    (thenSure : expects early) (loses : ¬ expects late) (promise : ∀ t, relies t)
    (ground : ∀ t, relies t → secure t) :
    (expects early ∧ ¬ expects late) ∧ (secure early ∧ secure late) ∧ early ≠ late := by
  exact ⟨⟨thenSure,loses⟩,⟨ground early (promise early),ground late (promise late)⟩,
    fun eq => loses (eq ▸ thenSure)⟩

/-- The general reply about inexperience applies to youth. One person
attempts everything while another who is equally unaware feels no such
inclination. The relevant error concerns an unrecognized obstacle. -/
theorem lack_of_experience_contributes_to_hope_only_where_the_omitted_knowledge_would_check_it
    {P : Type} (rash uninterested : P) (knowsLimit estimates hopes : P → Prop)
    (check : ∀ p, knowsLimit p → ¬ estimates p) (hope : ∀ p, hopes p → estimates p)
    (attempt : hopes rash) (unaware : ¬ knowsLimit uninterested) (quiet : ¬ hopes uninterested) :
    (estimates rash ∧ ¬ knowsLimit rash) ∧ (¬ knowsLimit uninterested ∧ ¬ hopes uninterested) ∧
    ¬ (∀ p, ¬ knowsLimit p → hopes p) := by
  have reason := WhatPracticeAndDefeatCanTeach.ignorance_can_remove_a_check_without_being_a_sufficient_cause_of_hope
    rash uninterested knowsLimit estimates hopes check hope attempt unaware quiet
  exact ⟨⟨hope rash attempt,reason.1.2⟩,⟨unaware,quiet⟩,reason.2⟩

end Aquinas.TheAnchorAndTheEstimateOfStrength
