import Scholasticism.Aquinas.MoralVirtuePassion
import Scholasticism.Aquinas.PassibilityBodilyPainAndSorrow

namespace Aquinas.TheGardenAndTheSorrowThatLeadsToRepentance

/-- The revealed testimony about Christ and the Christological premise
about his virtue provide a counterinstance. A real affect need not master judgment. -/
theorem christs_grief_in_the_garden_is_a_witness_to_the_compatibility_of_virtue_and_sorrow
    {M : Type} (garden : M) (begins sorrow dominates perfect : M → Prop)
    (matthew : begins garden) (episode : ∀ m, begins m → sorrow m) (rule : ¬ dominates garden)
    (christ : perfect garden) :
    (perfect garden ∧ sorrow garden ∧ ¬ dominates garden) ∧ ¬ (∀ m, perfect m → ¬ sorrow m) := by
  have source := PassibilityBodilyPainAndSorrow.a_beginning_of_sorrow_in_matthew_can_be_true_without_its_domination_of_rational_judgment
    garden begins sorrow dominates matthew episode rule
  exact ⟨⟨christ,source.1⟩,fun h => h garden christ source.1.1⟩

/-- A bodily good can be lost by a virtuous person. Its susceptibility to
misuse distinguishes it from the supreme good without making it no good. -/
theorem loss_of_a_true_but_subordinate_bodily_good_leaves_room_for_moderate_grief
    {G : Type} (good supreme misusable lost : G → Prop) (health : G)
    (body : good health) (canMisuse : misusable health) (highest : ∀ g, supreme g → ¬ misusable g)
    (privation : lost health) :
    (good health ∧ lost health ∧ ¬ supreme health) ∧ ¬ (∀ g, good g → ¬ lost g) := by
  exact ⟨⟨body,privation,fun h => highest health h canMisuse⟩,fun h => h health body privation⟩

/-- Repentance concerns what this agent did earlier. Concern for another's
wrong has yet another subject. Neither inference attributes present personal
culpability to everyone who rightly grieves. -/
theorem the_penitents_past_and_the_neighbors_wrong_need_not_be_present_faults_of_the_grieving_agent :
    let earlierFault := fun (p : Bool) => p = true
    let presentFault := fun (p : Bool) => p = false
    (earlierFault true ∧ ¬ presentFault true) ∧
    (presentFault false ∧ ¬ presentFault true ∧ (false : Bool) ≠ true) ∧
    ¬ (∀ p, earlierFault p → presentFault p) := by
  exact ⟨⟨rfl,by decide⟩,⟨rfl,by decide,by decide⟩,fun h => (by decide : true ≠ false) (h true rfl)⟩

/-- A virtuous person can delight in wisdom itself and grieve at an
obstacle to it. The blessed are spoken of under the further qualification
that no such obstacle can befall them. -/
theorem delight_in_wisdom_and_grief_at_an_impediment_have_distinct_objects
    {O : Type} (grieves delights obstacle : O → Prop) (wisdom hindrance : O)
    (joy : delights wisdom ∧ ¬ grieves wisdom) (loss : grieves hindrance ∧ obstacle hindrance)
    (unimpeded : ∀ o, grieves o → obstacle o) :
    wisdom ≠ hindrance ∧ (delights wisdom ∧ ∃ o, grieves o) ∧
    ((∀ o, ¬ obstacle o) → ¬ ∃ o, grieves o) := by
  refine ⟨fun eq => joy.2 (eq ▸ loss.1),⟨joy.1,hindrance,loss.1⟩,?_⟩
  rintro none ⟨o,h⟩
  exact none o (unimpeded o h)

/-- Pain at a present evil may inhibit the activity that occasions it and
strengthen avoidance of the evil. There need be no single activity which
the grief both assists and obstructs. -/
theorem grief_can_inhibit_one_operation_and_encourage_a_different_corrective_operation
    {A : Type} (hinders assists : A → Prop) (source remedy : A)
    (checks : hinders source ∧ ¬ assists source) (prompts : assists remedy ∧ ¬ hinders remedy) :
    source ≠ remedy ∧ (∃ a, hinders a) ∧ (∃ a, assists a) ∧ ¬ (∀ a, ¬ assists a) := by
  exact ⟨fun eq => checks.2 (eq ▸ prompts.1),⟨source,checks.1⟩,⟨remedy,prompts.1⟩,fun h => h remedy prompts.1⟩

/-- For an evil rejected by reason, a moderate grief following the right
judgment is compatible with virtue. Despondency that overwhelms reason
does not meet the same condition. -/
theorem moderate_grief_at_evil_and_immoderate_dejection_cannot_be_ruled_out_by_one_medical_description
    {A : Type} (sorrow follows compatible : A → Prop) (measured excess : A) (feeling : sorrow measured)
    (accords : follows measured) (order : ∀ a, follows a → compatible a)
    (disease : sorrow excess ∧ ¬ compatible excess) :
    ¬ (∀ a, sorrow a → ¬ compatible a) ∧ compatible measured ∧ ¬ (∀ a, sorrow a → compatible a) := by
  have counter := MoralVirtuePassion.moderate_sorrow_follows_reason sorrow follows compatible measured feeling accords order
  exact ⟨counter,order measured accords,fun h => disease.2 (h excess disease.1)⟩

/-- The four objects of desire, delight, fear and grief as classified by
good or evil and by presence or prospect in the argument Aquinas reports. -/
inductive AffectiveObject where
  | goodAwaited | goodPresent | evilAwaited | evilPresent
  deriving DecidableEq

inductive GoodAffection where
  | willing | joy | caution
  deriving DecidableEq

def stoicCounterpart : AffectiveObject → Option GoodAffection
  | .goodAwaited => some .willing
  | .goodPresent => some .joy
  | .evilAwaited => some .caution
  | .evilPresent => none

/-- The Stoic list has an explicit gap in the position of present evil.
Inferring impossibility of moderate grief requires the further premises
about which goods can be lost and what sorrow does to rational judgment. -/
theorem the_three_good_affections_in_the_report_leave_exactly_present_evil_without_a_counterpart :
    (∀ o, stoicCounterpart o = none ↔ o = .evilPresent) ∧
    (∀ a, ∃ o, stoicCounterpart o = some a) := by
  constructor
  · intro o
    cases o <;> decide
  · intro a
    cases a with
    | willing => exact ⟨.goodAwaited,rfl⟩
    | joy => exact ⟨.goodPresent,rfl⟩
    | caution => exact ⟨.evilAwaited,rfl⟩

end Aquinas.TheGardenAndTheSorrowThatLeadsToRepentance
