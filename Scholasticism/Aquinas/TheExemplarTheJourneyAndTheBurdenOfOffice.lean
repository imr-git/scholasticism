import Scholasticism.Aquinas.MoralCardinalVirtues
import Scholasticism.Aquinas.JusticeAsVirtue

namespace Aquinas.TheExemplarTheJourneyAndTheBurdenOfOffice

/-- Applying the name of justice to a divine exemplar does not entail
applying the particular matter of human justice, such as exchange. -/
theorem exemplar_predication_and_human_transactions_are_distinct_in_the_attribution_of_justice
    {S : Type} (justByExemplar transacts followsRule : S → Prop) (model : S)
    (pattern : justByExemplar model) (order : ∀ x, justByExemplar x → followsRule x) (aboveExchange : ¬ transacts model) :
    (justByExemplar model ∧ followsRule model ∧ ¬ transacts model) ∧ ¬ (∀ x, followsRule x → transacts x) :=
  ⟨⟨pattern,order model pattern,aboveExchange⟩,fun all => aboveExchange (all model (order model pattern))⟩

/-- The exemplar, the person approaching and the person who has reached
the end can enter one order of imitation while remaining distinct. -/
theorem having_one_exemplar_leaves_approach_and_attained_likeness_as_distinct_grades
    {S E : Type} (approaching attained imitates : S → Prop) (model : S → E) (traveler blessed : S)
    (journey : approaching traveler) (incomplete : ∀ x, approaching x → ¬ attained x)
    (rest : attained blessed) (imitation : ∀ x, attained x → imitates x) (same : model traveler = model blessed) :
    (model traveler = model blessed ∧ traveler ≠ blessed) ∧ (imitates blessed ∧ ¬ attained traveler) := by
  have grades := MoralCardinalVirtues.purification_and_attainment_name_different_stages
    approaching attained imitates traveler blessed journey incomplete rest imitation
  exact ⟨⟨same,grades.1⟩,⟨grades.2,incomplete traveler journey⟩⟩

inductive Grade where
  | civic | purifying | purified | exemplar
  deriving DecidableEq

inductive Treatment where
  | moderate | remove | forget | inapplicable
  deriving DecidableEq

def comparison : Grade → Treatment
  | .civic => .moderate
  | .purifying => .remove
  | .purified => .forget
  | .exemplar => .inapplicable

/-- Four statements about passion have different scopes. In particular,
the civil measure of affect cannot imply that a human passion is a
predicate of the divine exemplar. -/
theorem the_four_modes_of_speaking_about_passion_do_not_assign_a_civic_affection_to_the_exemplar :
    (comparison .civic = .moderate ∧ comparison .purifying = .remove ∧ comparison .purified = .forget ∧
      comparison .exemplar = .inapplicable) ∧
    ¬ (∀ g, comparison g = comparison .civic) :=
  ⟨by decide,fun all => (by decide : comparison .exemplar ≠ comparison .civic) (all .exemplar)⟩

/-- The text also offers an interpretation restricting passion to disorder.
The absence of disorder under that description leaves open a due movement
of appetite. -/
theorem absence_of_disordered_movement_does_not_entail_absence_of_every_ordered_affection
    {A : Type} (affect disordered due : A → Prop) (joy : A) (present : affect joy ∧ due joy)
    (peace : ∀ a, ¬ disordered a) : (∀ a, ¬ disordered a) ∧ (∃ a, affect a ∧ due a ∧ ¬ disordered a) ∧ ¬ (∀ a, ¬ affect a) :=
  ⟨peace,⟨joy,present.1,present.2,peace joy⟩,fun none => none joy present.1⟩

/-- Historical permission to withdraw for study, ill health or another
grave impediment is compatible with a real duty of charity where a service
is necessary. Neither ruling can be extended to every case. -/
theorem freedom_for_contemplation_and_a_duty_of_service_depend_on_whether_the_burden_is_imposed
    {S : Type} (necessary justified requiredService : S → Prop) (scholar officer : S)
    (free : ¬ necessary scholar) (charge : necessary officer)
    (leisure : ∀ x, ¬ necessary x → justified x) (duty : ∀ x, necessary x → requiredService x)
    (limit : ∀ x, requiredService x → ¬ justified x) :
    (justified scholar ∧ requiredService officer ∧ ¬ justified officer) ∧
    ¬ (∀ x, justified x) ∧ ¬ (∀ x, requiredService x) := by
  have burden := duty _ charge
  have allowed := leisure _ free
  exact ⟨⟨allowed,burden,limit _ burden⟩,fun all => limit _ burden (all officer),fun all => limit _ (all scholar) allowed⟩

/-- Acting well toward a household member can be civic. An act proper to
another virtue can also be commanded for the common good by legal justice. -/
theorem civic_action_includes_private_dealings_and_actions_of_other_virtues_directed_to_the_common_good
    {A V : Type} (proper : A → V → Prop) (common legal household civic : A → Prop) (v : V) (publicAct familyAct : A)
    (special : proper publicAct v) (publicEnd : common publicAct) (command : ∀ a, common a → legal a)
    (domestic : household familyAct ∧ ¬ common familyAct) (counts : ∀ a, household a → civic a) :
    (proper publicAct v ∧ legal publicAct) ∧ (civic familyAct ∧ ¬ common familyAct) ∧ ¬ (∀ a, civic a → common a) :=
  ⟨JusticeAsVirtue.legal_justice_can_direct_an_act_of_another_virtue_to_the_common_good
    proper common legal publicAct v special publicEnd command,
    ⟨counts familyAct domestic.1,domestic.2⟩,fun all => domestic.2 (all familyAct (counts familyAct domestic.1))⟩

end Aquinas.TheExemplarTheJourneyAndTheBurdenOfOffice
