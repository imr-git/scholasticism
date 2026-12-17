import Scholasticism.Aquinas.UnityAndComparisonsOfGravityDisputed
import Scholasticism.Aquinas.SupplementOrdersAcrossASeparation
import Scholasticism.Aquinas.TertiaEucharisticCelebration

namespace Aquinas.ConsecrationJurisdictionAndCommunionDisputed

/-- II-II.39.3, arg. 1. Augustine compares the practice concerning baptism and orders on reconciliation. The Supplement’s inference from absence of reconsecration supplies the argument for persistence. -/
theorem augustines_observation_that_orders_are_not_repeated_on_return_supports_persistence_under_the_restoration_rule
    {P : Type}
    (reconsecrated lostOrdainingPower : P → Prop)
    (bishop : P)
    (observation : ¬ reconsecrated bishop)
    (remedy : ∀ p, lostOrdainingPower p → reconsecrated p) :
    ¬ lostOrdainingPower bishop := Aquinas.Supplement.a_reconciled_bishop_who_is_not_consecrated_again_supports_the_persistence_of_his_power P bishop reconsecrated lostOrdainingPower observation remedy

/-- II-II.39.3, arg. 2. A text of Augustine on baptism supplies the case of a separated minister conferring a sacrament. That act is adduced as evidence of a corresponding power. -/
theorem augustines_account_of_sacramental_conferral_in_separation_yields_an_instance_of_retained_power
    {P : Type}
    (separated canConfer hasSpiritualPower : P → Prop)
    (minister : P)
    (augustine : separated minister ∧ canConfer minister)
    (power : ∀ p, canConfer p → hasSpiritualPower p) :
    ∃ p, separated p ∧ hasSpiritualPower p := ⟨minister, augustine.1, power minister augustine.2⟩

/-- II-II.39.3, arg. 3. The objection cites Urban on receiving those consecrated by previously Catholic bishops under the stated conditions concerning conduct and learning. Recognition of the prior grade supplies the inference. -/
theorem reception_in_the_preexisting_order_supposes_a_grade_that_can_survive_separation
    {P : Type}
    (receivedInFormerGrade meetsConditions retainsOrder : P → Prop)
    (cleric : P)
    (urban : receivedInFormerGrade cleric ∧ meetsConditions cleric)
    (recognition : ∀ p, receivedInFormerGrade p → retainsOrder p) :
    ∃ p, meetsConditions p ∧ retainsOrder p := ⟨cleric, urban.2, recognition cleric urban.1⟩

/-- II-II.39.3, s. c.. The opposing citation denies episcopal power and honor to one separated from ecclesial unity. The proof makes explicit its interpretation as the power requiring that communion. -/
theorem cyprians_denial_of_episcopal_power_in_separation_turns_on_what_his_term_for_power_includes
    {P : Type}
    (remainsInCommunion hasPowerInCypriansSense : P → Prop)
    (bishop : P)
    (rupture : ¬ remainsInCommunion bishop)
    (cyprianReading : ∀ p, hasPowerInCypriansSense p → remainsInCommunion p) :
    ¬ hasPowerInCypriansSense bishop := fun h => rupture (cyprianReading bishop h)

/-- II-II.39.3, ad arg.. The joint reply distinguishes enduring sacramental power, lawful use, and jurisdiction. Combining the Tertia’s account of a separated minister with the Supplement’s jurisdictional condition yields all three judgments. -/
theorem one_minister_can_retain_the_sacramental_grade_while_lacking_permission_and_jurisdictional_absolution
    {P : Type}
    (receivedOrders separated mayExercise retainsPower jurisdiction canAbsolve : P → Prop)
    (minister : P)
    (ordination : receivedOrders minister)
    (separation : separated minister)
    (characterRule : ∀ p, receivedOrders p → retainsPower p)
    (discipline : ∀ p, separated p → ¬ mayExercise p)
    (jurisdictionLoss : ¬ jurisdiction minister)
    (jurisdictionalAct : ∀ p, canAbsolve p → jurisdiction p) :
    retainsPower minister ∧ ¬ mayExercise minister ∧ ¬ canAbsolve minister := by
  have grades := Aquinas.Tertia.loss_of_communion_can_remove_permission_while_leaving_a_sacramental_power P minister receivedOrders separated mayExercise retainsPower ordination separation characterRule discipline
  have jurisdictionCase := Aquinas.Supplement.absolution_can_fail_for_want_of_jurisdiction_even_where_a_power_of_orders_remains P minister jurisdiction canAbsolve retainsPower jurisdictionLoss jurisdictionalAct grades.1
  exact ⟨grades.1, grades.2, jurisdictionCase.2⟩

/-- II-II.39.4, arg. 1. The objection pits Augustine’s case of receiving baptism from a separated minister against a reading of excommunication as universal prohibition. -/
theorem the_objection_from_baptism_requires_the_ecclesial_exclusion_to_forbid_even_the_case_of_necessity
    {A : Type}
    (receivesFromSeparated permitted : A → Prop)
    (baptism : A)
    (practice : receivesFromSeparated baptism)
    (augustine : permitted baptism) :
    ¬ (∀ a, receivesFromSeparated a → ¬ permitted a) := fun h => h baptism practice augustine

/-- II-II.39.4, arg. 2. Ezekiel 34 is read as a requirement to seek the scattered. The objection supposes that excommunication would exclude even the relevant kind of contact. -/
theorem the_appeal_to_ezekiel_requires_the_exclusion_to_cover_the_contact_used_to_seek_the_persons_return
    {A : Type}
    (seeksReturn permitted prohibited : A → Prop)
    (counsel : A)
    (service : seeksReturn counsel)
    (ezekiel : ∀ a, seeksReturn a → permitted a)
    (incompatible : ∀ a, prohibited a → ¬ permitted a) :
    ¬ prohibited counsel := fun h => incompatible counsel h (ezekiel counsel service)

/-- II-II.39.4, arg. 3. The objector reads Nahum 1 as ruling out any second response to the same fault and considers an existing consequence. -/
theorem the_objection_from_nahum_takes_two_responses_to_a_single_fault_as_unconditionally_exclusive
    {F : Type}
    (alreadySanctioned furtherSanction : F → Prop)
    (schism : F)
    (first : alreadySanctioned schism)
    (nahumReading : ∀ f, alreadySanctioned f → ¬ furtherSanction f) :
    ¬ furtherSanction schism := nahumReading schism first

/-- II-II.39.4, s. c.. The opposing text cites Numbers 16 and takes a direction to withdraw from shared acts as a way of avoiding participation in another’s fault. -/
theorem the_opposing_reading_of_numbers_distinguishes_shared_acts_from_the_risk_of_complicity
    {A : Type}
    (risksComplicity toBeAvoided : A → Prop)
    (sharing : A)
    (numbers : risksComplicity sharing)
    (interpretation : ∀ a, risksComplicity a → toBeAvoided a) :
    toBeAvoided sharing := interpretation sharing numbers

/-- II-II.39.4, ad 1. Aquinas restricts the permission in the objection to necessity, distinguishing an emergency reception from an ordinary one. -/
theorem the_case_of_necessity_makes_the_baptismal_permission_an_exception_to_the_ordinary_rule
    {E : Type}
    (necessity permittedFromSeparated : E → Prop)
    (urgent ordinary : E)
    (emergency : necessity urgent)
    (ordinaryCase : ¬ necessity ordinary)
    (exceptionRule : ∀ e, permittedFromSeparated e ↔ necessity e) :
    permittedFromSeparated urgent ∧ ¬ permittedFromSeparated ordinary := ⟨(exceptionRule urgent).mpr emergency, fun h => ordinaryCase ((exceptionRule ordinary).mp h)⟩

/-- II-II.39.4, ad 2. The reply expressly preserves the contact through which a person may receive counsel and return to ecclesial unity. -/
theorem a_restriction_on_some_forms_of_communion_can_leave_room_for_admonition_aimed_at_return
    {A : Type}
    (givesRestorativeCounsel allowed excluded : A → Prop)
    (conversation : A)
    (purpose : givesRestorativeCounsel conversation)
    (permission : ∀ a, givesRestorativeCounsel a → allowed a)
    (exclusion : ∀ a, excluded a → ¬ allowed a) :
    ∃ a, givesRestorativeCounsel a ∧ ¬ excluded a := ⟨conversation, purpose, fun h => exclusion conversation h (permission conversation purpose)⟩

/-- II-II.39.4, ad 3. In his historical account Aquinas takes insufficiency of the first measure as necessary to any addition and expressly rules out an addition when the first suffices. The reading isolates this limiting implication. -/
theorem sufficiency_of_the_first_response_excludes_an_addition_under_the_articles_medicinal_condition
    {E : Type}
    (sufficient added : E → Prop)
    (firstMeasure : E)
    (adequate : sufficient firstMeasure)
    (limitingCondition : ∀ e, added e → ¬ sufficient e) :
    ¬ added firstMeasure := fun h => limitingCondition firstMeasure h adequate

end Aquinas.ConsecrationJurisdictionAndCommunionDisputed
