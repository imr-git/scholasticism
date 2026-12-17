import Scholasticism.Aquinas.FalseAccusationsFaultAndReciprocalJusticeDisputed
import Scholasticism.Aquinas.JusticeAndTheAccused
import Scholasticism.Aquinas.MoralForceOfLaw

namespace Aquinas.TruthConscienceAndTheScopeOfAnAnswerDisputed

/-- II-II.69.1, arg. 1. The objection treats answering as accusing oneself and relies on Chrysostom’s exhortation. The inference rests on extending a premise about unsolicited self-accusation to every answer. -/
theorem chrysostoms_words_against_self_accusation_do_not_identify_every_answer_as_an_uninvited_accusation
    {A : Type}
    (selfAccusation requiredAnswer : A → Prop)
    (response : A)
    (description : selfAccusation response)
    (chrysostomAsRead : ∀ a, selfAccusation a → ¬ requiredAnswer a) :
    ¬ requiredAnswer response := chrysostomAsRead response description

/-- II-II.69.1, arg. 2. The objection argues that self-preservation can supply the same beneficent motive as preserving another. Its conclusion requires treating the act as a purely officious lie. -/
theorem the_objector_infers_venial_fault_from_classifying_the_lie_as_purely_helpful
    {A : Type}
    (aimsAtPreservation purelyHelpful mortal : A → Prop)
    (statement : A)
    (purpose : aimsAtPreservation statement)
    (proposedClassification : ∀ a, aimsAtPreservation a → purelyHelpful a)
    (grade : ∀ a, purelyHelpful a → ¬ mortal a) :
    ¬ mortal statement := grade statement (proposedClassification statement purpose)

/-- II-II.69.1, arg. 3. The objection appeals to charity toward God and neighbor and assumes that neither is offended by the false answer. Both negative premises are necessary to its argument. -/
theorem the_objection_assumes_that_a_false_judicial_answer_violates_neither_dimension_of_charity
    {A : Type}
    (harmsDivineLove harmsNeighborLove mortal : A → Prop)
    (answer : A)
    (first : ¬ harmsDivineLove answer)
    (second : ¬ harmsNeighborLove answer)
    (criterion : ∀ a, mortal a → harmsDivineLove a ∨ harmsNeighborLove a) :
    ¬ mortal answer := fun h => (criterion answer h).elim first second

/-- II-II.69.1, s. c.. Joshua 7 connects the confession demanded of Achan with giving glory to God. First Corinthians 10 supplies the wider obligation invoked by the contrary. -/
theorem joshua_and_first_corinthians_supply_different_premises_for_the_contrarys_account_of_confession
    {A : Type}
    (refusesOwedTruth contraryToDivineGlory mortal : A → Prop)
    (denial : A)
    (occasion : refusesOwedTruth denial)
    (joshuaAsRead : ∀ a, refusesOwedTruth a → contraryToDivineGlory a)
    (theologicalRule : ∀ a, contraryToDivineGlory a → mortal a) :
    mortal denial := theologicalRule denial (joshuaAsRead denial occasion)

/-- II-II.69.1, ad 1. Aquinas distinguishes the person who initiates a proceeding from the person responding to another’s question in due form. -/
theorem a_duty_to_answer_a_question_in_due_form_does_not_make_the_respondent_the_initiator_of_the_proceeding
    {P C : Type}
    (initiates answers : P → C → Prop)
    (judge respondent : P)
    (caseInPoint : C)
    (externalDemand : initiates judge caseInPoint)
    (answer : answers respondent caseInPoint)
    (notInitiating : ¬ initiates respondent caseInPoint) :
    judge ≠ respondent ∧ answers respondent caseInPoint := ⟨fun h => notInitiating (h ▸ externalDemand), answer⟩

/-- II-II.69.1, ad 2. Aquinas treats a lie intended to preserve life but also denying another person something due as a mixed case. The benefit intended cannot make the act purely helpful. -/
theorem an_intention_to_preserve_someone_can_coexist_with_injury_to_a_person_whose_due_is_denied
    {A : Type}
    (preservationIntended deniesDue purelyHelpful : A → Prop)
    (statement : A)
    (benefit : preservationIntended statement)
    (otherInjury : deniesDue statement)
    (pure : ∀ a, purelyHelpful a → ¬ deniesDue a) :
    preservationIntended statement ∧ ¬ purelyHelpful statement := ⟨benefit, fun h => pure statement h otherInjury⟩

/-- II-II.69.1, ad 3. The reply identifies two neighbors affected as well as the reference of judgment to God. Its historical account of exposure to a sanction supplies one third-party consequence. -/
theorem a_false_answer_can_injure_the_judges_due_and_expose_the_accuser_to_a_consequence_in_the_proceeding
    {P A : Type}
    (affected : A → P → Prop)
    (judge accuser : P)
    (falseAnswer : A)
    (differentRoles : judge ≠ accuser)
    (judicialClaim : affected falseAnswer judge)
    (accusersRisk : affected falseAnswer accuser) :
    ∃ p q, p ≠ q ∧ affected falseAnswer p ∧ affected falseAnswer q := ⟨judge, accuser, differentRoles, judicialClaim, accusersRisk⟩

/-- II-II.69.2, arg. 1. The objection points to civil law in a capital case. Whether the word permitted denotes absence of penalty or moral right is disputed in the reply. -/
theorem the_civil_law_objection_requires_an_inference_from_its_legal_usage_of_permission_to_moral_permission
    {A : Type}
    (unpunished morallyAllowed : A → Prop)
    (practice : A)
    (civilUsage : unpunished practice)
    (bridge : ∀ a, unpunished a → morallyAllowed a) :
    morallyAllowed practice := bridge practice civilUsage

/-- II-II.69.2, arg. 2. The objector finds a penalty assigned to one party and none assigned to another. Deriving moral innocence from the difference requires an additional premise. -/
theorem different_sanctions_for_two_parties_do_not_by_themselves_establish_different_moral_judgments
    {P : Type}
    (penalized bearsFault : P → Prop)
    (accuser accused : P)
    (asymmetry : penalized accuser)
    (omission : ¬ penalized accused)
    (proposedTest : ∀ p, bearsFault p → penalized p) :
    penalized accuser ∧ ¬ bearsFault accused := ⟨asymmetry, fun h => omission (proposedTest accused h)⟩

/-- II-II.69.2, arg. 3. Proverbs 14 praises a wise person’s response to evil. The objection needs the additional assumption that any proposed act of avoidance is itself wise. -/
theorem the_proverbs_objection_moves_from_avoiding_harm_wisely_to_assuming_that_any_means_of_avoidance_is_wise
    {A : Type}
    (seeksAvoidance wise sinful : A → Prop)
    (proposed : A)
    (endSought : seeksAvoidance proposed)
    (generalization : ∀ a, seeksAvoidance a → wise a)
    (proverbsAsRead : ∀ a, wise a → ¬ sinful a) :
    ¬ sinful proposed := proverbsAsRead proposed (generalization proposed endSought)

/-- II-II.69.2, s. c.. The contrary appeals to a medieval canonical oath in criminal proceedings. Its force depends on taking the oath to bind conduct incompatible with calumny. -/
theorem the_canonical_oath_against_calumny_requires_a_real_obligation_of_truthfulness_for_the_party_sworn
    {P : Type}
    (swearsAgainstCalumny obligedToAvoidCalumny : P → Prop)
    (party : P)
    (oath : swearsAgainstCalumny party)
    (binding : ∀ p, swearsAgainstCalumny p → obligedToAvoidCalumny p) :
    obligedToAvoidCalumny party := binding party oath

/-- II-II.69.2, ad 1. The reply expressly distinguishes civil impunity from moral permission. The I–II argument about public capacity gives a case in which the general equation fails. -/
theorem the_limits_of_human_law_leave_some_moral_faults_outside_its_civil_prohibitions
    {A : Type}
    (vice withinPublicCapacity prohibited : A → Prop)
    (act : A)
    (fault : vice act)
    (limit : ¬ withinPublicCapacity act)
    (scopeOfLaw : ∀ x, prohibited x → withinPublicCapacity x) :
    ¬ (∀ x, vice x → prohibited x) := Aquinas.MoralForceOfLaw.civil_prohibition_need_not_cover_every_vice vice withinPublicCapacity prohibited act fault limit scopeOfLaw

/-- II-II.69.2, ad 2. The reply appeals to Paul on consent to wrongdoing. A party’s voluntary participation supplies a moral predicate even when the historical law supplies no separate sanction. -/
theorem moral_participation_can_be_attributed_to_an_unpunished_party_as_well_as_to_a_penalized_party
    {P : Type}
    (consentsToWrong culpable penalized : P → Prop)
    (party : P)
    (participation : consentsToWrong party)
    (paul : ∀ p, consentsToWrong p → culpable p)
    (civilOmission : ¬ penalized party) :
    culpable party ∧ ¬ penalized party := ⟨paul party participation, civilOmission⟩

/-- II-II.69.2, ad 3. Aquinas restricts the wise person’s action to prudence. Distinguishing prudence from calumny blocks an inference from a desirable goal to any chosen act. -/
theorem the_appeal_to_prudence_cannot_justify_an_act_incompatible_with_truthfulness
    {A : Type}
    (prudent calumnious : A → Prop)
    (act : A)
    (wrongful : calumnious act)
    (virtue : ∀ a, prudent a → ¬ calumnious a) :
    ¬ prudent act := fun h => virtue act h wrongful

end Aquinas.TruthConscienceAndTheScopeOfAnAnswerDisputed
