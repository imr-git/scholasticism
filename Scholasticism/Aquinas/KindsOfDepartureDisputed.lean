import Scholasticism.Aquinas.ChoiceAndCorrectionDisputed
import Scholasticism.Aquinas.FaithApostasy

namespace Aquinas.KindsOfDepartureDisputed

/-- II-II.12.1, arg. 1. The objection reads the two clauses in Sirach 10 about departure and pride while recognizing faults compatible with continued faith. -/
theorem a_departure_present_in_every_mortal_fault_cannot_be_identified_with_loss_of_faith_in_every_case
    {A : Type}
    (sinful generalDeparture lossOfFaith : A → Prop)
    (fault : A)
    (wrong : sinful fault)
    (sirachReading : ∀ a, sinful a → generalDeparture a)
    (faithRetained : ¬ lossOfFaith fault) :
    ¬ (∀ a, generalDeparture a → lossOfFaith a) := fun h => faithRetained (h fault (sirachReading fault wrong))

/-- II-II.12.1, arg. 2. The objection appeals to bodily signs and speech in Proverbs 6 and takes an exterior manifestation as the primary classification. -/
theorem outward_signs_in_proverbs_raise_a_question_about_the_subject_of_departure
    {A : Type}
    (manifestsOutwardly isIntellectualAct : A → Prop)
    (gesture : A)
    (visible : manifestsOutwardly gesture)
    (outwardAct : ¬ isIntellectualAct gesture) :
    ∃ a, manifestsOutwardly a ∧ ¬ isIntellectualAct a := ⟨gesture, visible, outwardAct⟩

/-- II-II.12.1, arg. 3. The objection transfers the connection between heresy and a specific kind to apostasy, which it takes to assign no such kind. -/
theorem if_every_relation_to_unbelief_were_a_kind_of_unbelief_then_a_circumstantial_relation_would_be_excluded
    {A : Type}
    (relatesToUnbelief namesSpecificKind : A → Prop)
    (apostasy : A)
    (notSpecific : ¬ namesSpecificKind apostasy)
    (proposedRule : ∀ a, relatesToUnbelief a → namesSpecificKind a) :
    ¬ relatesToUnbelief apostasy := fun h => notSpecific (proposedRule apostasy h)

/-- II-II.12.1, s. c.. Aquinas reads the departure in John 6 with the earlier statement about those who did not believe, supplying an instance of the connection. -/
theorem john_connects_the_departure_of_disciples_with_preceding_unbelief
    {P : Type}
    (formerlyDisciple departs lacksBelief : P → Prop)
    (follower : P)
    (earlierRelation : formerlyDisciple follower)
    (johannineDeparture : departs follower)
    (earlierSaying : lacksBelief follower) :
    ∃ p, formerlyDisciple p ∧ departs p ∧ lacksBelief p := ⟨follower, earlierRelation, johannineDeparture, earlierSaying⟩

/-- II-II.12.1, ad 1. The reply locates the Sirach objection in the departure of the will from an obligation, which Aquinas distinguishes from departing from faith. -/
theorem turning_ones_will_from_a_command_can_occur_while_belief_is_retained
    {P : Type}
    (turnsFromCommand retainsBelief : P → Prop)
    (person : P)
    (disobedience : turnsFromCommand person)
    (assent : retainsBelief person) :
    ¬ (∀ p, turnsFromCommand p → ¬ retainsBelief p) := fun h => h person disobedience assent

/-- II-II.12.1, ad 2. Aquinas uses the analogy of a sign of health and recalls that inward faith can be expressed in exterior words and deeds. -/
theorem a_sign_of_withdrawal_can_be_called_by_the_name_of_what_it_signifies
    {S A : Type}
    (signifies : S → A → Prop)
    (innerDeparture : A → Prop)
    (calledSignOfDeparture : S → Prop)
    (sign : S)
    (act : A)
    (outwardSign : signifies sign act)
    (condition : innerDeparture act)
    (naming : ∀ s a, signifies s a → innerDeparture a → calledSignOfDeparture s) :
    calledSignOfDeparture sign := naming sign act outwardSign condition

/-- II-II.12.1, ad 3. The reply distinguishes the history of losing a previously held faith from the kind of state at which the movement ends. -/
theorem a_path_of_departure_can_end_in_a_state_without_determining_an_additional_species_of_that_state
    {P S : Type}
    (endsIn : P → S)
    (onceProfessed : P → Prop)
    (former newcomer : P)
    (sameTerm : endsIn former = endsIn newcomer)
    (history : onceProfessed former ∧ ¬ onceProfessed newcomer) :
    ¬ (∀ p q, endsIn p = endsIn q → (onceProfessed p ↔ onceProfessed q)) := fun h => history.2 ((h former newcomer sameTerm).1 history.1)

/-- II-II.12.2, arg. 1. Aquinas’s objector cites Ambrose’s testimony about Christian soldiers responding to Julian in the defense of the commonwealth. -/
theorem the_case_of_julians_soldiers_supplies_a_report_of_civic_obedience_despite_religious_departure
    {P : Type}
    (departedFromFaith receivedCivicObedience : P → Prop)
    (julian : P)
    (historicalDescription : departedFromFaith julian)
    (ambrose : receivedCivicObedience julian) :
    ¬ (∀ p, departedFromFaith p → ¬ receivedCivicObedience p) := fun h => h julian historicalDescription ambrose

/-- II-II.12.2, arg. 2. The objection invokes Joseph serving Pharaoh, Daniel serving Nebuchadnezzar and Mordecai serving Ahasuerus as examples of civil service. -/
theorem service_to_a_ruler_outside_ones_faith_is_attested_in_the_biblical_examples
    {P : Type}
    (sharesConfession serves : P → P → Prop)
    (joseph pharaoh : P)
    (egyptianOffice : serves joseph pharaoh)
    (differentProfession : ¬ sharesConfession joseph pharaoh) :
    ∃ p q, serves p q ∧ ¬ sharesConfession p q := ⟨joseph, pharaoh, egyptianOffice, differentProfession⟩

/-- II-II.12.2, arg. 3. The objection argues by parity from apostasy to all faults and challenges the all-faults rule with a counterexample. -/
theorem a_general_rule_deposing_a_ruler_for_every_fault_would_be_refuted_by_an_ordinary_fault
    {P : Type}
    (hasFault retainsCivilTitle : P → Prop)
    (ruler : P)
    (fault : hasFault ruler)
    (office : retainsCivilTitle ruler) :
    ¬ (∀ p, hasFault p → ¬ retainsCivilTitle p) := fun h => h ruler fault office

/-- II-II.12.2, s. c.. The opposing authority cites Gregory VII and a decretal. This selected reading isolates the institutional judgment presupposed by the cited rule. -/
theorem the_medieval_decree_cited_in_the_dispute_makes_release_from_an_oath_depend_on_a_judgment
    {T : Type}
    (specifiedByDecree declaredReleased : T → Prop)
    (oath : T)
    (historicalJudgment : specifiedByDecree oath)
    (decretalRule : ∀ t, specifiedByDecree t → declaredReleased t) :
    ∃ t, specifiedByDecree t ∧ declaredReleased t := ⟨oath, historicalJudgment, decretalRule oath historicalJudgment⟩

/-- II-II.12.2, ad 1. Aquinas qualifies what Julian’s Christian subjects obeyed and locates the episode in circumstances where the early church lacked temporal power. -/
theorem limited_civic_compliance_in_the_julian_example_is_distinct_from_religious_assent
    {A : Type}
    (civicCommand conflictsWithFaith complies : A → Prop)
    (act : A)
    (publicService : civicCommand act)
    (religiousLimit : ¬ conflictsWithFaith act)
    (historicalCompliance : complies act) :
    ∃ a, civicCommand a ∧ complies a ∧ ¬ conflictsWithFaith a := ⟨act, publicService, historicalCompliance, religiousLimit⟩

/-- II-II.12.2, ad 2. Aquinas distinguishes rulers who never professed the faith from those described as having subsequently abandoned a prior profession. -/
theorem the_jurisdictional_argument_cannot_start_from_an_earlier_profession_that_never_occurred
    {P : Type}
    (priorProfession boundThroughFormerProfession : P → Prop)
    (ruler : P)
    (neverProfessed : ¬ priorProfession ruler)
    (historicalPrecondition : ∀ p, boundThroughFormerProfession p → priorProfession p) :
    ¬ boundThroughFormerProfession ruler := fun h => neverProfessed (historicalPrecondition ruler h)

/-- II-II.12.2, ad 3. The reply distinguishes complete withdrawal from faith from another fault compatible with continued assent. -/
theorem the_scope_of_the_apostasy_argument_does_not_extend_by_definition_to_every_fault
    {A : Type}
    (moralFault abandonsFaith : A → Prop)
    (particularFault : A)
    (wrong : moralFault particularFault)
    (assentRetained : ¬ abandonsFaith particularFault) :
    ¬ (∀ a, moralFault a → abandonsFaith a) := fun h => assentRetained (h particularFault wrong)

end Aquinas.KindsOfDepartureDisputed
