import Scholasticism.Lombard.DecalogueAndVeracityArguments
import Scholasticism.Aquinas.TheBeginnerThePromiseOfEntryAndTheTimeForTrialDisputed

namespace Aquinas.FormationTheClaimsOfParentsAndTheDurationOfPastoralCareDisputed

/-- II-II.189.5, arg. 1. The objection applies the age and free-will requirements of a decretal to every reception. The reply distinguishes tonsure with solemn profession from reception for upbringing. The earlier result proves there can be a resident who has not made a solemn profession. -/
theorem a_historical_canonical_age_for_profession_is_not_an_age_for_every_kind_of_reception_into_a_community
    {P : Type}
    (welcomed eligible professed : P → Prop)
    (child : P)
    (care : welcomed child)
    (age : ¬ eligible child)
    (law : ∀ p, professed p → eligible p) :
    ∃ p, welcomed p ∧ ¬ professed p := Aquinas.EntranceAndCommitment.receiving_upbringing_in_a_community_and_being_capable_of_solemn_profession_differ welcomed eligible professed child care age law

/-- II-II.189.5, ad 1. Aquinas assigns the two acts different effects. Receiving education does not establish the enduring effects of solemn profession, even under the historical custom he reports. -/
theorem eligibility_for_upbringing_can_precede_eligibility_for_a_solemn_profession_under_the_cited_rules
    {P : Type}
    (welcomed eligible professed : P → Prop)
    (child : P)
    (care : welcomed child)
    (age : ¬ eligible child)
    (law : ∀ p, professed p → eligible p) :
    ∃ p, welcomed p ∧ ¬ professed p := a_historical_canonical_age_for_profession_is_not_an_age_for_every_kind_of_reception_into_a_community welcomed eligible professed child care age law

/-- II-II.189.5, arg. 2. The objection treats penance as the purpose of entering a community and reasons that this purpose does not apply to children. Aquinas makes formation the primary end and avoidance of occasions of sin a consequent end. A learner’s ability to receive instruction supplies an independent reason. -/
theorem the_secondary_penitential_use_of_a_discipline_does_not_make_an_earlier_fault_a_condition_of_learning_from_it
    {P : Type}
    (teachable previouslyAtFault benefits : P → Prop)
    (child : P)
    (learning : teachable child)
    (prior : ¬ previouslyAtFault child)
    (formation : ∀ p, teachable p → benefits p) :
    benefits child ∧ ¬ (∀ p, benefits p → previouslyAtFault p) := ⟨formation _ learning,fun all => prior (all _ (formation _ learning))⟩

/-- II-II.189.5, ad 2. An educational use need not presuppose a personally committed offense. This proof separates benefiting from instruction from the specific penitential use of the institution. -/
theorem the_capacity_to_be_formed_can_supply_a_reason_for_upbringing_apart_from_the_secondary_use_of_penance
    {P : Type}
    (teachable previouslyAtFault benefits : P → Prop)
    (child : P)
    (learning : teachable child)
    (prior : ¬ previouslyAtFault child)
    (formation : ∀ p, teachable p → benefits p) :
    benefits child ∧ ¬ (∀ p, benefits p → previouslyAtFault p) := the_secondary_penitential_use_of_a_discipline_does_not_make_an_earlier_fault_a_condition_of_learning_from_it teachable previouslyAtFault benefits child learning prior formation

/-- II-II.189.5, arg. 3. The objector uses a prohibition concerning oaths before fourteen. Aquinas explicitly rejects compulsion and then distinguishes the effect attributed to a free deliberate act in conscience from its recognition in the historical ecclesiastical forum. The proof preserves both distinctions. -/
theorem a_canon_against_compelling_an_oath_does_not_identify_moral_deliberation_with_enforceability_in_an_ecclesiastical_forum
    {P : Type}
    (deliberate freePromise recognizedInForum boundInConscience : P → Prop)
    (person : P)
    (will : deliberate person ∧ freePromise person)
    (age : ¬ recognizedInForum person)
    (fidelity : ∀ p, deliberate p → freePromise p → boundInConscience p) :
    boundInConscience person ∧ ¬ recognizedInForum person := ⟨fidelity _ will.1 will.2,age⟩

/-- II-II.189.5, ad 3. The model assumes a freely made simple promise with the use of reason, and a case below the canonical condition for enforcement. It leaves untouched the separate issue of permission of adults discussed in the next reply. -/
theorem aquinas_distinguishes_a_freely_deliberated_simple_promise_in_conscience_from_its_historical_legal_effect
    {P : Type}
    (deliberate freePromise recognizedInForum boundInConscience : P → Prop)
    (person : P)
    (will : deliberate person ∧ freePromise person)
    (age : ¬ recognizedInForum person)
    (fidelity : ∀ p, deliberate p → freePromise p → boundInConscience p) :
    boundInConscience person ∧ ¬ recognizedInForum person := a_canon_against_compelling_an_oath_does_not_identify_moral_deliberation_with_enforceability_in_an_ecclesiastical_forum deliberate freePromise recognizedInForum boundInConscience person will age fidelity

/-- II-II.189.5, arg. 4. The objection infers wrongfulness from lawful revocability. Aquinas reads Numbers 30 as allowing a parent to set aside the undertaking without censuring the person for making it. A revocable undertaking can be made within the capacity the source attributes to that person. -/
theorem the_power_to_revoke_under_numbers_thirty_does_not_by_itself_imply_that_the_original_undertaking_was_wrong
    {V : Type}
    (mayMake revocable wrongful : V → Prop)
    (vow : V)
    (numbers : mayMake vow ∧ revocable vow)
    (wrong : ∀ v, mayMake v → ¬ wrongful v) :
    revocable vow ∧ ¬ (∀ v, revocable v → wrongful v) := ⟨numbers.2,fun all => wrong _ numbers.1 (all _ numbers.2)⟩

/-- II-II.189.5, ad 4. The checked example concerns the distinction between making a promise and possessing authority to make it irrevocable. Its scope is the order represented in the cited text. -/
theorem a_revocable_promise_can_be_within_the_promisers_limited_capacity_without_prejudicing_the_authority_to_revoke
    {V : Type}
    (mayMake revocable wrongful : V → Prop)
    (vow : V)
    (numbers : mayMake vow ∧ revocable vow)
    (wrong : ∀ v, mayMake v → ¬ wrongful v) :
    revocable vow ∧ ¬ (∀ v, revocable v → wrongful v) := the_power_to_revoke_under_numbers_thirty_does_not_by_itself_imply_that_the_original_undertaking_was_wrong mayMake revocable wrongful vow numbers wrong

/-- II-II.189.5, s. c.. Matthew 19 rebukes obstructing the children. Origen directs the disciples to consider the benefit of the children. The proof identifies the beneficiary and retrieves permission for the specified act of reception. It does not give this act the effects of a solemn commitment. -/
theorem origens_reading_of_let_the_children_come_supports_receiving_a_child_for_the_childs_benefit
    {P : Type}
    (young beneficialReception mayReceive : P → Prop)
    (child : P)
    (children : young child)
    (origen : beneficialReception child)
    (saying : ∀ p, young p → beneficialReception p → mayReceive p) :
    young child ∧ mayReceive child := ⟨children,saying _ children origen⟩

/-- II-II.189.6, arg. 1. The objection invokes Exodus 20 and First Timothy 5 on the responsibility to parents. Lombard’s exposition of the same command distinguishes due reverence from provision of necessities. Where necessities genuinely remain unmet, showing respect alone does not settle the objection. -/
theorem where_necessary_aid_is_owed_the_reverence_of_the_entrant_alone_does_not_fulfill_the_command_to_honor_parents
    {P : Type}
    (respectful helper : P)
    (reveres supplies honors : P → Prop)
    (sense : ∀ p, honors p ↔ reveres p ∧ supplies p)
    (courtesy : reveres respectful)
    (unprovided : ¬ supplies respectful)
    (helpGiven : supplies helper)
    (disrespect : ¬ reveres helper) :
    (¬ honors respectful ∧ ¬ honors helper) ∧ ¬ (∀ p, reveres p → honors p) ∧ ¬ (∀ p, supplies p → honors p) := Lombard.honor_of_parents_requires_both_due_reverence_and_provision_of_necessities respectful helper reveres supplies honors sense courtesy unprovided helpGiven disrespect

/-- II-II.189.6, ad 1. Aquinas extends the service due to parents to prayer, reverence, and fitting assistance. The circumstances and a person’s state can change the mode of aid. The earlier limit remains where real necessities are unmet. This comparison makes provision relative to what is actually needed. -/
theorem honor_can_be_preserved_by_appropriate_aid_and_reverence_in_a_new_state_while_anothers_unprovided_need_remains_a_real_limit
    {P : Type}
    (applicant respectful helper : P)
    (reveres supplies honors : P → Prop)
    (sense : ∀ p, honors p ↔ reveres p ∧ supplies p)
    (courtesy : reveres respectful)
    (unprovided : ¬ supplies respectful)
    (helpGiven : supplies helper)
    (disrespect : ¬ reveres helper)
    (arrangements : reveres applicant ∧ supplies applicant) :
    honors applicant ∧ ¬ honors respectful ∧ ¬ honors helper := ⟨(sense _).2 arrangements,(where_necessary_aid_is_owed_the_reverence_of_the_entrant_alone_does_not_fulfill_the_command_to_honor_parents respectful helper reveres supplies honors sense courtesy unprovided helpGiven disrespect).1⟩

/-- II-II.189.6, arg. 2. The objection argues from a slave’s historical legal status to a child’s relation to a parent. Aquinas denies that the natural relation of filiation gives a parent an identical power over the person’s disposition. The checked argument identifies the missing bridge. -/
theorem the_historical_analogy_with_servitude_requires_a_rule_transferring_the_power_to_dispose_of_a_person
    {P : Type}
    (owesFilialDuty canChooseVocation : P → Prop)
    (child : P)
    (filiation : owesFilialDuty child)
    (personalChoice : canChooseVocation child) :
    owesFilialDuty child ∧ ¬ (∀ p, owesFilialDuty p → ¬ canChooseVocation p) := ⟨filiation,fun all => all _ filiation personalChoice⟩

/-- II-II.189.6, ad 2. Holding an obligation toward someone does not settle every decision concerning one’s vocation. Aquinas’s distinction leaves intact independent responsibilities of aid in cases of necessity. -/
theorem filiation_and_personal_choice_of_vocation_can_coexist_without_canceling_the_duty_of_aid
    {P : Type}
    (owesFilialDuty canChooseVocation : P → Prop)
    (child : P)
    (filiation : owesFilialDuty child)
    (personalChoice : canChooseVocation child) :
    owesFilialDuty child ∧ ¬ (∀ p, owesFilialDuty p → ¬ canChooseVocation p) := the_historical_analogy_with_servitude_requires_a_rule_transferring_the_power_to_dispose_of_a_person owesFilialDuty canChooseVocation child filiation personalChoice

/-- II-II.189.6, arg. 3. The objection compares duties to parents with monetary debts. Aquinas distinguishes an account or determinate debt payable from available means, and the impossibility of full payment. In the latter case he requires surrendering available property and distinguishes a property claim from a claim over a free person. -/
theorem a_money_debt_can_bind_the_debtors_available_goods_without_giving_the_creditor_title_to_the_person
    {P : Type}
    (owesMoney hasAvailableGoods mustYieldGoods personPledged : P → Prop)
    (debtor : P)
    (debt : owesMoney debtor ∧ hasAvailableGoods debtor)
    (surrender : ∀ p, owesMoney p → hasAvailableGoods p → mustYieldGoods p)
    (status : ¬ personPledged debtor) :
    mustYieldGoods debtor ∧ ¬ (∀ p, owesMoney p → personPledged p) := ⟨surrender _ debt.1 debt.2,fun all => status (all _ debt.1)⟩

/-- II-II.189.6, ad 3. The reply uses the civil law distinction within its historical argument. The proof marks which property obligation survives the inability to pay in full, without inferring ownership of the debtor from it. -/
theorem an_obligation_to_render_available_property_does_not_give_a_creditor_an_unlimited_claim_to_the_free_person
    {P : Type}
    (owesMoney hasAvailableGoods mustYieldGoods personPledged : P → Prop)
    (debtor : P)
    (debt : owesMoney debtor ∧ hasAvailableGoods debtor)
    (surrender : ∀ p, owesMoney p → hasAvailableGoods p → mustYieldGoods p)
    (status : ¬ personPledged debtor) :
    mustYieldGoods debtor ∧ ¬ (∀ p, owesMoney p → personPledged p) := a_money_debt_can_bind_the_debtors_available_goods_without_giving_the_creditor_title_to_the_person owesMoney hasAvailableGoods mustYieldGoods personPledged debtor debt surrender status

/-- II-II.189.6, s. c.. Matthew 4 describes James and John leaving the nets and their father. Hilary interprets this as freedom from household custom. The argument concerns a continuing custom and does not establish that a child may leave a genuinely unsupported parent. -/
theorem the_call_of_james_and_john_gives_a_case_of_leaving_the_parental_house_to_follow
    {P : Type}
    (leavesHouse follows boundToRemainByCustom : P → Prop)
    (james : P)
    (matthew : leavesHouse james ∧ follows james)
    (hilary : ∀ p, leavesHouse p → follows p → ¬ boundToRemainByCustom p) :
    follows james ∧ ¬ boundToRemainByCustom james := ⟨matthew.2,hilary _ matthew.1 matthew.2⟩

/-- II-II.189.7, arg. 1. Gregory’s warning from Proverbs concerns the seriousness of assuming care of others. The reply distinguishes obligation throughout tenure from an obligation to retain the office for life. A later time outside the tenure does not violate the conditional duty as such. -/
theorem a_priest_can_owe_care_while_holding_a_parish_without_being_bound_to_hold_it_forever
    {T : Type}
    (holds owesCare : T → Prop)
    (now later : T)
    (appointment : holds now)
    (release : ¬ holds later)
    (responsibility : ∀ t, holds t → owesCare t) :
    owesCare now ∧ ¬ (∀ t, holds t) := ⟨responsibility _ appointment,fun all => release (all _)⟩

/-- II-II.189.7, ad 1. The formal example requires care whenever the office is held and specifies a later time when tenure has ended. It distinguishes the duration of the office from the seriousness of duties within it. -/
theorem gregorys_surety_entails_a_duty_during_tenure_and_does_not_by_itself_impose_perpetuity_of_tenure
    {T : Type}
    (holds owesCare : T → Prop)
    (now later : T)
    (appointment : holds now)
    (release : ¬ holds later)
    (responsibility : ∀ t, holds t → owesCare t) :
    owesCare now ∧ ¬ (∀ t, holds t) := a_priest_can_owe_care_while_holding_a_parish_without_being_bound_to_hold_it_forever holds owesCare now later appointment release responsibility

/-- II-II.189.7, arg. 2. The objector supposes all pastors leave and the people lack care. Jerome’s reply to Vigilantius points out the distance between allowing a choice and predicting that everyone will take it. A person electing to remain supplies a counterexample to universal departure despite universal permission. -/
theorem permission_for_one_cleric_to_seek_entry_does_not_imply_that_every_cleric_will_leave
    {P : Type}
    (permitted leaves : P → Prop)
    (one remains : P)
    (liberty : ∀ p, permitted p)
    (vocation : leaves one)
    (continuing : ¬ leaves remains) :
    (∀ p, permitted p) ∧ (∃ p, leaves p) ∧ ¬ (∀ p, leaves p) := ⟨liberty,⟨_,vocation⟩,fun all => continuing (all _)⟩

/-- II-II.189.7, ad 2. Jerome gives the further analogy of universal celibacy. The model separates permission distributed to each individual from universal actual exercise; it leaves the responsibilities for continuity of care in place. -/
theorem jeromes_response_to_the_universal_departure_argument_distinguishes_distributed_permission_from_universal_exercise
    {P : Type}
    (permitted leaves : P → Prop)
    (one remains : P)
    (liberty : ∀ p, permitted p)
    (vocation : leaves one)
    (continuing : ¬ leaves remains) :
    (∀ p, permitted p) ∧ (∃ p, leaves p) ∧ ¬ (∀ p, leaves p) := permission_for_one_cleric_to_seek_entry_does_not_imply_that_every_cleric_will_leave permitted leaves one remains liberty vocation continuing

/-- II-II.189.7, arg. 3. The objection appeals to the excellence of preaching and hearing confessions. Aquinas’s body distinguishes the duration of the priest’s bond from the good of the work performed. The Latin and Dominican editions contain no separately numbered third reply. The proof applies the distinction from the body to the objection. -/
theorem the_excellence_of_conveying_contemplated_truth_does_not_change_a_revocable_charge_into_a_perpetual_one
    {P : Type}
    (ordained hasCharge permanentlyBound : P → Prop)
    (priest : P)
    (order : ordained priest)
    (ministry : hasCharge priest)
    (term : ¬ permanentlyBound priest) :
    ¬ (∀ p, ordained p → hasCharge p → permanentlyBound p) := Aquinas.EntranceAndCommitment.the_possibility_of_leaving_a_revocable_cure_differs_from_a_perpetual_charge ordained hasCharge permanentlyBound priest order ministry term

/-- II-II.189.7, s. c.. The text cited through Gratian gives permission in the described case of a cleric under a bishop. The superior norm and possible local opposition suffice to show that the latter is not an absolute bar. The reading concerns the historical canon Aquinas invokes. -/
theorem the_decree_on_the_cleric_under_a_bishop_provides_an_instance_of_authorized_entry_despite_local_objection
    {P : Type}
    (covered locallyOpposed mayEnter : P → Prop)
    (cleric : P)
    (decree : covered cleric)
    (localJudgment : locallyOpposed cleric)
    (authority : ∀ p, covered p → mayEnter p) :
    mayEnter cleric ∧ ¬ (∀ p, locallyOpposed p → ¬ mayEnter p) := ⟨authority _ decree,fun all => all _ localJudgment (authority _ decree)⟩

end Aquinas.FormationTheClaimsOfParentsAndTheDurationOfPastoralCareDisputed
