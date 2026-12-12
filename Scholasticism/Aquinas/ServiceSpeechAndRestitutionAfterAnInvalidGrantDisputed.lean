import Scholasticism.Aquinas.FreeServiceAttachedGoodsAndTheTitlesOfTransferDisputed

namespace Aquinas.ServiceSpeechAndRestitutionAfterAnInvalidGrantDisputed

/-- II-II.100.5, arg. 1. The objection appeals to recompense for service to the Church. Inferring a purchase requires identifying evidence of worthiness with something given as the price of a benefice. -/
theorem gregorys_commendation_of_service_to_the_church_only_implies_a_purchase_if_service_is_the_consideration
    {P : Type}
    (served consideredWorthy paidPrice : P → Prop)
    (minister : P)
    (service : served minister)
    (gregory : ∀ p, served p → consideredWorthy p)
    (transfer : ∀ p, consideredWorthy p → paidPrice p) :
    paidPrice minister := transfer minister (gregory minister service)

/-- II-II.100.5, arg. 2. The objector compares two partial motives for conferring office. A grant due to an affection of kinship without consideration tests any inference from partiality alone to contractual exchange. -/
theorem kinship_and_rendered_service_can_supply_different_kinds_of_motive_for_a_grant
    {A : Type}
    (favorsKin exchangesBenefit : A → Prop)
    (kinGrant : A)
    (kinship : favorsKin kinGrant)
    (noConsideration : ¬ exchangesBenefit kinGrant) :
    ¬ (∀ a, favorsKin a → exchangesBenefit a) := fun h => noConsideration (h kinGrant kinship)

/-- II-II.100.5, arg. 3. The objector says a grant made at someone’s request appears gratuitous. The conclusion excludes simony only if the petitioner’s influence has no role as consideration. -/
theorem the_objection_moves_from_a_request_to_a_gratuitous_grant_by_assuming_no_favor_is_being_bought
    {A : Type}
    (onRequest gratuitous exchanged : A → Prop)
    (presumption : ∀ a, onRequest a → gratuitous a)
    (exclusion : ∀ a, gratuitous a → ¬ exchanged a) :
    ∀ a, onRequest a → ¬ exchanged a := fun a h => exclusion a (presumption a h)

/-- II-II.100.5, arg. 4. The objector adduces the hypocrite, who seeks praise by appearing to perform spiritual works. The case tests the claim that every pursuit of praise constitutes spiritual exchange. -/
theorem seeking_human_praise_is_not_alone_sufficient_for_a_sale_of_something_spiritual
    {P : Type}
    (seeksPraise sellsSpiritual : P → Prop)
    (hypocrite : P)
    (motive : seeksPraise hypocrite)
    (noSale : ¬ sellsSpiritual hypocrite) :
    ¬ (∀ p, seeksPraise p → sellsSpiritual p) := fun h => noSale (h hypocrite motive)

/-- II-II.100.5, s. c.. The contrary cites a threefold list. On the cited canon’s condition of private gain, the service case comes within the rule even when the return need not be money. -/
theorem urban_counts_service_speech_and_money_when_the_grant_is_made_for_private_gain
    {T : Type}
    (privateGain giftOfSpeech giftOfService cash simony : T → Prop)
    (transaction : T)
    (personal : privateGain transaction)
    (service : giftOfService transaction)
    (urban : ∀ t, privateGain t → (giftOfSpeech t ∨ giftOfService t ∨ cash t) → simony t) :
    simony transaction := urban transaction personal (Or.inr (Or.inl service))

/-- II-II.100.5, ad 1. The reply interprets Gregory’s case as devoted service ordered to an ecclesial good. Service bargained for private temporal advantage has a different role, even though each case includes an act of service. -/
theorem work_done_for_the_church_can_establish_worthiness_without_being_a_service_traded_for_office
    {A : Type}
    (evidenceOfWorth tradedForOffice : A → Prop)
    (devotedWork : A)
    (devotion : evidenceOfWorth devotedWork)
    (freeService : ¬ tradedForOffice devotedWork) :
    ¬ (∀ a, evidenceOfWorth a → tradedForOffice a) := fun h => freeService (h devotedWork devotion)

/-- II-II.100.5, ad 2. Aquinas condemns the purely partial choice but distinguishes its classification from simony. A bargained-for benefit to relatives adds the exchange otherwise missing. -/
theorem a_gratuitous_grant_motivated_by_kinship_and_a_bargain_to_provide_for_relatives_have_different_conditions
    {A : Type}
    (favorsKin exchanged : A → Prop)
    (favor bargain : A)
    (kinship : favorsKin favor)
    (gratuitous : ¬ exchanged favor)
    (condition : exchanged bargain) :
    (∃ a, favorsKin a ∧ ¬ exchanged a) ∧ exchanged bargain := ⟨⟨favor, kinship, gratuitous⟩, condition⟩

/-- II-II.100.5, ad 3. Aquinas distinguishes an objectively appropriate choice of a worthy candidate from the possibility that the grantor aims chiefly at favor. Conduct and intention can therefore receive distinct evaluations. -/
theorem the_candidates_worthiness_does_not_by_itself_establish_the_grantors_intention
    {A : Type}
    (worthyRecipient seeksFavor : A → Prop)
    (grant : A)
    (merits : worthyRecipient grant)
    (privateAim : seeksFavor grant) :
    ¬ (∀ a, worthyRecipient a → ¬ seeksFavor a) := fun h => h grant merits privateAim

/-- II-II.100.5, ad 4. The reply attributes display to the hypocrite and distinguishes display from giving another a spiritual good. On that difference the case falls outside the proposed species of exchange. -/
theorem displaying_a_spiritual_work_for_praise_does_not_supply_the_transfer_required_for_a_sale
    {A : Type}
    (display transfersSpiritual sellsSpiritual : A → Prop)
    (ostentation : A)
    (outward : display ostentation)
    (noTransfer : ¬ transfersSpiritual ostentation)
    (saleRule : ∀ a, sellsSpiritual a → transfersSpiritual a) :
    display ostentation ∧ ¬ sellsSpiritual ostentation := ⟨outward, fun h => noTransfer (saleRule ostentation h)⟩

/-- II-II.100.6, arg. 1. The objection adduces a character that endures after consecration. Its objection to losing everything has force even before the answer distinguishes character, grace, and permission to exercise an office. -/
theorem an_indelible_sacramental_character_tests_an_unqualified_claim_that_every_effect_of_a_wrongful_acquisition_is_lost
    {G : Type}
    (received lost : G → Prop)
    (character : G)
    (imprint : received character)
    (indelible : ¬ lost character) :
    ¬ (∀ g, received g → lost g) := fun h => indelible (h character imprint)

/-- II-II.100.6, arg. 2. The objector reasons from a command to the power to confer. The inference assumes both that this particular command binds and that one ought not receive from someone without the requisite power. -/
theorem the_argument_from_episcopal_command_requires_an_obligation_to_receive_orders_in_the_case_in_question
    {P : Type}
    (issuesCommand binds mayConfer : P → Prop)
    (bishop : P)
    (command : issuesCommand bishop)
    (obedience : ∀ p, issuesCommand p → binds p)
    (reception : ∀ p, binds p → mayConfer p) :
    mayConfer bishop := reception bishop (obedience bishop command)

/-- II-II.100.6, arg. 3. The objection appeals to voluntariness in determining the recipient’s guilt. Whether an invalid acquisition yields a title is a further question addressed in the reply. -/
theorem another_persons_action_without_the_recipients_consent_excludes_guilt_on_the_voluntariness_premise
    {P : Type}
    (voluntary personallyGuilty : P → Prop)
    (recipient : P)
    (withoutConsent : ¬ voluntary recipient)
    (imputability : ∀ p, personallyGuilty p → voluntary p) :
    ¬ personallyGuilty recipient := fun h => withoutConsent (imputability recipient h)

/-- II-II.100.6, arg. 4. The objection cites a college implicated in the original transaction. The principle excluding profit from one’s wrong restricts the set of proper recipients, without yet deciding every possible act of restitution. -/
theorem restitution_to_every_recipient_would_be_unjustified_if_one_possible_recipient_would_profit_from_its_own_wrong
    {P : Type}
    (profitsFromOwnWrong properRecipient : P → Prop)
    (accomplice : P)
    (gain : profitsFromOwnWrong accomplice)
    (equity : ∀ p, properRecipient p → ¬ profitsFromOwnWrong p) :
    ¬ properRecipient accomplice := fun h => equity accomplice h gain

/-- II-II.100.6, arg. 5. The objector invokes a solemn vow made after entry and rejects release from the vow merely for a fault. The inference to retention of a place in one house requires an additional premise connecting profession and location. -/
theorem continued_vow_obligation_preserves_a_specific_placement_only_if_the_vow_entails_that_placement
    {P : Type}
    (vowBinds retainsPlacement : P → Prop)
    (professed : P)
    (profession : vowBinds professed)
    (localPremise : ∀ p, vowBinds p → retainsPlacement p) :
    retainsPlacement professed := localPremise professed profession

/-- II-II.100.6, arg. 6. The objector distinguishes God’s judgment of the heart from an external penalty. The conjunction suffices against a rule that would attach that penalty to every instance of the inward fault. -/
theorem an_interior_intent_can_meet_a_moral_description_without_meeting_the_conditions_for_external_penalty
    {A : Type}
    (faultInWill outwardGround : A → Prop)
    (intention : A)
    (wrongWill : faultInWill intention)
    (purelyInterior : ¬ outwardGround intention) :
    ¬ (∀ a, faultInWill a → outwardGround a) := fun h => purelyInterior (h intention wrongWill)

/-- II-II.100.6, arg. 7. The objection argues from promotion by dispensation to retention, which it treats as a lesser privilege. This excludes universal deprivation on its ordering premise. -/
theorem a_case_of_dispensation_tests_an_absolute_rule_of_deprivation
    {P : Type}
    (dispensedForPromotion mayRetain : P → Prop)
    (person : P)
    (dispensation : dispensedForPromotion person)
    (ranking : ∀ p, dispensedForPromotion p → mayRetain p) :
    ¬ (∀ p, ¬ mayRetain p) := fun h => h person (ranking person dispensation)

/-- II-II.100.6, s. c.. The contrary directs its judgment toward the dignity or charge acquired by a bargain. Its terms alone do not specify the loss of every sacramental effect. -/
theorem the_cited_canon_denies_a_title_to_the_dignity_acquired_in_a_priced_promotion
    {P G : Type}
    (bought holdsGoodTitle : P → G → Prop)
    (recipient : P)
    (dignity : G)
    (exchange : bought recipient dignity)
    (canon : ∀ p g, bought p g → ¬ holdsGoodTitle p g) :
    ¬ holdsGoodTitle recipient dignity := canon recipient dignity exchange

/-- II-II.100.6, ad 1. The reply expressly separates the sacrament’s character from grace and the right of exercise. The stated historical case is sufficient to refute identification of the character with either of the latter two effects. -/
theorem the_character_of_orders_can_remain_while_lawful_exercise_and_grace_are_absent
    {P : Type}
    (character grace lawfulExercise : P → Prop)
    (recipient : P)
    (marked : character recipient)
    (noGrace : ¬ grace recipient)
    (suspended : ¬ lawfulExercise recipient) :
    (¬ (∀ p, character p → grace p)) ∧ ¬ (∀ p, character p → lawfulExercise p) := ⟨fun h => noGrace (h recipient marked), fun h => suspended (h recipient marked)⟩

/-- II-II.100.6, ad 2. The reply rejects the supposed duty where the unlawful act is known. It separately distinguishes uncertainty about the fact and other kinds of wrongdoing by the bishop. -/
theorem a_command_cannot_bind_someone_to_cooperate_in_an_unlawful_act_of_ordination
    {A : Type}
    (knowinglyCooperates bindingCommand : A → Prop)
    (reception : A)
    (knowledge : knowinglyCooperates reception)
    (limit : ∀ a, bindingCommand a → ¬ knowinglyCooperates a) :
    ¬ bindingCommand reception := fun h => limit reception h knowledge

/-- II-II.100.6, ad 3. The reply separates punishment for a voluntary fault from the effect of a defective transfer. Its examples also qualify restitution according to knowledge, refusal, and subsequent consent. -/
theorem a_defective_title_can_explain_the_loss_of_an_acquisition_even_where_the_recipient_is_personally_innocent
    {P : Type}
    (personallyInnocent lacksTitle : P → Prop)
    (goodFaithRecipient : P)
    (withoutFault : personallyInnocent goodFaithRecipient)
    (defectiveTransfer : lacksTitle goodFaithRecipient) :
    ¬ (∀ p, personallyInnocent p → ¬ lacksTitle p) := fun h => h goodFaithRecipient withoutFault defectiveTransfer

/-- II-II.100.6, ad 4. The reply assigns restitution to the injured church while taking account of the parties who would benefit. It separately discusses the different case in which the entire college is complicit. -/
theorem the_fault_of_a_prelate_need_not_be_imputed_to_every_member_of_the_injured_church
    {P : Type}
    (memberOfChurch complicit : P → Prop)
    (innocentMember : P)
    (membership : memberOfChurch innocentMember)
    (noParticipation : ¬ complicit innocentMember) :
    ¬ (∀ p, memberOfChurch p → complicit p) := fun h => noParticipation (h innocentMember membership)

/-- II-II.100.6, ad 5. Aquinas distinguishes the original admission from possible later readmission in the historical cases he enumerates. Lack of title to the original placement is consistent with a new title granted later. -/
theorem resignation_of_a_defective_admission_and_a_fresh_admission_are_distinct_acts
    {A : Type}
    (validTitle : A → Prop)
    (original renewed : A)
    (firstDefect : ¬ validTitle original)
    (newGrant : validTitle renewed) :
    original ≠ renewed := fun h => firstDefect (h ▸ newGrant)

/-- II-II.100.6, ad 6. Aquinas distinguishes the divine judgment of intent from the conditions for ecclesiastical deprivation. The inward case gives a counterexample to the universal inference from need for repentance to external resignation. -/
theorem an_intention_that_requires_repentance_need_not_incur_the_external_penalty_of_resignation
    {A : Type}
    (repentanceDue resignationDue : A → Prop)
    (mentalIntention : A)
    (moralJudgment : repentanceDue mentalIntention)
    (noExternalAct : ¬ resignationDue mentalIntention) :
    ¬ (∀ a, repentanceDue a → resignationDue a) := fun h => noExternalAct (h mentalIntention moralJudgment)

/-- II-II.100.6, ad 7. The reply enumerates levels of dispensation in its historical canonical setting. It expressly distinguishes exercise of higher orders in the same church from reception of prelacy. -/
theorem a_dispensation_to_exercise_orders_in_the_same_church_need_not_confer_prelacy
    {P : Type}
    (mayExerciseHigherOrders mayTakePrelacy : P → Prop)
    (recipient : P)
    (dispensed : mayExerciseHigherOrders recipient)
    (reserved : ¬ mayTakePrelacy recipient) :
    ¬ (∀ p, mayExerciseHigherOrders p → mayTakePrelacy p) := fun h => reserved (h recipient dispensed)

end Aquinas.ServiceSpeechAndRestitutionAfterAnInvalidGrantDisputed
