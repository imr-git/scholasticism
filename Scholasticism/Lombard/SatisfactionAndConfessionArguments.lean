import Scholasticism.Lombard.RepentanceAndUndividedConversionArguments
namespace Lombard

/-- IV.16.2–3. Worth as a fruit of virtue need not reach the measure for satisfying a given offense. SCTA pl-l4d16c2-d1e115, pl-l4d16c2-d1e124, pl-l4d16c2-d1e152, pl-l4d16c2-d1e158, pl-l4d16c3-d1e115, pl-l4d16c3-d1e118. -/
theorem a_good_work_can_be_a_worthy_fruit_without_being_adequate_satisfaction_for_a_given_offense {Work : Type}
    (small : Work)
    (worthy adequate : Work → Prop)
    (measure : Work → Nat)
    (required : Nat)
    (good : worthy small)
    (shortfall : measure small < required)
    (threshold : ∀ w, adequate w → required ≤ measure w) :
    worthy small ∧ ¬ adequate small := by
  refine ⟨good, ?_⟩
  intro adequateSmall
  have enough := threshold small adequateSmall
  omega

/-- IV.16.4–6. A measure sufficient at the lower threshold can be insufficient for a more serious fault. SCTA pl-l4d16c2-d1e115, pl-l4d16c2-d1e152, pl-l4d16c2-d1e158, pl-l4d16c6-d1e139, pl-l4d16c6-d1e143. -/
theorem different_gravity_can_require_different_measures_of_satisfaction_for_the_same_kind_of_work
    (amount lesser greater : Nat)
    (enough : lesser ≤ amount)
    (shortfall : amount < greater) :
    lesser ≤ amount ∧ ¬ greater ≤ amount := by
  exact ⟨enough, by omega⟩

/-- IV.17.1. A resolution to confess can be fulfilled after remission, without dispensing with the later duty. SCTA pl-l4d17c1-d1e125, pl-l4d17c1-d1e128, pl-l4d17c1-d1e146, pl-l4d17c1-d1e176, pl-l4d17c1-d1e277, pl-l4d17c1-d1e281, pl-l4d17c1-d1e290. -/
theorem the_purpose_to_confess_can_precede_the_spoken_act_while_binding_the_penitent_when_it_becomes_possible {Stage : Type}
    (turn occasion : Stage)
    (contrite intends available uttered forgiven obliged : Stage → Prop)
    (inward : contrite turn)
    (purpose : intends turn)
    (beforeSpeech : ¬ uttered turn)
    (mercy : ∀ t, contrite t → intends t → forgiven t)
    (later : available occasion)
    (precept : ∀ t, available t → obliged t) :
    (forgiven turn ∧ ¬ uttered turn) ∧ obliged occasion := by
  exact ⟨⟨mercy turn inward purpose, beforeSpeech⟩, precept occasion later⟩

/-- IV.17.2–5. Prior inward forgiveness does not exclude the binding obligation at a later suitable opportunity. SCTA pl-l4d17c3-d1e152, pl-l4d17c4-d1e118, pl-l4d17c4-d1e155, pl-l4d17c5-d1e180, pl-l4d17c5-d1e229. -/
theorem an_obligation_to_confess_to_a_priest_when_available_is_consistent_with_prior_inward_remission {Stage : Type}
    (inward meeting : Stage)
    (contrite intends priestHere confessed forgiven due : Stage → Prop)
    (heart : contrite inward)
    (purpose : intends inward)
    (unspoken : ¬ confessed inward)
    (mercy : ∀ t, contrite t → intends t → forgiven t)
    (opportunity : priestHere meeting)
    (precept : ∀ t, priestHere t → due t) :
    forgiven inward ∧ due meeting ∧ ¬ (∀ t, forgiven t → confessed t) := by
  have earlier := the_purpose_to_confess_can_precede_the_spoken_act_while_binding_the_penitent_when_it_becomes_possible inward meeting contrite intends priestHere confessed forgiven due heart purpose unspoken mercy opportunity precept
  exact ⟨earlier.1.1, earlier.2, fun all => earlier.1.2 (all inward earlier.1.1)⟩

/-- IV.16. Lombard distinguishes repentance joined with baptism from reconciliation after grave postbaptismal fault. SCTA pl-l4d16c4-d1e115, pl-l4d16c4-d1e121, pl-l4d16c4-d1e131. -/
theorem the_two_temporal_uses_of_penance_preserve_baptism_and_the_later_need_for_reconciliation {Case : Type}
    (prior later : Case)
    (preBaptism postBaptism grave requiresPenance requiresBaptism requiresReconciliation : Case → Prop)
    (earlier : preBaptism prior)
    (laterFault : postBaptism later)
    (weight : grave later)
    (peter : ∀ x, preBaptism x → requiresPenance x ∧ requiresBaptism x)
    (discipline : ∀ x, postBaptism x → grave x → requiresPenance x ∧ requiresReconciliation x) :
    (requiresPenance prior ∧ requiresBaptism prior) ∧ (requiresPenance later ∧ requiresReconciliation later) := by
  exact ⟨peter prior earlier, discipline later laterFault weight⟩

/-- IV.17. The cited text reads the plural command to the healed as binding each person to appear. SCTA pl-l4d17c3-d1e136. -/
theorem a_personal_command_to_show_oneself_is_not_fulfilled_by_a_representative_appearing_alone {Person : Type}
    (penitent representative : Person)
    (appears meetsPersonalRequirement : Person → Prop)
    (present : appears representative)
    (absent : ¬ appears penitent)
    (appearance : ∀ p, meetsPersonalRequirement p → appears p) :
    ¬ meetsPersonalRequirement penitent ∧ ¬ (∀ p q, appears q → meetsPersonalRequirement p) := by
  have unfulfilled : ¬ meetsPersonalRequirement penitent := fun h => absent (appearance penitent h)
  exact ⟨unfulfilled, fun proxy => unfulfilled (proxy penitent representative present)⟩

/-- IV.17. Lombard answers the objection from what is omitted in the narrative of Peter. SCTA pl-l4d17c2-d1e118, pl-l4d17c2-d1e124, pl-l4d17c5-d1e196. -/
theorem an_unrecorded_act_can_have_occurred_so_ambroses_report_of_peters_tears_does_not_exclude_confession {Episode : Type}
    (confession anotherAct : Episode)
    (occurred recorded : Episode → Prop)
    (silence : ¬ recorded confession)
    (omission : occurred anotherAct ∧ ¬ recorded anotherAct) :
    ¬ (∀ e, ¬ recorded e → ¬ occurred e) ∧ ¬ recorded confession := by
  exact ⟨fun rule => rule anotherAct omission.2 omission.1, silence⟩

/-- IV.17. Chrysostom distinguishes confessing to God from supplying information God previously lacked. SCTA pl-l4d17c2-d1e136, pl-l4d17c2-d1e148. -/
theorem telling_god_a_fault_already_known_cannot_be_what_first_informs_him_of_it {Fault : Type}
    (fault : Fault)
    (knownWhenDone knownBeforeSpeech tellsGod : Fault → Prop)
    (divineWitness : knownWhenDone fault)
    (continuity : ∀ f, knownWhenDone f → knownBeforeSpeech f)
    (confession : tellsGod fault) :
    knownBeforeSpeech fault ∧ ¬ (∀ f, tellsGod f → ¬ knownBeforeSpeech f) := by
  have already := continuity fault divineWitness
  exact ⟨already, fun information => information fault confession already⟩

/-- IV.17. Leo and Lombard distinguish confidential disclosure of a hidden fault from announcing it to the people. SCTA pl-l4d17c2-d1e136, pl-l4d17c2-d1e166, pl-l4d17c3-d1e146, pl-l4d17c4-d1e140, pl-l4d17c5-d1e180, pl-l4d17c5-d1e196, pl-l4d17c5-d1e211. -/
theorem private_disclosure_to_a_priest_reconciles_the_duty_to_confess_with_the_rejection_of_universal_publicity {Disclosure : Type}
    (privateConfession : Disclosure)
    (toPriest public meetsDuty : Disclosure → Prop)
    (priest : toPriest privateConfession)
    (privacy : ¬ public privateConfession)
    (sufficient : ∀ d, toPriest d → meetsDuty d) :
    meetsDuty privateConfession ∧ ¬ (∀ d, meetsDuty d → public d) := by
  have compliance := sufficient privateConfession priest
  exact ⟨compliance, fun publicity => privacy (publicity privateConfession compliance)⟩

/-- IV.17. The authority cited under Augustine’s name adds scandal and the bishop’s judgment of benefit to its recommendation of public penance. SCTA pl-l4d17c3-d1e118, pl-l4d17c3-d1e146, pl-l4d17c4-d1e146, pl-l4d17c5-d1e180, pl-l4d17c5-d1e211. -/
theorem public_scandal_can_call_for_a_public_remedy_without_making_every_fault_a_case_for_public_exposure {Fault : Type}
    (scandal hidden : Fault)
    (publicScandal useful publicPenance confidential : Fault → Prop)
    (harm : publicScandal scandal)
    (discernment : useful scandal)
    (instruction : ∀ f, publicScandal f → useful f → publicPenance f)
    (privacy : confidential hidden)
    (limit : ∀ f, confidential f → ¬ publicPenance f) :
    publicPenance scandal ∧ ¬ publicPenance hidden ∧ scandal ≠ hidden := by
  have publicCase := instruction scandal harm discernment
  have privateCase := limit hidden privacy
  exact ⟨publicCase, privateCase, fun same => privateCase (same ▸ publicCase)⟩

/-- IV.17. Lombard rejects a reading of Prosper that permits any person to exercise ecclesial reconciliation upon himself. SCTA pl-l4d17c2-d1e154, pl-l4d17c2-d1e160, pl-l4d17c5-d1e202. -/
theorem unrestricted_self_reconciliation_would_contradict_the_restriction_of_the_keys_to_the_officeholder {Person : Type}
    (layperson : Person)
    (isMinister canReconcile : Person → Prop)
    (lay : ¬ isMinister layperson)
    (keys : ∀ p, canReconcile p → isMinister p) :
    ¬ canReconcile layperson ∧ ¬ (∀ p, canReconcile p) := by
  have noPower : ¬ canReconcile layperson := fun p => lay (keys layperson p)
  exact ⟨noPower, fun universal => noPower (universal layperson)⟩

/-- IV.17. The lepers’ healing on the way supplies the cited analogy for a penitent unable to reach a priest. SCTA pl-l4d17c4-d1e125, pl-l4d17c4-d1e128, pl-l4d17c4-d1e155, pl-l4d17c4-d1e158, pl-l4d17c4-d1e171. -/
theorem a_companion_can_receive_an_emergency_confession_without_possessing_the_power_of_the_keys {Person : Type}
    (companion : Person)
    (requiredWitness hasKeys : Person → Prop)
    (priestUnavailable graveDanger desiresPriest : Prop)
    (necessity : priestUnavailable)
    (urgency : graveDanger)
    (desire : desiresPriest)
    (substitute : priestUnavailable → graveDanger → desiresPriest → requiredWitness companion)
    (lay : ¬ hasKeys companion) :
    requiredWitness companion ∧ ¬ (∀ p, requiredWitness p → hasKeys p) := by
  have witness := substitute necessity urgency desire
  exact ⟨witness, fun power => lay (power companion witness)⟩

/-- IV.17. Bede’s distinction is qualified by the reported permission to disclose ordinary venial faults to an equal without contempt. SCTA pl-l4d17c4-d1e158, pl-l4d17c4-d1e171. -/
theorem ordinary_grave_fault_and_the_exception_for_venial_fault_differ_even_when_a_priest_is_available {Fault : Type}
    (grave daily : Fault)
    (priestAvailable contempt : Prop)
    (graveKind venial : Fault → Prop)
    (requiresPriest peerSuffices : Fault → Prop)
    (opportunity : priestAvailable)
    (respect : ¬ contempt)
    (serious : graveKind grave)
    (light : venial daily)
    (normal : ∀ f, graveKind f → priestAvailable → requiresPriest f)
    (permission : ∀ f, venial f → priestAvailable → ¬ contempt → peerSuffices f)
    (exclusive : ∀ f, requiresPriest f → ¬ peerSuffices f) :
    requiresPriest grave ∧ ¬ peerSuffices grave ∧ peerSuffices daily := by
  have priest := normal grave serious opportunity
  exact ⟨priest, exclusive grave priest, permission daily light opportunity respect⟩

/-- IV.17. Lombard distinguishes repeated interior acknowledgment from a second priestly confession of the same fault. SCTA pl-l4d17c5-d1e180, pl-l4d17c5-d1e186, pl-l4d17c5-d1e189. -/
theorem the_duty_of_recalling_an_already_confessed_fault_does_not_itself_require_repeating_oral_confession {Fault : Type}
    (fault : Fault)
    (onceConfessed ongoingRecollection repeatRequired : Fault → Prop)
    (firstTime : onceConfessed fault)
    (recall : ∀ f, onceConfessed f → ongoingRecollection f)
    (oneConfession : ∀ f, onceConfessed f → ¬ repeatRequired f) :
    ongoingRecollection fault ∧ ¬ (∀ f, ongoingRecollection f → repeatRequired f) := by
  have inward := recall fault firstTime
  exact ⟨inward, fun external => oneConfession fault firstTime (external fault inward)⟩

/-- IV.17. Lombard traces this kind of deliberate silence through pride or hypocrisy to the absence of humility. SCTA pl-l4d17c5-d1e214, pl-l4d17c5-d1e220, pl-l4d17c5-d1e225. -/
theorem concealment_for_the_sake_of_appearing_just_excludes_the_humility_required_for_hope_of_pardon {Person : Type}
    (penitent : Person)
    (concealsForRepute prideOrHypocrisy humble entitledToHope : Person → Prop)
    (motive : concealsForRepute penitent)
    (origin : ∀ p, concealsForRepute p → prideOrHypocrisy p)
    (opposed : ∀ p, prideOrHypocrisy p → ¬ humble p)
    (condition : ∀ p, entitledToHope p → humble p) :
    ¬ humble penitent ∧ ¬ entitledToHope penitent := by
  have noHumility := opposed penitent (origin penitent motive)
  exact ⟨noHumility, fun hope => noHumility (condition penitent hope)⟩

/-- IV.17. The closing question asks what purposes the external act serves if prior contrition has already removed the guilt. SCTA pl-l4d17c5-d1e225, pl-l4d17c5-d1e229. -/
theorem the_use_of_confession_for_judgment_and_satisfaction_can_continue_after_inward_remission {Case : Type}
    (penitent : Case)
    (remitted disclosed priestCanJudge satisfactionRendered moreHumbleAndCareful : Case → Prop)
    (pardon : remitted penitent)
    (act : disclosed penitent)
    (information : ∀ c, disclosed c → priestCanJudge c)
    (shame : ∀ c, disclosed c → satisfactionRendered c)
    (formation : ∀ c, disclosed c → moreHumbleAndCareful c) :
    remitted penitent ∧ (priestCanJudge penitent ∧ satisfactionRendered penitent ∧ moreHumbleAndCareful penitent) ∧ ¬ (∀ c, remitted c → ¬ disclosed c) := by
  exact ⟨pardon, ⟨information penitent act, shame penitent act, formation penitent act⟩, fun excluded => excluded penitent pardon act⟩

/-- IV.17. Cassiodorus and Augustine read the future verb in the Psalm as a present resolve. SCTA pl-l4d17c1-d1e128, pl-l4d17c1-d1e146, pl-l4d17c1-d1e277. -/
theorem an_inward_resolve_can_be_heard_by_god_before_the_same_fault_is_acknowledged_to_a_human_listener {Moment : Type}
    (resolve : Moment)
    (intends outward divineHearing humanHearing : Moment → Prop)
    (psalm : intends resolve)
    (futureSpeech : ¬ outward resolve)
    (interior : ∀ t, intends t → divineHearing t)
    (voice : ∀ t, humanHearing t → outward t) :
    divineHearing resolve ∧ ¬ humanHearing resolve := by
  exact ⟨interior resolve psalm, fun heard => futureSpeech (voice resolve heard)⟩

/-- IV.17. Lombard analogically applies the sequence of the lepers’ healing to inward forgiveness. SCTA pl-l4d17c1-d1e155, pl-l4d17c1-d1e176, pl-l4d17c4-d1e128. -/
theorem cleansing_on_the_way_to_the_priests_excludes_their_prior_encounter_as_a_necessary_condition_of_the_healing {Stage : Type}
    (onWay : Stage)
    (healed metPriest : Stage → Prop)
    (healing : healed onWay)
    (journey : ¬ metPriest onWay) :
    (∃ s, healed s ∧ ¬ metPriest s) ∧ ¬ (∀ s, healed s → metPriest s) := by
  exact ⟨⟨onWay, healing, journey⟩, fun timing => journey (timing onWay healing)⟩

/-- IV.17. The raising of Lazarus gives a second, independent argument for the order of inward restoration and outward confession. SCTA pl-l4d17c1-d1e155, pl-l4d17c1-d1e176. -/
theorem the_lazarus_reading_makes_spiritual_life_a_prerequisite_for_the_external_act_of_confession {Person : Type}
    (confesses raised released : Person → Prop)
    (livingVoice : ∀ p, confesses p → raised p)
    (lifeOfSoul : ∀ p, raised p → released p) :
    (∀ p, confesses p → released p) ∧ ¬ (∃ p, confesses p ∧ ¬ released p) := by
  have release := fun p speech => lifeOfSoul p (livingVoice p speech)
  exact ⟨release, fun ⟨p, speech, held⟩ => held (release p speech)⟩

/-- IV.17. Augustine’s objection invokes Christ’s grant of binding and loosing; Lombard restricts the objection to neglect of an available minister. SCTA pl-l4d17c1-d1e210, pl-l4d17c1-d1e271, pl-l4d17c1-d1e281, pl-l4d17c3-d1e130. -/
theorem making_private_repentance_unconditionally_sufficient_would_leave_no_case_for_the_office_of_the_keys {Case : Type}
    (caseNeedingKeys : Case)
    (privateAloneSuffices keysNecessary : Case → Prop)
    (institution : keysNecessary caseNeedingKeys)
    (exclusive : ∀ c, privateAloneSuffices c → ¬ keysNecessary c) :
    ¬ privateAloneSuffices caseNeedingKeys ∧ ¬ (∀ c, privateAloneSuffices c) := by
  have limited : ¬ privateAloneSuffices caseNeedingKeys := fun privateCase => exclusive caseNeedingKeys privateCase institution
  exact ⟨limited, fun universal => limited (universal caseNeedingKeys)⟩

/-- IV.17. Lombard interprets Augustine’s requirement of some punishment in light of the penalty of contrition itself. SCTA pl-l4d17c1-d1e256, pl-l4d17c1-d1e277, pl-l4d17c1-d1e281. -/
theorem inward_suffering_can_satisfy_the_quoted_minimum_penalty_without_a_temporally_prior_outward_penalty {Stage : Type}
    (contrition : Stage)
    (hasInwardPenalty hasOutwardPenalty paysSomePenalty : Stage → Prop)
    (sorrow : hasInwardPenalty contrition)
    (noExterior : ¬ hasOutwardPenalty contrition)
    (some : ∀ s, hasInwardPenalty s → paysSomePenalty s) :
    paysSomePenalty contrition ∧ ¬ (∀ s, paysSomePenalty s → hasOutwardPenalty s) := by
  have payment := some contrition sorrow
  exact ⟨payment, fun external => noExterior (external contrition payment)⟩

/-- IV.17. The closing citation from Augustine identifies inward penitential opposition to fault as a mark of the Spirit’s gift. SCTA pl-l4d17c1-d1e290. -/
theorem the_displeasure_at_sin_expressed_in_penitential_confession_implies_the_prior_help_of_the_spirit {Person : Type}
    (penitent : Person)
    (confessesAndRepents displeasedWithFault helpedBySpirit : Person → Prop)
    (repentance : confessesAndRepents penitent)
    (sign : ∀ p, confessesAndRepents p → displeasedWithFault p)
    (gift : ∀ p, displeasedWithFault p → helpedBySpirit p) :
    helpedBySpirit penitent ∧ ¬ (∀ p, confessesAndRepents p → ¬ helpedBySpirit p) := by
  have help := gift penitent (sign penitent repentance)
  exact ⟨help, fun autonomous => autonomous penitent repentance help⟩

/-- IV.17. Ambrose’s refusal and the Psalm commentary’s contempt are interpreted with a condition about the will. SCTA pl-l4d17c1-d1e198, pl-l4d17c1-d1e235, pl-l4d17c1-d1e281, pl-l4d17c4-d1e118, pl-l4d17c5-d1e214, pl-l4d17c5-d1e220. -/
theorem deliberate_refusal_of_confession_is_incompatible_with_the_resolve_required_in_repentance {Person : Type}
    (subject : Person)
    (refuses intendsToConfess trulyRepentant : Person → Prop)
    (refusal : refuses subject)
    (contrary : ∀ p, refuses p → ¬ intendsToConfess p)
    (resolve : ∀ p, trulyRepentant p → intendsToConfess p) :
    ¬ intendsToConfess subject ∧ ¬ trulyRepentant subject := by
  have absence := contrary subject refusal
  exact ⟨absence, fun repentance => absence (resolve subject repentance)⟩

/-- IV.17. Prosper’s own positive claim concerns temporal voluntary punishment and release from eternal penalty. SCTA pl-l4d17c2-d1e154, pl-l4d17c2-d1e160, pl-l4d17c5-d1e202. -/
theorem prosper_allows_contrite_self_judgment_to_change_the_kind_of_penalty_without_conveying_ecclesial_office {Person : Type}
    (penitent : Person)
    (contrite voluntaryPenance paysTemporal remainsUnderEternal : Person → Prop)
    (conversion : contrite penitent)
    (selfDiscipline : voluntaryPenance penitent)
    (temporal : ∀ p, voluntaryPenance p → paysTemporal p)
    (exchange : ∀ p, contrite p → paysTemporal p → ¬ remainsUnderEternal p) :
    paysTemporal penitent ∧ ¬ remainsUnderEternal penitent := by
  have bears := temporal penitent selfDiscipline
  exact ⟨bears, exchange penitent conversion bears⟩

/-- IV.17. Leo describes a two-stage exercise of the entrusted office. SCTA pl-l4d17c3-d1e118, pl-l4d17c3-d1e130. -/
theorem leos_order_of_satisfaction_and_reconciliation_distinguishes_admission_to_communion_from_assigning_a_remedy {Stage : Type}
    (prescription returnToCommunion : Stage)
    (purified assignsSatisfaction readmits : Stage → Prop)
    (prescribed : assignsSatisfaction prescription)
    (unfinished : ¬ purified prescription)
    (cleansed : purified returnToCommunion)
    (office : ∀ t, purified t → readmits t)
    (ordered : ∀ t, readmits t → purified t) :
    (assignsSatisfaction prescription ∧ ¬ readmits prescription) ∧ readmits returnToCommunion := by
  have notAdmitted : ¬ readmits prescription := fun h => unfinished (ordered prescription h)
  exact ⟨⟨prescribed, notAdmitted⟩, office returnToCommunion cleansed⟩

/-- IV.17. The public miracles are interpreted as signs of the Church’s intercession for the penitent. SCTA pl-l4d17c4-d1e146. -/
theorem the_need_for_the_churchs_help_excludes_the_sufficiency_of_the_public_offenders_effort_alone {Person : Type}
    (penitent : Person)
    (restored aidedByChurch actsAlone : Person → Prop)
    (story : restored penitent)
    (support : ∀ p, restored p → aidedByChurch p)
    (alone : ∀ p, actsAlone p → ¬ aidedByChurch p) :
    aidedByChurch penitent ∧ ¬ actsAlone penitent := by
  have aided := support penitent story
  exact ⟨aided, fun privateEffort => alone penitent privateEffort aided⟩

/-- IV.16. The threefold presentation is supported by different scriptural obligations concerning the heart and spoken confession. SCTA pl-l4d16c1-d1e115, pl-l4d16c1-d1e118, pl-l4d16c1-d1e127, pl-l4d16c1-d1e140, pl-l4d16c1-d1e143, pl-l4d16c1-d1e149. -/
theorem the_three_parts_required_for_perfected_penance_distinguish_inward_contrition_confession_and_satisfaction {Person : Type}
    (penitent : Person)
    (heart voice work complete : Person → Prop)
    (three : ∀ p, complete p → heart p ∧ voice p ∧ work p)
    (inward : heart penitent)
    (acknowledgment : voice penitent)
    (missingWork : ¬ work penitent) :
    (heart penitent ∧ voice penitent ∧ ¬ complete penitent) ∧ ¬ (∀ p, heart p → voice p → complete p) := by
  have excluded : ¬ complete penitent := fun h => missingWork (three penitent h).2.2
  exact ⟨⟨inward, acknowledgment, excluded⟩, fun two => excluded (two penitent inward acknowledgment)⟩

/-- IV.16. The Augustinian authority treats obligation in relation to gifts received as well as damage from a vice. SCTA pl-l4d16c2-d1e124. -/
theorem the_circumstances_of_a_fault_and_the_injury_to_virtue_give_two_reasons_for_penitential_discernment {Person : Type}
    (adam other : Person)
    (received culpability : Person → Nat)
    (vice harmsVirtue : Person → Prop)
    (more : received other < received adam)
    (ingratitude : ∀ a b, received a < received b → culpability a < culpability b)
    (act : vice adam)
    (damage : ∀ p, vice p → harmsVirtue p) :
    culpability other < culpability adam ∧ harmsVirtue adam := by
  exact ⟨ingratitude other adam more, damage adam act⟩

/-- IV.16. The cited account distinguishes the value of the offering from material quantity alone. SCTA pl-l4d16c2-d1e139. -/
theorem the_order_of_abel_and_his_gifts_supports_assessing_the_donors_inward_disposition {Offering : Type}
    (one other : Offering)
    (amount : Offering → Nat)
    (rightMind acceptable : Offering → Prop)
    (equalAmount : amount one = amount other)
    (first : rightMind one)
    (second : ¬ rightMind other)
    (criterion : ∀ gift, acceptable gift ↔ rightMind gift) :
    acceptable one ∧ ¬ acceptable other ∧ ¬ (∀ a b, amount a = amount b → acceptable a → acceptable b) := by
  have good := (criterion one).2 first
  have rejected : ¬ acceptable other := fun h => second ((criterion other).1 h)
  exact ⟨good, rejected, fun weight => rejected (weight one other equalAmount good)⟩

/-- IV.16. Lombard’s quoted warning specifies intentional partition through shame. SCTA pl-l4d16c2-d1e139. -/
theorem distributing_disclosures_among_confessors_to_conceal_parts_does_not_give_an_integral_disclosure_to_one {Fault Priest : Type}
    (first second : Priest)
    (a b : Fault)
    (disclosed : Priest → Fault → Prop)
    (toFirst : disclosed first a)
    (concealedFromFirst : ¬ disclosed first b)
    (toSecond : disclosed second b)
    (concealedFromSecond : ¬ disclosed second a) :
    (disclosed first a ∧ disclosed second b) ∧ ¬ (disclosed first a ∧ disclosed first b) ∧ ¬ (disclosed second a ∧ disclosed second b) := by
  exact ⟨⟨toFirst, toSecond⟩, fun both => concealedFromFirst both.2, fun both => concealedFromSecond both.1⟩

/-- IV.16. Gregory’s qualification on an occupation and the counsel to do interim good remain distinct. SCTA pl-l4d16c3-d1e118. -/
theorem the_qualification_on_an_office_concerns_work_that_cannot_be_exercised_without_sin {Person : Type}
    (holder : Person)
    (staysInOffice officeInseparableFromWrong abandonsWrong genuine canDoIntermediateGood : Person → Prop)
    (present : staysInOffice holder)
    (necessaryWrong : officeInseparableFromWrong holder)
    (conflict : ∀ p, staysInOffice p → officeInseparableFromWrong p → ¬ abandonsWrong p)
    (conversion : ∀ p, genuine p → abandonsWrong p)
    (counsel : canDoIntermediateGood holder) :
    ¬ genuine holder ∧ canDoIntermediateGood holder ∧ ¬ (∀ p, canDoIntermediateGood p → genuine p) := by
  have retained := conflict holder present necessaryWrong
  have excluded : ¬ genuine holder := fun h => retained (conversion holder h)
  exact ⟨excluded, counsel, fun enough => excluded (enough holder counsel)⟩

/-- IV.16. The Augustinian account places infants outside the personal act while affirming the fruit of baptism for them. SCTA pl-l4d16c4-d1e115, pl-l4d16c4-d1e121, pl-l4d16c4-d1e131. -/
theorem the_requirement_of_personal_penance_before_baptism_is_limited_by_the_use_of_free_choice {Person : Type}
    (adult infant : Person)
    (hasUse personalRepentanceRequired benefitsFromBaptism : Person → Prop)
    (capacity : hasUse adult)
    (adultCase : ∀ p, hasUse p → personalRepentanceRequired p)
    (noUse : ¬ hasUse infant)
    (personalAct : ∀ p, personalRepentanceRequired p → hasUse p)
    (offered : benefitsFromBaptism infant) :
    personalRepentanceRequired adult ∧ ¬ personalRepentanceRequired infant ∧ ¬ (∀ p, benefitsFromBaptism p → personalRepentanceRequired p) := by
  have exempt : ¬ personalRepentanceRequired infant := fun h => noUse (personalAct infant h)
  exact ⟨adultCase adult capacity, exempt, fun all => exempt (all infant offered)⟩

/-- IV.16. The bilge analogy concerns cumulative risk of neglecting many minor faults, not the identity of every individual fault with a grave fault. SCTA pl-l4d16c4-d1e143, pl-l4d16c5-d1e112. -/
theorem a_great_wave_and_gradual_leakage_can_reach_the_same_point_of_shipwreck_by_different_courses {Occasion : Type}
    (wave oneLeak accumulated : Occasion)
    (load : Occasion → Nat)
    (capacity : Nat)
    (sinks : Occasion → Prop)
    (waveFlood : capacity ≤ load wave)
    (single : load oneLeak < capacity)
    (aggregate : capacity ≤ load accumulated)
    (criterion : ∀ e, sinks e ↔ capacity ≤ load e) :
    sinks wave ∧ ¬ sinks oneLeak ∧ sinks accumulated := by
  have below : ¬ sinks oneLeak := fun h => (Nat.not_le_of_gt single) ((criterion oneLeak).1 h)
  exact ⟨(criterion wave).2 waveFlood, below, (criterion accumulated).2 aggregate⟩

/-- IV.16. The second clause of the Lord’s Prayer places an inward and practical condition on the use of the prayer. SCTA pl-l4d16c4-d1e143, pl-l4d16c6-d1e115, pl-l4d16c6-d1e139. -/
theorem the_petition_for_forgiveness_requires_the_truth_of_the_professed_forgiveness_of_others {Person : Type}
    (sincere unyielding : Person)
    (recites forgives truthfulPrayer : Person → Prop)
    (utterance : recites sincere)
    (otherSays : recites unyielding)
    (performs : forgives sincere)
    (refuses : ¬ forgives unyielding)
    (meaning : ∀ p, truthfulPrayer p ↔ recites p ∧ forgives p) :
    truthfulPrayer sincere ∧ ¬ truthfulPrayer unyielding ∧ ¬ (∀ p, recites p → truthfulPrayer p) := by
  have actual := (meaning sincere).2 ⟨utterance, performs⟩
  have falseClaim : ¬ truthfulPrayer unyielding := fun h => refuses ((meaning unyielding).1 h).2
  exact ⟨actual, falseClaim, fun words => falseClaim (words unyielding otherSays)⟩

/-- IV.16. The Abel exposition applies the preceding priority of mercy to the donor’s own soul. SCTA pl-l4d16c2-d1e139. -/
theorem giving_money_from_a_disordered_will_does_not_fulfill_the_prior_requirement_to_offer_ones_mind {Person : Type}
    (donor : Person)
    (givesMoney deliberatelyPersists hatesSoul offersMind orderedGiving : Person → Prop)
    (offering : givesMoney donor)
    (retained : deliberatelyPersists donor)
    (hatred : ∀ p, deliberatelyPersists p → hatesSoul p)
    (opposition : ∀ p, hatesSoul p → ¬ offersMind p)
    (firstStep : ∀ p, orderedGiving p → offersMind p) :
    givesMoney donor ∧ ¬ offersMind donor ∧ ¬ orderedGiving donor := by
  have earlier := mercy_to_ones_own_soul_is_a_required_first_step_for_the_almsgiving_called_cleansing donor givesMoney deliberatelyPersists hatesSoul offersMind orderedGiving offering retained hatred opposition firstStep
  exact earlier.1

/-- IV.16. In both cases a formula of prayer is accompanied by other conditions, which the chapter specifies. SCTA pl-l4d16c6-d1e115, pl-l4d16c6-d1e139, pl-l4d16c6-d1e143. -/
theorem the_rule_for_daily_faults_qualifies_confession_by_opportunity_and_grave_faults_by_the_required_satisfaction {Case : Type}
    (daily grave : Case)
    (hasOpportunity confesses contrite prays adequateSatisfaction enoughForCase : Case → Prop)
    (dailyRule : ∀ x, enoughForCase x → contrite x ∧ (hasOpportunity x → confesses x))
    (practice : enoughForCase daily)
    (access : hasOpportunity daily)
    (prayer : prays grave)
    (insufficient : ¬ adequateSatisfaction grave)
    (graveRule : enoughForCase grave → adequateSatisfaction grave) :
    (contrite daily ∧ confesses daily) ∧ (prays grave ∧ ¬ enoughForCase grave) ∧ ¬ (∀ x, prays x → enoughForCase x) := by
  have conditions := dailyRule daily practice
  have missing : ¬ enoughForCase grave := fun h => insufficient (graveRule h)
  exact ⟨⟨conditions.1, conditions.2 access⟩, ⟨prayer, missing⟩, fun alone => missing (alone grave prayer)⟩

/-- IV.16. The authority gives a second reading of becoming guilty of all by offending in one. SCTA pl-l4d16c2-d1e124. -/
theorem one_vice_can_damage_all_the_virtues_without_being_identified_with_every_species_of_sin {Vice Virtue : Type}
    (fault other : Vice)
    (virtue : Virtue)
    (committed : Vice → Prop)
    (damagedBy : Vice → Virtue → Prop)
    (known : committed fault)
    (notCommitted : ¬ committed other)
    (injury : ∀ v, committed v → ∀ good, damagedBy v good) :
    (∀ good, damagedBy fault good) ∧ damagedBy fault virtue ∧ ¬ (∀ v, committed v) := by
  have all := injury fault known
  exact ⟨all, all virtue, fun every => notCommitted (every other)⟩

/-- IV.17. The authority quoted under Augustine’s name makes full avowal despite shame part of satisfaction and distinguishes pardonability from completed purification. SCTA pl-l4d17c3-d1e136. -/
theorem the_penitents_complete_avowal_can_make_the_mortal_fault_pardonable_before_full_purification {Fault : Type}
    (fault : Fault)
    (confessed : Fault → Prop)
    (overcomesShame offersSatisfaction : Prop)
    (mortalWhenDone pardonableNow fullyPurged : Fault → Prop)
    (complete : ∀ f, mortalWhenDone f → confessed f)
    (cost : overcomesShame)
    (avowal : overcomesShame → (∀ f, mortalWhenDone f → confessed f) → offersSatisfaction)
    (effect : ∀ f, mortalWhenDone f → confessed f → offersSatisfaction → pardonableNow f)
    (grave : mortalWhenDone fault)
    (remaining : ¬ fullyPurged fault) :
    offersSatisfaction ∧ pardonableNow fault ∧ ¬ (∀ f, pardonableNow f → fullyPurged f) := by
  have offered := avowal cost complete
  have pardonable := effect fault grave (complete fault grave) offered
  exact ⟨offered, pardonable, fun immediate => remaining (immediate fault pardonable)⟩

/-- IV.17. Leo argues that an imposed public recital can deter a penitent who would confess to God and a priest in confidence. The confidential disclosure satisfies the priestly requirement already established. SCTA pl-l4d17c3-d1e146. -/
theorem abolishing_compulsory_publication_can_strictly_extend_access_to_the_same_priestly_confession {Person Disclosure : Type}
    (reluctant : Person)
    (confession : Person → Disclosure)
    (toPriest public meetsDuty : Disclosure → Prop)
    (willingIfPrivate willingIfPublic : Person → Prop)
    (priest : toPriest (confession reluctant))
    (privacy : ¬ public (confession reluctant))
    (sufficient : ∀ d, toPriest d → meetsDuty d)
    (inclusion : ∀ p, willingIfPublic p → willingIfPrivate p)
    (comes : willingIfPrivate reluctant)
    (deterred : ¬ willingIfPublic reluctant) :
    (∀ p, willingIfPublic p → willingIfPrivate p) ∧ (∃ p, willingIfPrivate p ∧ ¬ willingIfPublic p ∧ meetsDuty (confession p)) ∧ ¬ (∀ d, meetsDuty d → public d) := by
  obtain ⟨fulfills, noUniversal⟩ := private_disclosure_to_a_priest_reconciles_the_duty_to_confess_with_the_rejection_of_universal_publicity (confession reluctant) toPriest public meetsDuty priest privacy sufficient
  exact ⟨inclusion, ⟨reluctant, comes, deterred, fulfills⟩, noUniversal⟩

/-- IV.17. The object of declaring is explicit in the received Isaian wording. A penitent’s confession in the heart supplies the case distinguishing disclosure before God from prior audible confession to a priest. SCTA pl-l4d17c1-d1e183, pl-l4d17c1-d1e189, pl-l4d17c1-d1e277. -/
theorem the_confessional_object_explicit_in_lombards_isaiah_does_not_itself_specify_a_priestly_hearer {Text Stage : Type}
    (isaiah clementine : Text)
    (contrition : Stage)
    (explicitlyNamesTransgressions : Text → Prop)
    (heart oral confessionToGod : Stage → Prop)
    (form : explicitlyNamesTransgressions isaiah)
    (otherWording : ¬ explicitlyNamesTransgressions clementine)
    (inward : heart contrition)
    (unspoken : ¬ oral contrition)
    (acknowledgment : ∀ t, heart t → confessionToGod t) :
    isaiah ≠ clementine ∧ confessionToGod contrition ∧ ¬ (∀ t, confessionToGod t → oral t) := by
  have admitted := acknowledgment contrition inward
  exact ⟨fun same => otherWording (same ▸ form), admitted, fun restrict => unspoken (restrict contrition admitted)⟩

/-- IV.17. The first school conditions the necessity of outward works on having time. An earlier moment without opportunity and a later meeting distinguish that condition from already having confessed whenever forgiven. SCTA pl-l4d17c1-d1e121, pl-l4d17c1-d1e125, pl-l4d17c1-d1e290. -/
theorem the_opportunity_condition_in_the_stricter_school_requires_distinguishing_present_time_from_a_later_opportunity {Stage : Type}
    (turn meeting : Stage)
    (contrite intends opportunity spoken pardoned duty : Stage → Prop)
    (inward : contrite turn)
    (purpose : intends turn)
    (before : ¬ spoken turn)
    (mercy : ∀ t, contrite t → intends t → pardoned t)
    (unavailable : ¬ opportunity turn)
    (later : opportunity meeting)
    (precept : ∀ t, opportunity t → duty t) :
    (pardoned turn ∧ ¬ spoken turn) ∧ (opportunity meeting ∧ duty meeting) ∧ turn ≠ meeting ∧ ¬ (∀ t, pardoned t → spoken t) ∧ (opportunity turn → spoken turn) := by
  have result := an_obligation_to_confess_to_a_priest_when_available_is_consistent_with_prior_inward_remission turn meeting contrite intends opportunity spoken pardoned duty inward purpose before mercy later precept
  exact ⟨⟨result.1, before⟩, ⟨later, result.2.1⟩, fun same => unavailable (same ▸ later), result.2.2, fun earlierOpportunity => False.elim (unavailable earlierOpportunity)⟩

/-- IV.17. Ambrose is quoted as saying that a fault followed by confession is pardonable. The ordering of fault and confession alone does not determine whether remission precedes or follows speech. SCTA pl-l4d17c1-d1e225, pl-l4d17c1-d1e189, pl-l4d17c1-d1e277. -/
theorem a_confession_that_follows_a_fault_cannot_by_its_sequence_alone_date_the_remission
    (faultAt spokenAt : Nat)
    (interval : faultAt + 1 < spokenAt) :
    (∃ remissionAt, faultAt < remissionAt ∧ remissionAt < spokenAt) ∧ (∃ remissionAt, faultAt < spokenAt ∧ spokenAt < remissionAt) := by
  constructor
  · exact ⟨faultAt + 1, by omega, interval⟩
  · exact ⟨spokenAt + 1, by omega, by omega⟩

/-- IV.17. The opposing school cites John on cleansing, confession and baptism. Lombard distinguishes the resolve of a contrite person from the later act of oral confession. This test case concerns remission of an actual postbaptismal fault. SCTA pl-l4d17c1-d1e204, pl-l4d17c1-d1e271, pl-l4d17c1-d1e277, pl-l4d17c1-d1e290. -/
theorem a_baptized_penitent_can_receive_inward_pardon_before_the_spoken_confession_still_required_later {Stage : Type}
    (turn occasion : Stage)
    (contrite intends available uttered forgiven obliged baptized : Stage → Prop)
    (inward : contrite turn)
    (purpose : intends turn)
    (beforeSpeech : ¬ uttered turn)
    (mercy : ∀ t, contrite t → intends t → forgiven t)
    (later : available occasion)
    (precept : ∀ t, available t → obliged t)
    (received : baptized turn) :
    (baptized turn ∧ forgiven turn ∧ ¬ uttered turn) ∧ obliged occasion ∧ ¬ (∀ t, baptized t → forgiven t → uttered t) := by
  have order := the_purpose_to_confess_can_precede_the_spoken_act_while_binding_the_penitent_when_it_becomes_possible turn occasion contrite intends available uttered forgiven obliged inward purpose beforeSpeech mercy later precept
  exact ⟨⟨received, order.1⟩, order.2, fun universal => order.1.2 (universal turn received order.1.1)⟩

/-- IV.17. The exhortation to outward austerity gives an appropriate remedy for past indulgence. The rival universal principle about the timing of external punishment requires an additional premise which inward contrition defeats. SCTA pl-l4d17c1-d1e256, pl-l4d17c1-d1e262, pl-l4d17c1-d1e281. -/
theorem jeromes_call_to_external_austerity_does_not_make_prior_external_penalty_a_condition_of_every_pardon {Stage : Type}
    (turn remedy : Stage)
    (hasInwardPenalty hasOutwardPenalty paysSomePenalty forgiven austerityEnjoined : Stage → Prop)
    (sorrow : hasInwardPenalty turn)
    (before : ¬ hasOutwardPenalty turn)
    (some : ∀ s, hasInwardPenalty s → paysSomePenalty s)
    (remitted : forgiven turn)
    (joel : austerityEnjoined remedy) :
    austerityEnjoined remedy ∧ (forgiven turn ∧ paysSomePenalty turn ∧ ¬ hasOutwardPenalty turn) ∧ ¬ (∀ t, forgiven t → hasOutwardPenalty t) := by
  have inward := inward_suffering_can_satisfy_the_quoted_minimum_penalty_without_a_temporally_prior_outward_penalty turn hasInwardPenalty hasOutwardPenalty paysSomePenalty sorrow before some
  exact ⟨joel, ⟨remitted, inward.1, before⟩, fun all => before (all turn remitted)⟩

/-- IV.17. The cited treatise treats an actual search cut short before a priest can be reached as distinct from contempt. A confession to the companion leaves that companion without judicial power. SCTA pl-l4d17c4-d1e121, pl-l4d17c4-d1e125, pl-l4d17c4-d1e128, pl-l4d17c4-d1e155. -/
theorem death_while_seeking_a_priest_distinguishes_prevented_confession_from_refusal_and_the_companion_from_a_priest {Person : Type}
    (penitent neighbor : Person)
    (seeks reached diesOnWay refusesDespiteAccess : Person → Prop)
    (requiredWitness hasKeys : Person → Prop)
    (priestUnavailable graveDanger desiresPriest : Prop)
    (search : seeks penitent)
    (interrupted : diesOnWay penitent)
    (prevented : ∀ p, diesOnWay p → ¬ reached p)
    (refusal : ∀ p, refusesDespiteAccess p → ¬ seeks p)
    (necessity : priestUnavailable)
    (urgency : graveDanger)
    (desire : desiresPriest)
    (substitute : priestUnavailable → graveDanger → desiresPriest → requiredWitness neighbor)
    (lay : ¬ hasKeys neighbor) :
    (seeks penitent ∧ ¬ reached penitent ∧ ¬ refusesDespiteAccess penitent) ∧ requiredWitness neighbor ∧ ¬ hasKeys neighbor ∧ ¬ (∀ p, ¬ reached p → refusesDespiteAccess p) := by
  have witness := a_companion_can_receive_an_emergency_confession_without_possessing_the_power_of_the_keys neighbor requiredWitness hasKeys priestUnavailable graveDanger desiresPriest necessity urgency desire substitute lay
  have noEncounter := prevented penitent interrupted
  have noRefusal : ¬ refusesDespiteAccess penitent := fun neglect => refusal penitent neglect search
  exact ⟨⟨search, noEncounter, noRefusal⟩, witness.1, lay, fun inference => noRefusal (inference penitent noEncounter)⟩

/-- IV.17. The raisings of the girl, the widow’s son and Lazarus are read according to who was present and how far the death had already become public. The classification concerns the range of disclosure in the cited typology. SCTA pl-l4d17c4-d1e140, pl-l4d17c4-d1e146. -/
theorem the_household_and_public_raisings_supply_different_figures_for_disclosure_of_fault {Case : Type}
    (girl widowsSon lazarus : Case)
    (insideWithFew publiclyMourned confidential callsForChurchPrayer : Case → Prop)
    (house : insideWithFew girl)
    (funerals : publiclyMourned widowsSon ∧ publiclyMourned lazarus)
    (household : ∀ x, insideWithFew x → confidential x)
    (crowd : ∀ x, publiclyMourned x → callsForChurchPrayer x)
    (differentSetting : ∀ x, insideWithFew x → ¬ publiclyMourned x) :
    confidential girl ∧ callsForChurchPrayer widowsSon ∧ callsForChurchPrayer lazarus ∧ (girl ≠ widowsSon ∧ girl ≠ lazarus) ∧ ¬ (∀ c, confidential c → publiclyMourned c) := by
  have hidden := household girl house
  have localOnly := differentSetting girl house
  exact ⟨hidden, crowd widowsSon funerals.1, crowd lazarus funerals.2, ⟨fun eq => localOnly (eq ▸ funerals.1), fun eq => localOnly (eq ▸ funerals.2)⟩, fun rule => localOnly (rule girl hidden)⟩

/-- IV.16. In the three raisings Augustine distinguishes interior assent, its execution, and the entrenchment of habit. Lombard adds the defense of wrongdoing by speech in the last place. SCTA pl-l4d16c1-d1e127, pl-l4d16c1-d1e140. -/
theorem the_gate_and_the_grave_distinguish_an_outward_act_from_the_weight_of_established_custom {Scene Stage : Type}
    (house gate grave : Scene)
    (inward outward entrenched : Stage)
    (figure : Scene → Stage)
    (proceedsTo : Stage → Stage → Prop)
    (girl : figure house = inward)
    (son : figure gate = outward)
    (lazarus : figure grave = entrenched)
    (progression : proceedsTo inward outward ∧ proceedsTo outward entrenched)
    (strictSteps : ∀ s, ¬ proceedsTo s s) :
    proceedsTo (figure house) (figure gate) ∧ proceedsTo (figure gate) (figure grave) ∧ figure gate ≠ figure grave := by
  have first : proceedsTo (figure house) (figure gate) := by simpa [girl, son] using progression.1
  have next : proceedsTo (figure gate) (figure grave) := by simpa [son, lazarus] using progression.2
  exact ⟨first, next, fun h => strictSteps (figure grave) (h ▸ next)⟩

/-- IV.17. The same two public resuscitations figure distinct stages in IV.16 but have one implication for ecclesial prayer in IV.17. SCTA pl-l4d17c4-d1e140, pl-l4d17c4-d1e146. -/
theorem the_two_public_raisings_can_signify_different_degrees_of_fault_while_both_calling_for_the_churchs_prayer {Scene Stage : Type}
    (girl widowsSon lazarus : Scene)
    (inward outward entrenched : Stage)
    (figure : Scene → Stage)
    (proceedsTo : Stage → Stage → Prop)
    (insideWithFew publiclyMourned confidential callsForChurchPrayer : Scene → Prop)
    (hidden : figure girl = inward)
    (gate : figure widowsSon = outward)
    (grave : figure lazarus = entrenched)
    (progression : proceedsTo inward outward ∧ proceedsTo outward entrenched)
    (strictSteps : ∀ s, ¬ proceedsTo s s)
    (house : insideWithFew girl)
    (funerals : publiclyMourned widowsSon ∧ publiclyMourned lazarus)
    (household : ∀ x, insideWithFew x → confidential x)
    (crowd : ∀ x, publiclyMourned x → callsForChurchPrayer x)
    (differentSetting : ∀ x, insideWithFew x → ¬ publiclyMourned x) :
    confidential girl ∧ (callsForChurchPrayer widowsSon ∧ callsForChurchPrayer lazarus) ∧ figure widowsSon ≠ figure lazarus ∧ ¬ (∀ x y, callsForChurchPrayer x → callsForChurchPrayer y → figure x = figure y) := by
  have stages := the_gate_and_the_grave_distinguish_an_outward_act_from_the_weight_of_established_custom girl widowsSon lazarus inward outward entrenched figure proceedsTo hidden gate grave progression strictSteps
  have disclosure := the_household_and_public_raisings_supply_different_figures_for_disclosure_of_fault girl widowsSon lazarus insideWithFew publiclyMourned confidential callsForChurchPrayer house funerals household crowd differentSetting
  exact ⟨disclosure.1, ⟨disclosure.2.1, disclosure.2.2.1⟩, stages.2.2, fun h => stages.2.2 (h widowsSon lazarus disclosure.2.1 disclosure.2.2.1)⟩

/-- IV.17. James 5:16 directs confession to another. Both a priestly hearer and a lay hearer can be another. The named recipient of an office follows when competent ministry is specified. Lombard accordingly adduces further witnesses, and the Scriptum and Supplement explicitly add the commission in John 20. SCTA pl-l4d17c3-d1e112. -/
theorem the_reciprocal_word_in_james_specifies_another_hearer_while_the_restriction_to_a_priest_requires_a_further_premise {Person : Type}
    (penitent cleric peer : Person)
    (priest fitToHear : Person → Prop)
    (minister : priest cleric)
    (lay : ¬ priest peer)
    (otherMinister : cleric ≠ penitent)
    (otherPeer : peer ≠ penitent)
    (office : ∀ p, fitToHear p → priest p)
    (authorized : fitToHear cleric) :
    (∃ r, r ≠ penitent ∧ priest r) ∧ (∃ r, r ≠ penitent ∧ ¬ priest r) ∧ ¬ (∀ r, r ≠ penitent → priest r) ∧ (fitToHear cleric ∧ ¬ fitToHear peer ∧ cleric ≠ peer) := by
  refine ⟨⟨cleric,otherMinister,minister⟩,⟨peer,otherPeer,lay⟩,fun all => lay (all peer otherPeer),authorized,fun h => lay (office peer h),?_⟩
  intro same
  exact lay (same ▸ minister)

/-- IV.17. Bede’s full gloss matches a daily fault with the equal’s prayer and a graver one with the priest’s judgment about manner and duration of purification. The interlinear text retains the duration. Lombard subsequently grants a further emergency case. SCTA pl-l4d17c4-d1e158, pl-l4d17c4-d1e171. -/
theorem in_bedes_reading_the_peer_can_intercede_for_a_daily_fault_while_the_priest_determines_the_remedy_for_a_graver_one {Person Fault : Type}
    (peer confessor : Person)
    (daily grave : Fault)
    (priest : Person → Prop)
    (pray helps judges : Person → Fault → Prop)
    (levity weight : Fault → Prop)
    (light : levity daily)
    (serious : weight grave)
    (equalPrayer : ∀ f, levity f → pray peer f)
    (intercession : ∀ p f, pray p f → helps p f)
    (discernment : ∀ f, weight f → judges confessor f)
    (charge : ∀ p f, judges p f → priest p)
    (lay : ¬ priest peer) :
    (pray peer daily ∧ helps peer daily) ∧ (judges confessor grave ∧ priest confessor) ∧ (¬ judges peer grave ∧ ¬ (∀ p f, helps p f → priest p)) := by
  have prayer := equalPrayer daily light
  have help := intercession peer daily prayer
  have judgement := discernment grave serious
  exact ⟨⟨prayer,help⟩,⟨judgement,charge confessor grave judgement⟩,fun h => lay (charge peer grave h),fun universal => lay (universal peer daily help)⟩

/-- IV.17. The pseudo-Augustinian passage disallows an agent appearing in place of the penitent and invokes bodily presence against writing. Aquinas later allows personal disclosure by writing, signs or an interpreter when a penitent cannot speak. A proxy case tests who performs the act. A writing case can instead test how that very person performs it. SCTA pl-l4d17c3-d1e136. -/
theorem an_absent_persons_deputy_and_a_present_penitents_own_written_avowal_are_distinct_tests_of_personal_confession {Person : Type}
    (absentee deputy writer : Person)
    (appears meetsPersonalRequirement cannotSpeak writes avows : Person → Prop)
    (present : appears deputy)
    (away : ¬ appears absentee)
    (personal : ∀ p, meetsPersonalRequirement p → appears p)
    (here : appears writer)
    (silence : cannotSpeak writer)
    (ownWriting : writes writer)
    (accommodation : ∀ p, appears p → cannotSpeak p → writes p → avows p) :
    (¬ meetsPersonalRequirement absentee ∧ ¬ (∀ p q, appears q → meetsPersonalRequirement p)) ∧ (appears writer ∧ cannotSpeak writer ∧ avows writer) ∧ (writer ≠ absentee ∧ ¬ (∀ p, avows p → ¬ cannotSpeak p)) := by
  have proxy := a_personal_command_to_show_oneself_is_not_fulfilled_by_a_representative_appearing_alone absentee deputy appears meetsPersonalRequirement present away personal
  have admission := accommodation writer here silence ownWriting
  exact ⟨proxy,⟨here,silence,admission⟩,fun same => away (same ▸ here),fun rule => rule writer admission silence⟩

/-- IV.17. The final qualification in Lombard’s Bede quotation draws on the preceding exposition of James 5:15. Bede expressly distinguishes making the fault known to the presbyters and wholeheartedly seeking to relinquish and amend it. A confession accompanied by persistent refusal fails this account’s joint condition. SCTA pl-l4d17c4-d1e158. -/
theorem avowing_a_fault_and_trying_to_abandon_it_are_separately_required_in_bedes_explanation_of_james {Person : Type}
    (repentant persists : Person)
    (confesses amends receives : Person → Prop)
    (acknowledges : confesses repentant)
    (turns : amends repentant)
    (alsoSpeaks : confesses persists)
    (refuses : ¬ amends persists)
    (promise : ∀ p, confesses p → amends p → receives p)
    (condition : ∀ p, receives p → amends p) :
    (receives repentant ∧ ¬ receives persists ∧ repentant ≠ persists) ∧ (¬ (∀ p, confesses p → receives p) ∧ ¬ (∀ p, confesses p → amends p)) := by
  have given := promise repentant acknowledges turns
  have withheld : ¬ receives persists := fun h => refuses (condition persists h)
  exact ⟨⟨given,withheld,fun same => refuses (same ▸ turns)⟩,fun rule => withheld (rule persists alsoSpeaks),fun rule => refuses (rule persists alsoSpeaks)⟩

end Lombard
