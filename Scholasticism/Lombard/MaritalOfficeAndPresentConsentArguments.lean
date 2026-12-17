import Scholasticism.Lombard.GradesOfMinistryAndSimonyArguments
namespace Lombard

/-- IV.26.1–3. The earlier result of IV.2.1 is applied to the good office of marriage as described in Genesis. SCTA pl-l4d26c1-d1e115, pl-l4d26c1-d1e121, pl-l4d26c2-d1e112, pl-l4d26c2-d1e121, pl-l4d26c2-d1e130. -/
theorem the_goodness_of_the_original_marital_office_can_precede_its_later_remedial_use {Stage : Type}
    (eden later : Stage)
    (office remedy corruption good : Stage → Prop)
    (beginning : office eden)
    (innocence : ¬ corruption eden)
    (remedialEnd : ∀ t, remedy t → corruption t)
    (subsequent : remedy later)
    (goodOffice : ∀ t, office t → good t) :
    good eden ∧ ¬ remedy eden ∧ remedy later := by
  have stages := an_institution_can_acquire_a_remedial_end_after_its_original_office eden later office remedy corruption beginning innocence remedialEnd subsequent
  exact ⟨goodOffice eden stages.1, stages.2⟩

/-- IV.26.6. The Marian marriage provides a counterexample to making the full double figure a condition for marital truth. SCTA pl-l4d26c6-d1e115, pl-l4d26c6-d1e124, pl-l4d26c6-d1e155, pl-l4d26c6-d1e158. -/
theorem a_true_marriage_can_signify_the_union_of_charity_without_the_full_double_figure {Union : Type}
    (holyFamily : Union)
    (married signifiesCharity bodily fullFigure : Union → Prop)
    (marriage : married holyFamily)
    (agreement : signifiesCharity holyFamily)
    (continence : ¬ bodily holyFamily)
    (doubleFigure : ∀ x, fullFigure x → bodily x) :
    (married holyFamily ∧ signifiesCharity holyFamily) ∧ ¬ (∀ x, married x → fullFigure x) := by
  exact ⟨⟨marriage, agreement⟩, fun all => continence (doubleFigure holyFamily (all holyFamily marriage))⟩

/-- IV.27.2–4. A prospective promise without present mutual consent does not constitute present marriage. SCTA pl-l4d27c3-d1e115, pl-l4d27c3-d1e118, pl-l4d27c8-d1e140, pl-l4d27c9-d1e155, pl-l4d27c9-d1e183, pl-l4d27c10-d1e124. -/
theorem a_future_marital_promise_alone_cannot_supply_the_present_personal_consent_that_constitutes_a_marriage {Pact : Type}
    (promise presentPact : Pact)
    (future presentConsent married : Pact → Prop)
    (prospective : future promise)
    (noAcceptance : ¬ presentConsent promise)
    (needed : ∀ x, married x → presentConsent x)
    (accepted : presentConsent presentPact)
    (constitutes : ∀ x, presentConsent x → married x) :
    (future promise ∧ ¬ married promise) ∧ married presentPact := by
  exact ⟨⟨prospective, fun h => noAcceptance (needed promise h)⟩, constitutes presentPact accepted⟩

/-- IV.27.6–9. The different duties after betrothal are consistent once the kind of consent is specified. SCTA pl-l4d27c2-d1e121, pl-l4d27c6-d1e112, pl-l4d27c6-d1e143, pl-l4d27c7-d1e112, pl-l4d27c8-d1e130, pl-l4d27c8-d1e140, pl-l4d27c9-d1e112, pl-l4d27c9-d1e155, pl-l4d27c9-d1e183. -/
theorem different_obligations_after_betrothal_can_follow_from_different_kinds_of_consent {Pact : Type}
    (futurePact presentPact : Pact)
    (calledBetrothal leavesAlone requiresAgreement : Pact → Prop)
    (firstName : calledBetrothal futurePact)
    (secondName : calledBetrothal presentPact)
    (freedom : leavesAlone futurePact)
    (claim : requiresAgreement presentPact)
    (duty : ∀ x, requiresAgreement x → ¬ leavesAlone x) :
    calledBetrothal futurePact ∧ calledBetrothal presentPact ∧ futurePact ≠ presentPact := by
  refine ⟨firstName, secondName, ?_⟩
  intro same
  exact duty presentPact claim (same ▸ freedom)

/-- IV.27.10. Widowhood presupposes a previous marriage, which a prospective betrothal alone does not give. SCTA pl-l4d27c10-d1e112, pl-l4d27c10-d1e115, pl-l4d27c10-d1e121. -/
theorem the_death_of_a_prospective_spouse_does_not_always_leave_a_widow {Person : Type}
    (survivor : Person)
    (betrothed wasMarried widow : Person → Prop)
    (pledge : betrothed survivor)
    (futureOnly : ¬ wasMarried survivor)
    (loss : ∀ p, widow p → wasMarried p) :
    betrothed survivor ∧ ¬ widow survivor := by
  exact ⟨pledge, fun h => futureOnly (loss survivor h)⟩

/-- IV.28.1. The earlier distinction IV.27.3 between promise and acceptance applies also when the future promise has been sworn. SCTA pl-l4d28c1-d1e120, pl-l4d28c1-d1e133. -/
theorem a_sworn_future_marriage_can_bind_the_promisor_without_constituting_a_present_marriage {Pact : Type}
    (oath contract : Pact)
    (future presentConsent married binds : Pact → Prop)
    (prospective : future oath)
    (noAcceptance : ¬ presentConsent oath)
    (needed : ∀ x, married x → presentConsent x)
    (accepted : presentConsent contract)
    (constitutes : ∀ x, presentConsent x → married x)
    (pledge : binds oath) :
    (binds oath ∧ ¬ married oath) ∧ married contract := by
  have distinction := a_future_marital_promise_alone_cannot_supply_the_present_personal_consent_that_constitutes_a_marriage oath contract future presentConsent married prospective noAcceptance needed accepted constitutes
  exact ⟨⟨pledge, distinction.1.2⟩, distinction.2⟩

/-- IV.28.2. A secretly contracted present marriage need not provide the court with evidence to compel its recognition. SCTA pl-l4d28c2-d1e115, pl-l4d28c2-d1e118. -/
theorem a_secret_present_pact_can_be_valid_while_its_public_proof_is_unavailable {Pact : Type}
    (secret : Pact)
    (consent married evidence enforce : Pact → Prop)
    (present : consent secret)
    (validity : ∀ x, consent x → married x)
    (hidden : ¬ evidence secret)
    (procedure : ∀ x, enforce x → evidence x) :
    married secret ∧ ¬ enforce secret := by
  exact ⟨validity secret present, fun action => hidden (procedure secret action)⟩

/-- IV.28.3–4. A shared household and a continent marriage test the proposed definitions in opposite directions. SCTA pl-l4d28c3-d1e115, pl-l4d28c4-d1e112, pl-l4d28c4-d1e118. -/
theorem common_residence_and_intention_of_intercourse_do_not_define_conjugal_association {Union : Type}
    (household holyFamily : Union)
    (cohabit married intendIntercourse : Union → Prop)
    (dwelling : cohabit household)
    (kinship : ¬ married household)
    (nuptials : married holyFamily)
    (virginity : ¬ intendIntercourse holyFamily) :
    ¬ (∀ x, cohabit x → married x) ∧ ¬ (∀ x, married x → intendIntercourse x) := by
  exact ⟨fun all => kinship (all household dwelling), fun all => virginity (all holyFamily nuptials)⟩

/-- IV.26. The two senses of permission. SCTA pl-l4d26c4-d1e112. -/
theorem being_allowed_can_cover_both_a_conceded_good_and_a_tolerated_fault {Act : Type}
    (marriage disorderedUse : Act)
    (allowed good : Act → Prop)
    (concession : allowed marriage ∧ good marriage)
    (toleration : allowed disorderedUse ∧ ¬ good disorderedUse) :
    ¬ (∀ a, allowed a → good a) ∧ ¬ (∀ a, allowed a → ¬ good a) := by
  exact ⟨fun all => toleration.2 (all disorderedUse toleration.1), fun none => none marriage concession.1 concession.2⟩

/-- IV.27. Lombard contrasts a merely mental act with public words qualified by the absence of coercion or fraud. SCTA pl-l4d27c3-d1e115, pl-l4d27c3-d1e118. -/
theorem an_unexpressed_intention_and_a_freely_expressed_present_formula_have_different_force_in_the_reported_cases {Case : Type}
    (silent uttered : Case)
    (expressed freeOfCoercion freeOfFraud presentFormula makesBond : Case → Prop)
    (silence : ¬ expressed silent)
    (publicWords : presentFormula uttered)
    (freedom : freeOfCoercion uttered)
    (honesty : freeOfFraud uttered)
    (necessary : ∀ c, makesBond c → expressed c)
    (sufficient : ∀ c, presentFormula c → freeOfCoercion c → freeOfFraud c → makesBond c) :
    ¬ makesBond silent ∧ makesBond uttered ∧ silent ≠ uttered := by
  have noBond : ¬ makesBond silent := fun h => silence (necessary silent h)
  have bond := sufficient uttered publicWords freedom honesty
  exact ⟨noBond, bond, fun same => noBond (same ▸ bond)⟩

/-- IV.27. Nicholas supplies the case of absent consent; Augustine supplies the marital designation of Mary and Joseph without intercourse. SCTA pl-l4d27c3-d1e137, pl-l4d27c3-d1e149, pl-l4d27c3-d1e159, pl-l4d27c4-d1e115, pl-l4d27c4-d1e124, pl-l4d27c4-d1e130, pl-l4d27c4-d1e140. -/
theorem bodily_intercourse_is_neither_necessary_nor_sufficient_for_the_marital_bond_on_the_consent_account {Union : Type}
    (merelyPhysical holyMarriage : Union)
    (consents joinedInBody trulyMarried : Union → Prop)
    (withoutConsent : ¬ consents merelyPhysical)
    (contact : joinedInBody merelyPhysical)
    (criterion : ∀ u, trulyMarried u ↔ consents u)
    (maritalConsent : consents holyMarriage)
    (virginity : ¬ joinedInBody holyMarriage) :
    ¬ (∀ u, joinedInBody u → trulyMarried u) ∧ ¬ (∀ u, trulyMarried u → joinedInBody u) := by
  exact ⟨fun physical => withoutConsent ((criterion merelyPhysical).1 (physical merelyPhysical contact)), fun necessary => virginity (necessary holyMarriage ((criterion holyMarriage).2 maritalConsent))⟩

/-- IV.27. Chrysostom argues from the cause of marriage to its endurance despite bodily separation. SCTA pl-l4d27c3-d1e143. -/
theorem bodily_separation_can_leave_intact_the_bond_that_the_cited_author_attributes_to_the_will {State : Type}
    (apart : State)
    (separateInBody consentContinues bondContinues : State → Prop)
    (distance : separateInBody apart)
    (will : consentContinues apart)
    (endurance : ∀ s, consentContinues s → bondContinues s) :
    bondContinues apart ∧ ¬ (∀ s, separateInBody s → ¬ bondContinues s) := by
  have remains := endurance apart will
  exact ⟨remains, fun dissolve => dissolve apart distance remains⟩

/-- IV.27. The rival school treats agreement as an indispensable prior condition completed by bodily union. SCTA pl-l4d27c5-d1e115, pl-l4d27c6-d1e112, pl-l4d27c8-d1e130, pl-l4d27c8-d1e134, pl-l4d27c8-d1e137. -/
theorem the_opponents_two_condition_model_delays_the_bond_until_both_agreement_and_intercourse_are_present {Stage : Type}
    (pledge unionStage : Stage)
    (hasPact hasIntercourse married : Stage → Prop)
    (engagement : hasPact pledge)
    (notYet : ¬ hasIntercourse pledge)
    (continuing : hasPact unionStage)
    (laterUnion : hasIntercourse unionStage)
    (school : ∀ t, married t ↔ hasPact t ∧ hasIntercourse t) :
    ¬ married pledge ∧ married unionStage ∧ ¬ (∀ t, hasPact t → married t) := by
  have before : ¬ married pledge := fun h => notYet ((school pledge).1 h).2
  have after := (school unionStage).2 ⟨continuing, laterUnion⟩
  exact ⟨before, after, fun single => before (single pledge engagement)⟩

/-- IV.27. Gregory appeals to Paul’s reciprocal wording about bodily claims and distinguishes a joint course of life from unilateral departure. SCTA pl-l4d27c2-d1e121, pl-l4d27c7-d1e112, pl-l4d27c7-d1e115, pl-l4d27c7-d1e133, pl-l4d27c7-d1e143, pl-l4d27c8-d1e115, pl-l4d27c8-d1e124, pl-l4d27c8-d1e130. -/
theorem reciprocal_spousal_claims_exclude_a_unilateral_vow_of_continence_in_the_marriage_addressed_by_gregory {Person : Type}
    (spouse partner : Person)
    (otherConsents : Person → Person → Prop)
    (mayDepart : Person → Prop)
    (refusal : ¬ otherConsents partner spouse)
    (claim : ∀ p, mayDepart p → otherConsents partner p) :
    ¬ mayDepart spouse ∧ ¬ (∀ p, mayDepart p) := by
  have forbidden : ¬ mayDepart spouse := fun h => refusal (claim spouse h)
  exact ⟨forbidden, fun universal => forbidden (universal spouse)⟩

/-- IV.27. Gregory’s inquiry about Agathosa distinguishes consent or a promise and a separate canonical ground of departure. SCTA pl-l4d27c7-d1e127. -/
theorem tonsure_alone_does_not_authorize_remaining_in_the_monastery_when_the_earlier_marital_claim_stands {Person : Type}
    (husband : Person)
    (tonsured released otherGround mayRemain : Person → Prop)
    (profession : tonsured husband)
    (inquiry : ¬ released husband)
    (noOtherGround : ¬ otherGround husband)
    (alternatives : ∀ p, mayRemain p → released p ∨ otherGround p) :
    ¬ mayRemain husband ∧ ¬ (∀ p, tonsured p → mayRemain p) := by
  have returnRequired : ¬ mayRemain husband := fun h => (alternatives husband h).elim inquiry noOtherGround
  exact ⟨returnRequired, fun uniform => returnRequired (uniform husband profession)⟩

/-- IV.27. Lombard resolves the apparently future use of wife in one authority by distinguishing betrothal with present consent from subsequent rites. SCTA pl-l4d27c9-d1e112, pl-l4d27c9-d1e130, pl-l4d27c9-d1e146, pl-l4d27c9-d1e149. -/
theorem a_spouse_by_present_pact_can_still_await_delivery_and_intercourse {Case : Type}
    (pledged : Case)
    (presentConsent wife delivered intercourse : Case → Prop)
    (pact : presentConsent pledged)
    (bond : ∀ c, presentConsent c → wife c)
    (notDelivered : ¬ delivered pledged)
    (notConsummated : ¬ intercourse pledged) :
    wife pledged ∧ ¬ (∀ c, wife c → delivered c) ∧ ¬ (∀ c, wife c → intercourse c) := by
  have spouse := bond pledged pact
  exact ⟨spouse, fun universal => notDelivered (universal pledged spouse), fun universal => notConsummated (universal pledged spouse)⟩

/-- IV.27. Lombard infers the future character of the earlier pledge from the canon’s positive permission for another marriage. SCTA pl-l4d27c9-d1e158, pl-l4d27c9-d1e164, pl-l4d27c9-d1e170, pl-l4d27c9-d1e174. -/
theorem permission_to_marry_another_while_the_first_promised_partner_lives_excludes_a_prior_present_bond {Case : Type}
    (caseAtIssue : Case)
    (presentPact priorBond mayMarryAnother : Case → Prop)
    (permission : mayMarryAnother caseAtIssue)
    (formation : ∀ c, presentPact c → priorBond c)
    (exclusion : ∀ c, priorBond c → ¬ mayMarryAnother c) :
    ¬ priorBond caseAtIssue ∧ ¬ presentPact caseAtIssue := by
  have noBond : ¬ priorBond caseAtIssue := fun h => exclusion caseAtIssue h permission
  exact ⟨noBond, fun h => noBond (formation caseAtIssue h)⟩

/-- IV.27. Lombard concludes the distinction by applying the priority of the established marriage. SCTA pl-l4d27c10-d1e124. -/
theorem the_first_present_pact_excludes_a_later_competing_bond_even_if_the_later_pair_has_bodily_union {Union : Type}
    (firstUnion laterUnion : Union)
    (presentPact binding laterBodilyUnion permitted : Union → Prop)
    (earlier : presentPact firstUnion)
    (formation : ∀ u, presentPact u → binding u)
    (competition : binding firstUnion → ¬ permitted laterUnion)
    (contact : laterBodilyUnion laterUnion) :
    binding firstUnion ∧ ¬ permitted laterUnion ∧ ¬ (∀ u, laterBodilyUnion u → permitted u) := by
  have firstBond := formation firstUnion earlier
  have barred := competition firstBond
  exact ⟨firstBond, barred, fun physical => barred (physical laterUnion contact)⟩

/-- IV.27. Augustine grounds the parental designation of Joseph in the genuine marriage to Mary. SCTA pl-l4d27c4-d1e130, pl-l4d27c9-d1e130. -/
theorem the_spouse_of_christs_mother_can_be_named_father_under_the_marital_description_without_begetting_christ {Person : Type}
    (joseph mary : Person)
    (marriedTo : Person → Person → Prop)
    (namedFather begotChrist : Person → Prop)
    (marriage : marriedTo joseph mary)
    (designation : ∀ p, marriedTo p mary → namedFather p)
    (virginBirth : ¬ begotChrist joseph) :
    namedFather joseph ∧ ¬ (∀ p, namedFather p → begotChrist p) := by
  have father := designation joseph marriage
  exact ⟨father, fun biological => virginBirth (biological joseph father)⟩

/-- IV.27. Eusebius distinguishes the betrothed person’s choice from a decision belonging to her parents. SCTA pl-l4d27c6-d1e118, pl-l4d27c6-d1e124, pl-l4d27c6-d1e134, pl-l4d27c6-d1e143. -/
theorem the_betrothed_womans_own_permission_to_enter_religion_differs_from_parental_permission_to_pledge_her_to_another {Act : Type}
    (entry reassignment : Act)
    (allowed : Act → Prop)
    (personalChoice : allowed entry)
    (parentalBar : ¬ allowed reassignment) :
    entry ≠ reassignment ∧ ¬ (∀ a, allowed a) := by
  exact ⟨fun same => parentalBar (same ▸ personalChoice), fun universal => parentalBar (universal reassignment)⟩

/-- IV.27. Gregory contrasts civil permission and the divine prohibition in the absence of the other spouse’s agreement. SCTA pl-l4d27c7-d1e115. -/
theorem a_civil_permission_does_not_settle_the_divine_rule_on_unilateral_dissolution_for_religion {Course : Type}
    (departure : Course)
    (civillyPermitted permittedByDivineRule : Course → Prop)
    (civil : civillyPermitted departure)
    (divine : ¬ permittedByDivineRule departure) :
    ¬ (∀ a, civillyPermitted a → permittedByDivineRule a) ∧ (∃ a, civillyPermitted a ∧ ¬ permittedByDivineRule a) := by
  exact ⟨fun transfer => divine (transfer departure civil), ⟨departure, civil, divine⟩⟩

/-- IV.27. The canons cited under Gregory and Julius are adduced to show the force of present betrothal before consummation. SCTA pl-l4d27c9-d1e115, pl-l4d27c9-d1e124, pl-l4d27c9-d1e146. -/
theorem extension_of_affinity_to_the_family_of_a_deceased_spouse_can_precede_bodily_union {Union : Type}
    (betrothal : Union)
    (presentPact bodilyJoined affinityRecognized : Union → Prop)
    (pact : presentPact betrothal)
    (deathBefore : ¬ bodilyJoined betrothal)
    (canon : ∀ u, presentPact u → affinityRecognized u) :
    affinityRecognized betrothal ∧ ¬ (∀ u, affinityRecognized u → bodilyJoined u) := by
  have affinity := canon betrothal pact
  exact ⟨affinity, fun prerequisite => deathBefore (prerequisite betrothal affinity)⟩

/-- IV.27. Lombard applies the preceding distinction of widowhood to the later spouse of the surviving woman. SCTA pl-l4d27c10-d1e112, pl-l4d27c10-d1e115, pl-l4d27c10-d1e121. -/
theorem the_survivor_of_an_exclusively_future_pledge_does_not_trigger_the_widowhood_impediment_to_orders {Person : Type}
    (survivor husband : Person)
    (betrothed wasMarried widow : Person → Prop)
    (barredThroughMarriageTo : Person → Person → Prop)
    (promise : betrothed survivor)
    (futureOnly : ¬ wasMarried survivor)
    (widowhood : ∀ p, widow p → wasMarried p)
    (requirement : ∀ h w, barredThroughMarriageTo h w → widow w) :
    ¬ widow survivor ∧ ¬ barredThroughMarriageTo husband survivor := by
  obtain ⟨_, noWidow⟩ := the_death_of_a_prospective_spouse_does_not_always_leave_a_widow survivor betrothed wasMarried widow promise futureOnly widowhood
  exact ⟨noWidow, fun impediment => noWidow (requirement husband survivor impediment)⟩

/-- IV.27. Nicholas’s response to Theutberga and the subsequent summary independently support the condition of consent. SCTA pl-l4d27c8-d1e124, pl-l4d27c8-d1e130. -/
theorem the_case_of_the_queens_requested_withdrawal_requires_the_same_choice_from_her_spouse {Person : Type}
    (queen king : Person)
    (choosesRetirement : Person → Prop)
    (permitted : Person → Prop)
    (consentsToChoice : Person → Person → Prop)
    (petition : choosesRetirement queen)
    (independent : ¬ choosesRetirement king)
    (condition : ∀ x, permitted x → consentsToChoice king x)
    (sameLife : ∀ x, consentsToChoice king x → choosesRetirement king) :
    (choosesRetirement queen ∧ ¬ permitted queen) ∧ ¬ (∀ p, choosesRetirement p → permitted p) := by
  have lacking : ¬ consentsToChoice king queen := fun shared => independent (sameLife queen shared)
  have restricted := reciprocal_spousal_claims_exclude_a_unilateral_vow_of_continence_in_the_marriage_addressed_by_gregory queen king consentsToChoice permitted lacking condition
  exact ⟨⟨petition, restricted.1⟩, fun appeal => restricted.1 (appeal queen petition)⟩

/-- IV.26. Lombard’s counterfactual reasons from prelapsarian willing to the goodness and potential reward of the action. SCTA pl-l4d26c2-d1e112, pl-l4d26c2-d1e121, pl-l4d26c2-d1e130. -/
theorem the_counterfactual_prelapsarian_marital_office_is_distinguished_from_the_later_need_for_a_remedy {Stage : Type}
    (innocence : Stage)
    (office corruptDesire goodExercise rewardable : Stage → Prop)
    (vocation : office innocence)
    (integrity : ¬ corruptDesire innocence)
    (good : ∀ s, office s → ¬ corruptDesire s → goodExercise s)
    (recompense : ∀ s, goodExercise s → rewardable s) :
    (goodExercise innocence ∧ rewardable innocence) ∧ ¬ (∀ s, office s → corruptDesire s) := by
  have act := good innocence vocation integrity
  exact ⟨⟨act, recompense innocence act⟩, fun universal => integrity (universal innocence vocation)⟩

/-- IV.26. If a universal duty remained, one who did not marry would thereby transgress, contrary to the admitted choice of continence. SCTA pl-l4d26c3-d1e112, pl-l4d26c3-d1e115. -/
theorem a_concession_to_marry_is_distinct_from_a_precept_binding_every_person_in_the_later_condition {Person : Type}
    (continent : Person)
    (marries underPrecept transgressesByOmission : Person → Prop)
    (choice : ¬ marries continent)
    (innocent : ¬ transgressesByOmission continent)
    (binding : ∀ p, underPrecept p → ¬ marries p → transgressesByOmission p) :
    ¬ underPrecept continent ∧ ¬ (∀ p, underPrecept p) := by
  have free : ¬ underPrecept continent := fun law => innocent (binding continent law choice)
  exact ⟨free, fun all => free (all continent)⟩

/-- IV.26. The division of permission supplies a rebuttal to the Tatian assimilation of marriage to fornication. SCTA pl-l4d26c4-d1e112, pl-l4d26c5-d1e115. -/
theorem a_good_but_conceded_state_and_a_tolerated_fault_do_not_share_the_same_moral_classification {Act : Type}
    (marriage toleratedFault : Act)
    (permitted good evil : Act → Prop)
    (state : permitted marriage ∧ good marriage)
    (second : permitted toleratedFault ∧ ¬ good toleratedFault)
    (opposed : ∀ x, evil x → ¬ good x) :
    (¬ (∀ x, permitted x → good x) ∧ ¬ (∀ x, permitted x → ¬ good x)) ∧ ¬ evil marriage := by
  have distinction := being_allowed_can_cover_both_a_conceded_good_and_a_tolerated_fault marriage toleratedFault permitted good state second
  exact ⟨distinction, fun unclean => opposed marriage unclean state.2⟩

/-- IV.26. The author gives distinct lines of scriptural support for the goodness of marriage. SCTA pl-l4d26c5-d1e115, pl-l4d26c5-d1e121. -/
theorem pauls_permitted_marriage_of_a_virgin_and_christs_commendation_at_cana_refute_the_universal_tatian_condemnation {Union : Type}
    (cana virginsUnion : Union)
    (marriage commended sinful : Union → Prop)
    (wedding : marriage cana)
    (event : commended cana)
    (conduct : ∀ x, commended x → ¬ sinful x)
    (virgin : marriage virginsUnion)
    (apostle : ¬ sinful virginsUnion) :
    (marriage cana ∧ ¬ sinful cana) ∧ (marriage virginsUnion ∧ ¬ sinful virginsUnion) ∧ ¬ (∀ x, marriage x → sinful x) := by
  exact ⟨⟨wedding, conduct cana event⟩, ⟨virgin, apostle⟩, fun tatian => apostle (tatian virginsUnion virgin)⟩

/-- IV.26. The reported testimonies of Augustine and Leo are reconciled with the marriage of Mary and Joseph by differentiating signification and personal holiness. SCTA pl-l4d26c6-d1e127, pl-l4d26c6-d1e131, pl-l4d26c6-d1e140, pl-l4d26c6-d1e146, pl-l4d26c6-d1e155, pl-l4d26c6-d1e158. -/
theorem the_negative_testimony_about_imperfect_marriage_can_be_restricted_to_fullness_of_the_twofold_figure {Union : Type}
    (marian other : Union)
    (married signifiesCharity bodily fullFigure lessHoly : Union → Prop)
    (truth : married marian)
    (unity : signifiesCharity marian)
    (virginal : ¬ bodily marian)
    (condition : ∀ u, fullFigure u → bodily u)
    (counter : ¬ lessHoly marian)
    (otherMarriage : married other)
    (completed : fullFigure other) :
    (married marian ∧ ¬ fullFigure marian) ∧ ¬ (∀ u, married u → ¬ fullFigure u → lessHoly u) ∧ (married other ∧ fullFigure other) := by
  have incomplete : ¬ fullFigure marian := fun full => virginal (condition marian full)
  have earlier := a_true_marriage_can_signify_the_union_of_charity_without_the_full_double_figure marian married signifiesCharity bodily fullFigure truth unity virginal condition
  exact ⟨⟨earlier.1.1, incomplete⟩, fun less => counter (less marian truth incomplete), otherMarriage, completed⟩

/-- IV.26. Lombard adds an argument from the definition of sacrament to the examples drawn from Scripture. SCTA pl-l4d26c5-d1e121, pl-l4d26c6-d1e115. -/
theorem the_goodness_of_marriage_also_follows_from_its_admitted_status_as_a_sacred_sign {Institution : Type}
    (marriage : Institution)
    (sacrament sacredSign good : Institution → Prop)
    (classification : sacrament marriage)
    (definition : ∀ r, sacrament r → sacredSign r)
    (worthy : ∀ r, sacredSign r → good r) :
    good marriage ∧ ¬ (sacrament marriage ∧ ¬ good marriage) := by
  have goodness := worthy marriage (definition marriage classification)
  exact ⟨goodness, fun incompatible => incompatible.2 goodness⟩

/-- IV.26. The final scriptural application concerns the spouses’ own love and uses the imperative of Ephesians. SCTA pl-l4d26c6-d1e167. -/
theorem the_spouses_love_signified_by_marriage_is_presented_as_an_obligation_without_presuming_its_fulfilment {Union : Type}
    (caseInView : Union)
    (marital commandedLove owesLove fulfilsLove : Union → Prop)
    (marriage : marital caseInView)
    (pauline : ∀ u, marital u → commandedLove u)
    (imperative : ∀ u, commandedLove u → owesLove u) :
    owesLove caseInView ∧ (¬ fulfilsLove caseInView → ∃ u, owesLove u ∧ ¬ fulfilsLove u) := by
  have obligation := imperative caseInView (pauline caseInView marriage)
  exact ⟨obligation, fun failure => ⟨caseInView, obligation, failure⟩⟩

/-- IV.27. The canon adds episcopal oversight to the spouses’ common decision for the contemplated separation. SCTA pl-l4d27c7-d1e115, pl-l4d27c7-d1e133, pl-l4d27c7-d1e143. -/
theorem the_synodal_rule_requires_episcopal_knowledge_even_when_both_spouses_choose_the_religious_separation {Course : Type}
    (proposal : Course)
    (bothConsent bishopInformed permitted : Course → Prop)
    (common : bothConsent proposal)
    (properRule : ∀ a, permitted a → bothConsent a ∧ bishopInformed a) :
    (¬ bishopInformed proposal → ¬ permitted proposal) ∧ (¬ bishopInformed proposal → ¬ (∀ a, bothConsent a → permitted a)) := by
  constructor
  · exact fun unreported allowed => unreported (properRule proposal allowed).2
  · exact fun unreported sufficient => unreported (properRule proposal (sufficient proposal common)).2

/-- IV.27. The cited canons prescribe different outcomes for offenders and innocent parties, while Lombard diagnoses the absent prior pact from permission to marry elsewhere. SCTA pl-l4d27c9-d1e158, pl-l4d27c9-d1e164, pl-l4d27c9-d1e170, pl-l4d27c9-d1e174. -/
theorem the_conciliar_examples_distinguish_a_personal_penalty_from_the_status_of_an_earlier_marital_pledge {Person : Type}
    (innocent offender : Person)
    (mayMarry presentPact priorBond penalBar : Person → Prop)
    (permission : mayMarry innocent)
    (formation : ∀ x, presentPact x → priorBond x)
    (existing : ∀ x, priorBond x → ¬ mayMarry x)
    (sanction : penalBar offender)
    (effect : ∀ x, penalBar x → ¬ mayMarry x) :
    (¬ priorBond innocent ∧ ¬ presentPact innocent) ∧ ¬ mayMarry offender ∧ innocent ≠ offender := by
  have prior := permission_to_marry_another_while_the_first_promised_partner_lives_excludes_a_prior_present_bond innocent presentPact priorBond mayMarry permission formation existing
  have barred := effect offender sanction
  exact ⟨prior, barred, fun same => barred (same ▸ permission)⟩

/-- IV.27. Pelagius expressly restricts the answer to the specified canonical impediment. SCTA pl-l4d27c10-d1e112, pl-l4d27c10-d1e115, pl-l4d27c10-d1e121. -/
theorem pelagiuss_answer_removes_the_widowhood_impediment_without_deciding_every_requirement_for_orders {Person : Type}
    (survivor husband : Person)
    (betrothed wasMarried widow otherBar eligible : Person → Prop)
    (barredThroughMarriageTo : Person → Person → Prop)
    (pledge : betrothed survivor)
    (futureOnly : ¬ wasMarried survivor)
    (widowhood : ∀ p, widow p → wasMarried p)
    (requirement : ∀ h w, barredThroughMarriageTo h w → widow w)
    (independent : ∀ h, otherBar h → ¬ eligible h) :
    ¬ barredThroughMarriageTo husband survivor ∧ (otherBar husband → ¬ eligible husband) := by
  have particular := the_survivor_of_an_exclusively_future_pledge_does_not_trigger_the_widowhood_impediment_to_orders survivor husband betrothed wasMarried widow barredThroughMarriageTo pledge futureOnly widowhood requirement
  exact ⟨particular.2, independent husband⟩

/-- IV.28. The two consequences follow the separate objects of the future oath and the later present consent. SCTA pl-l4d28c1-d1e115, pl-l4d28c1-d1e120. -/
theorem breach_of_an_earlier_oath_calls_for_penance_while_a_later_valid_marriage_stands {Pact : Type}
    (oath later : Pact)
    (future present married binds broken requiresPenance dissoluble : Pact → Prop)
    (promise : future oath)
    (futureOnly : ¬ present oath)
    (condition : ∀ x, married x → present x)
    (accepted : present later)
    (contract : ∀ x, present x → married x)
    (binding : binds oath)
    (breach : broken oath)
    (penance : ∀ x, binds x → broken x → requiresPenance x)
    (permanence : ∀ x, married x → ¬ dissoluble x) :
    (requiresPenance oath ∧ ¬ married oath) ∧ (married later ∧ ¬ dissoluble later) := by
  have stages := a_sworn_future_marriage_can_bind_the_promisor_without_constituting_a_present_marriage oath later future present married binds promise futureOnly condition accepted contract binding
  exact ⟨⟨penance oath stages.1.1 breach, stages.1.2⟩, stages.2, permanence later stages.2⟩

/-- IV.28. Lombard gives two constructions of the legal text about swearing upon Scripture or in an oratory. SCTA pl-l4d28c1-d1e126, pl-l4d28c1-d1e133. -/
theorem the_legal_oath_formula_admits_a_reading_as_future_duty_and_a_reading_as_present_acceptance {Pact : Type}
    (vow acceptance : Pact)
    (onlyFuture presentlyAccepts owesPerformance isMarried : Pact → Prop)
    (future : onlyFuture vow)
    (perform : ∀ p, onlyFuture p → owesPerformance p)
    (laterOnly : ∀ p, onlyFuture p → ¬ presentlyAccepts p)
    (needed : ∀ p, isMarried p → presentlyAccepts p)
    (agreement : presentlyAccepts acceptance)
    (forms : ∀ p, presentlyAccepts p → isMarried p) :
    (owesPerformance vow ∧ ¬ isMarried vow) ∧ isMarried acceptance := by
  have noBond : ¬ isMarried vow := fun union => laterOnly vow future (needed vow union)
  exact ⟨⟨perform vow future, noBond⟩, forms acceptance agreement⟩

/-- IV.28. The response distinguishes sacramental substance, fitting celebration, and the analogy between secrecy and illicit unions. SCTA pl-l4d28c1-d1e136, pl-l4d28c1-d1e142, pl-l4d28c1-d1e148, pl-l4d28c2-d1e112, pl-l4d28c2-d1e115, pl-l4d28c2-d1e118. -/
theorem evaristuss_marriage_solemnities_can_be_owed_even_when_their_absence_leaves_a_marriage_substantially_valid {Pact : Type}
    (privatePact : Pact)
    (present married publicSolemnity dulyCelebrated illicitInSubstance : Pact → Prop)
    (acceptance : present privatePact)
    (substance : ∀ p, present p → married p)
    (hidden : ¬ publicSolemnity privatePact)
    (decorum : ∀ p, dulyCelebrated p → publicSolemnity p)
    (contrary : ∀ p, married p → ¬ illicitInSubstance p) :
    married privatePact ∧ ¬ dulyCelebrated privatePact ∧ ¬ illicitInSubstance privatePact := by
  have contract := substance privatePact acceptance
  exact ⟨contract, fun full => hidden (decorum privatePact full), contrary privatePact contract⟩

/-- IV.28. The later profession provides public evidence of the consent which already formed the marriage. SCTA pl-l4d28c2-d1e118. -/
theorem public_acknowledgment_can_change_the_courts_competence_while_the_earlier_secret_marriage_remains_the_same {Pact Stage : Type}
    (pact : Pact)
    (earlier later : Stage)
    (present married : Pact → Prop)
    (evidence mayJudge : Stage → Pact → Prop)
    (consent : present pact)
    (formation : ∀ p, present p → married p)
    (hidden : ¬ evidence earlier pact)
    (procedure : ∀ p, mayJudge earlier p → evidence earlier p)
    (acknowledged : evidence later pact)
    (admission : ∀ p, evidence later p → mayJudge later p) :
    married pact ∧ ¬ mayJudge earlier pact ∧ mayJudge later pact := by
  have atFirst := a_secret_present_pact_can_be_valid_while_its_public_proof_is_unavailable pact present married (evidence earlier) (mayJudge earlier) consent formation hidden procedure
  exact ⟨atFirst.1, atFirst.2, admission pact acknowledged⟩

/-- IV.28. Bede’s testimony and the author’s interpretation of Mary’s question supply the premise about an enduring purpose. SCTA pl-l4d28c3-d1e115. -/
theorem a_requirement_of_intended_intercourse_would_make_marys_marital_consent_conflict_with_her_professed_purpose {Person : Type}
    (mary : Person)
    (married purpose intendsIntercourse faithfulToPurpose : Person → Prop)
    (union : married mary)
    (intention : purpose mary)
    (fidelity : faithfulToPurpose mary)
    (contradiction : ∀ x, purpose x → intendsIntercourse x → ¬ faithfulToPurpose x) :
    ¬ intendsIntercourse mary ∧ ¬ (∀ x, married x → intendsIntercourse x) := by
  have noIntent : ¬ intendsIntercourse mary := fun h => contradiction mary intention h fidelity
  exact ⟨noIntent, fun requisite => noIntent (requisite mary union)⟩

/-- IV.28. Lombard applies his earlier three-way reading of Eve’s formation to the partnership accepted in present words. SCTA pl-l4d28c4-d1e112, pl-l4d28c4-d1e115, pl-l4d28c4-d1e118. -/
theorem the_genesis_sign_of_the_side_supplies_the_partnership_reading_of_the_present_marital_formula {Part : Type}
    (head foot side selected : Part)
    (rule servitude partnership : Part → Prop)
    (alternatives : selected = head ∨ selected = foot ∨ selected = side)
    (headSign : rule head)
    (footSign : servitude foot)
    (companionship : ¬ rule selected ∧ ¬ servitude selected)
    (typology : partnership side) :
    selected = side ∧ partnership selected := by
  have choice := the_side_is_the_fitting_sign_when_rule_and_servitude_are_both_excluded head foot side selected rule servitude alternatives headSign footSign companionship
  exact ⟨choice, choice ▸ typology⟩

/-- IV.28. The accepted object of consent is conjugal society, from which ordinary residence follows with an express exception. SCTA pl-l4d28c4-d1e112, pl-l4d28c4-d1e118. -/
theorem a_joint_religious_separation_qualifies_the_ordinary_duty_of_cohabitation_without_erasing_the_partnership {Union : Type}
    (caseInView : Union)
    (presentPartnership married jointReligiousSeparation owesResidence : Union → Prop)
    (acceptance : presentPartnership caseInView)
    (formation : ∀ u, presentPartnership u → married u)
    (regular : ∀ u, married u → ¬ jointReligiousSeparation u → owesResidence u)
    (exceptional : ∀ u, jointReligiousSeparation u → ¬ owesResidence u) :
    married caseInView ∧ (¬ jointReligiousSeparation caseInView → owesResidence caseInView) ∧ (jointReligiousSeparation caseInView → ¬ owesResidence caseInView) := by
  have bond := formation caseInView acceptance
  exact ⟨bond, regular caseInView bond, exceptional caseInView⟩

/-- IV.27. The legal formula describes an indivisible common life. Lombard restricts his use to eligible believers and spells out an exclusive continuing bond during their joint life. SCTA pl-l4d27c2-d1e115, pl-l4d27c2-d1e121. -/
theorem the_definition_by_indivisible_life_entails_exclusivity_within_its_stated_scope {Union Time : Type}
    (within beyond : Union)
    (described eligible faithful : Union → Prop)
    (bothLive bond admitsAnother : Union → Time → Prop)
    (included : described within)
    (restriction : ∀ u, described u → eligible u ∧ faithful u)
    (continuity : ∀ u t, described u → bothLive u t → bond u t)
    (exclusivity : ∀ u t, bond u t → ¬ admitsAnother u t)
    (outside : ¬ faithful beyond) :
    (eligible within ∧ faithful within) ∧ (∀ t, bothLive within t → bond within t ∧ ¬ admitsAnother within t) ∧ ¬ described beyond := by
  refine ⟨restriction within included, ?_, fun h => outside (restriction beyond h).2⟩
  intro t alive
  have persists := continuity within t included alive
  exact ⟨persists, exclusivity within t persists⟩

/-- IV.27. Nicholas distinguishes the customary rites even poor couples cannot all provide from the parties’ consent. Without that consent even rites and bodily union together fail; ceremonies are not constitutive. SCTA pl-l4d27c3-d1e131, pl-l4d27c3-d1e137, pl-l4d27c3-d1e143, pl-l4d27c3-d1e159. -/
theorem the_consent_of_the_parties_and_the_presence_of_the_rites_answer_different_questions_in_nicholass_response {Union : Type}
    (solemn humble : Union)
    (consents allRites joinedInBody trulyMarried : Union → Prop)
    (withoutConsent : ¬ consents solemn)
    (ritual : allRites solemn)
    (contact : joinedInBody solemn)
    (personal : ∀ u, trulyMarried u ↔ consents u)
    (agreement : consents humble)
    (poverty : ¬ allRites humble) :
    (allRites solemn ∧ joinedInBody solemn ∧ ¬ trulyMarried solemn) ∧ (trulyMarried humble ∧ ¬ allRites humble) ∧ ¬ (∀ u, allRites u ∧ joinedInBody u → trulyMarried u) ∧ ¬ (∀ u, trulyMarried u → allRites u) := by
  have failed : ¬ trulyMarried solemn := fun h => withoutConsent ((personal solemn).1 h)
  have formed := (personal humble).2 agreement
  exact ⟨⟨ritual, contact, failed⟩, ⟨formed, poverty⟩, fun h => failed (h solemn ⟨ritual, contact⟩), fun h => poverty (h humble formed)⟩

/-- IV.27. Aquinas and Bonaventure construe the awkward qualification about fraud as referring to outwardly indicated fraud. In their reading the external tribunal and conscience can give different verdicts on a simulated present formula. SCTA pl-l4d27c3-d1e115, pl-l4d27c3-d1e118. -/
theorem the_outward_judgment_and_the_bond_in_conscience_can_diverge_in_the_later_gloss_on_lombards_words {Case : Type}
    (silent uttered : Case)
    (expressed freeOfCoercion noOutwardFraud presentFormula outwardBond inwardConsent bondInConscience : Case → Prop)
    (silence : ¬ expressed silent)
    (words : presentFormula uttered)
    (freedom : freeOfCoercion uttered)
    (appearance : noOutwardFraud uttered)
    (evidence : ∀ c, outwardBond c → expressed c)
    (decision : ∀ c, presentFormula c → freeOfCoercion c → noOutwardFraud c → outwardBond c)
    (simulation : ¬ inwardConsent uttered)
    (intention : ∀ c, bondInConscience c → inwardConsent c) :
    (¬ outwardBond silent ∧ outwardBond uttered) ∧ ¬ bondInConscience uttered ∧ ¬ (∀ c, outwardBond c → bondInConscience c) := by
  have external := an_unexpressed_intention_and_a_freely_expressed_present_formula_have_different_force_in_the_reported_cases silent uttered expressed freeOfCoercion noOutwardFraud presentFormula outwardBond silence words freedom appearance evidence decision
  have inward : ¬ bondInConscience uttered := fun h => simulation (intention uttered h)
  exact ⟨⟨external.1, external.2.1⟩, inward, fun rule => inward (rule uttered external.2.1)⟩

/-- IV.27. Augustine supplies the custom of deferring delivery of a betrothed bride. Lombard’s other case shows that delay alone cannot classify the consent as merely future. SCTA pl-l4d27c9-d1e149, pl-l4d27c9-d1e183, pl-l4d27c9-d1e186. -/
theorem deferred_delivery_can_accompany_either_a_future_pledge_or_an_already_effective_present_pact {Case : Type}
    (promised accepted : Case)
    (future presentConsent wife delivered intercourse : Case → Prop)
    (promise : future promised)
    (noPresent : ¬ presentConsent promised)
    (necessary : ∀ c, wife c → presentConsent c)
    (acceptance : presentConsent accepted)
    (formation : ∀ c, presentConsent c → wife c)
    (custom : ¬ delivered promised)
    (awaits : ¬ delivered accepted)
    (virgin : ¬ intercourse accepted) :
    (¬ delivered promised ∧ ¬ wife promised) ∧ (¬ delivered accepted ∧ wife accepted) ∧ ¬ (∀ c, ¬ delivered c → wife c) ∧ ¬ (∀ c, ¬ delivered c → ¬ wife c) := by
  have kinds := a_future_marital_promise_alone_cannot_supply_the_present_personal_consent_that_constitutes_a_marriage promised accepted future presentConsent wife promise noPresent necessary acceptance formation
  have spouse := a_spouse_by_present_pact_can_still_await_delivery_and_intercourse accepted presentConsent wife delivered intercourse acceptance formation awaits virgin
  exact ⟨⟨custom, kinds.1.2⟩, ⟨awaits, spouse.1⟩, fun h => kinds.1.2 (h promised custom), fun h => h accepted awaits spouse.1⟩

/-- IV.27. Gregory orders an inquiry concerning Agathosa’s complaint. A confirmed agreement gives a branch under which the husband remains. Without consent, promise or a separate cause he is to return despite tonsure. These are hypothetical findings, not two reported events. SCTA pl-l4d27c7-d1e127. -/
theorem the_two_possible_findings_on_agathosas_petition_call_for_opposite_decisions_about_the_husband_despite_the_same_tonsure {Finding : Type}
    (confirmed unfounded : Finding)
    (tonsured consent promise exception mayRemain returnDue : Finding → Prop)
    (sameTonsure : tonsured confirmed ∧ tonsured unfounded)
    (first : promise confirmed)
    (second : ¬ consent unfounded ∧ ¬ promise unfounded ∧ ¬ exception unfounded)
    (approval : ∀ x, consent x ∨ promise x → mayRemain x)
    (grounds : ∀ x, mayRemain x → (consent x ∨ promise x) ∨ exception x)
    (remedy : ∀ x, ¬ mayRemain x → returnDue x) :
    (mayRemain confirmed ∧ ¬ mayRemain unfounded ∧ returnDue unfounded) ∧ (tonsured confirmed ∧ tonsured unfounded ∧ confirmed ≠ unfounded) ∧ ¬ (∀ x, tonsured x → mayRemain x) := by
  have negative := tonsure_alone_does_not_authorize_remaining_in_the_monastery_when_the_earlier_marital_claim_stands unfounded tonsured (fun x => consent x ∨ promise x) exception mayRemain sameTonsure.2 (fun h => h.elim second.1 second.2.1) second.2.2 grounds
  have positive := approval confirmed (Or.inr first)
  have distinct : confirmed ≠ unfounded := fun h => negative.1 (h ▸ positive)
  exact ⟨⟨positive,negative.1,remedy unfounded negative.1⟩,⟨sameTonsure.1,sameTonsure.2,distinct⟩,negative.2⟩

/-- IV.27. Consent to the husband’s conversion and the wife’s own promise are disjunctive objects of inquiry. The phrase as she promised grounds the direction to fulfil a personal promise. The formula tests exactly what the disjunction licenses. SCTA pl-l4d27c7-d1e127. -/
theorem the_wifes_own_promise_and_her_permission_for_her_husbands_departure_are_two_different_matters_to_establish {Finding : Type}
    (pledged consentOnly : Finding)
    (allowsDeparture promisesChange hasGround owedByPromise : Finding → Prop)
    (promise : promisesChange pledged)
    (consent : allowsDeparture consentOnly)
    (noPromise : ¬ promisesChange consentOnly)
    (inquiry : ∀ f, hasGround f ↔ allowsDeparture f ∨ promisesChange f)
    (obligation : ∀ f, owedByPromise f ↔ promisesChange f) :
    (hasGround pledged ∧ owedByPromise pledged) ∧ (hasGround consentOnly ∧ ¬ owedByPromise consentOnly) ∧ ¬ (∀ f, hasGround f → owedByPromise f) := by
  have established := (inquiry pledged).2 (Or.inr promise)
  have own := (obligation pledged).2 promise
  have released := (inquiry consentOnly).2 (Or.inl consent)
  have noOwn : ¬ owedByPromise consentOnly := fun h => noPromise ((obligation consentOnly).1 h)
  exact ⟨⟨established,own⟩,⟨released,noOwn⟩,fun all => noOwn (all consentOnly released)⟩

/-- IV.27. Gregory’s two letters distinguish mutual continence from a supposed conversion that leaves the other spouse in a position of spiritual danger. The wife’s ruin is named as a possibility to be avoided, without an allegation that she sinned. The Master’s Pauline commentary interprets 1 Corinthians 7:4–5 in the same reciprocal sense. SCTA pl-l4d27c7-d1e115, pl-l4d27c7-d1e127. -/
theorem a_shared_commitment_to_continence_and_the_risk_imposed_by_unilateral_departure_bear_different_judgments_in_gregorys_letters {Person Course : Type}
    (husband wife : Person)
    (joint unilateral : Course)
    (chosenBy : Course → Person → Prop)
    (shared : Course → Prop)
    (consents : Person → Person → Prop)
    (mayDepart : Person → Prop)
    (exposed alreadyFell : Person → Prop)
    (common : chosenBy joint husband ∧ chosenBy joint wife)
    (oneSide : chosenBy unilateral husband ∧ ¬ chosenBy unilateral wife)
    (union : ∀ c, shared c ↔ chosenBy c husband ∧ chosenBy c wife)
    (refusal : ¬ consents wife husband)
    (claim : ∀ x, mayDepart x → consents wife x)
    (danger : exposed wife)
    (openCase : ¬ alreadyFell wife) :
    (shared joint ∧ ¬ shared unilateral ∧ joint ≠ unilateral) ∧ ¬ mayDepart husband ∧ (exposed wife ∧ ¬ alreadyFell wife) ∧ ¬ (∀ p, exposed p → alreadyFell p) := by
  have together := (union joint).2 common
  have separate : ¬ shared unilateral := fun h => oneSide.2 ((union unilateral).1 h).2
  have distinct : joint ≠ unilateral := fun h => separate (h ▸ together)
  have blocked := reciprocal_spousal_claims_exclude_a_unilateral_vow_of_continence_in_the_marriage_addressed_by_gregory husband wife consents mayDepart refusal claim
  exact ⟨⟨together,separate,distinct⟩,blocked.1,⟨danger,openCase⟩,fun all => openCase (all wife danger)⟩

end Lombard
