import Scholasticism.Lombard.ReciprocityPatriarchsAndCapacityArguments
namespace Lombard

/-- IV.35.1. The inequality explained by Innocent concerns evidence available for ecclesial discipline, despite a common rule. SCTA pl-l4d35c1-d1e127, pl-l4d35c1-d1e134, pl-l4d35c1-d1e137. -/
theorem unequal_reporting_of_adultery_is_compatible_with_the_same_standard_for_both_spouses {Case : Type}
    (reported hidden : Case)
    (proved subjectToRule disciplined : Case → Prop)
    (first : subjectToRule reported)
    (second : subjectToRule hidden)
    (publicFact : proved reported)
    (secret : ¬ proved hidden)
    (enforce : ∀ c, subjectToRule c → proved c → disciplined c)
    (necessary : ∀ c, disciplined c → proved c) :
    disciplined reported ∧ subjectToRule hidden ∧ ¬ disciplined hidden := by
  exact ⟨enforce reported first publicFact, second, fun h => secret (necessary hidden h)⟩

/-- IV.35.3. Remaining with an unrepentant offender and restoration after repentance meet distinct conditions. SCTA pl-l4d35c3-d1e161, pl-l4d35c3-d1e164, pl-l4d35c3-d1e173, pl-l4d35c3-d1e186, pl-l4d35c3-d1e198, pl-l4d35c3-d1e201, pl-l4d35c3-d1e207, pl-l4d35c3-d1e216, pl-l4d35c3-d1e222, pl-l4d35c3-d1e232. -/
theorem a_prohibition_on_condoning_continued_adultery_does_not_exclude_reconciliation_after_repentance {Case : Type}
    (restored : Case)
    (repents persists condones mayReconcile : Case → Prop)
    (change : repents restored)
    (desists : ∀ c, repents c → ¬ persists c)
    (complicity : ∀ c, condones c → persists c)
    (pardon : ∀ c, repents c → mayReconcile c) :
    mayReconcile restored ∧ ¬ condones restored := by
  exact ⟨pardon restored change, fun h => desists restored change (complicity restored h)⟩

/-- IV.36.3. A change of one spouse’s condition after marriage need not transfer status to the other or release the existing bond. SCTA pl-l4d36c3-d1e115, pl-l4d36c3-d1e121. -/
theorem a_later_assumption_of_servitude_does_not_subject_an_existing_spouse_to_the_same_status {Person : Type}
    (husband wife : Person)
    (servile free : Person → Prop)
    (bond : Prop)
    (laterStatus : servile husband)
    (unchanged : free wife)
    (exclusive : ∀ p, free p → ¬ servile p)
    (marriage : bond) :
    bond ∧ servile husband ∧ ¬ servile wife := by
  exact ⟨marriage, laterStatus, exclusive wife unchanged⟩

/-- IV.37.2. The spiritual character of ecclesial discipline defeats the alleged inference to physical punishment at the hands of the spouse. SCTA pl-l4d37c2-d1e115, pl-l4d37c2-d1e121, pl-l4d37c2-d1e127. -/
theorem a_rule_about_penance_for_killing_a_spouse_conveys_no_permission_to_kill_an_unfaithful_spouse {Response : Type}
    (killing : Response)
    (authorized spiritual : Response → Prop)
    (physical : ¬ spiritual killing)
    (discipline : ∀ r, authorized r → spiritual r) :
    ¬ authorized killing := by
  intro permission
  exact physical (discipline killing permission)

/-- IV.38.2. The figurative condition regarding the partner’s death can be met by actual abandonment of the relation. SCTA pl-l4d38c2-d1e181, pl-l4d38c2-d1e187, pl-l4d38c2-d1e193. -/
theorem forgoing_an_illicit_union_can_satisfy_the_interpreted_condition_without_the_other_partys_death {Case : Type}
    (amended : Case)
    (withdraws partnerAlive admissible : Case → Prop)
    (departure : withdraws amended)
    (life : partnerAlive amended)
    (restoration : ∀ c, withdraws c → admissible c) :
    admissible amended ∧ partnerAlive amended := by
  exact ⟨restoration amended departure, life⟩

/-- IV.38.3. An innocently mistaken second partner can be excused although the first marriage persists. SCTA pl-l4d38c3-d1e115, pl-l4d38c3-d1e118, pl-l4d38c3-d1e124, pl-l4d38c3-d1e128, pl-l4d38c3-d1e131. -/
theorem an_existing_legal_bond_and_an_innocent_mistake_can_coexist_in_a_putative_second_union {Case : Type}
    (captivity : Case)
    (priorBond secondValid honestMistake excused : Case → Prop)
    (living : priorBond captivity)
    (incompatibility : ∀ c, priorBond c → ¬ secondValid c)
    (ignorance : honestMistake captivity)
    (excuse : ∀ c, honestMistake c → excused c) :
    ¬ secondValid captivity ∧ excused captivity := by
  exact ⟨incompatibility captivity living, excuse captivity ignorance⟩

/-- IV.35. The apparent permission attributed to Ambrose. SCTA pl-l4d35c3-d1e118, pl-l4d35c3-d1e130, pl-l4d35c3-d1e140, pl-l4d35c3-d1e149. -/
theorem an_omitted_parallel_clause_need_not_confer_a_different_permission_to_remarry {Party : Type}
    (husband wife : Party)
    (mayRemarryWhileOtherLives : Party → Prop)
    (explicit : ¬ mayRemarryWhileOtherLives wife)
    (parallel : mayRemarryWhileOtherLives husband ↔ mayRemarryWhileOtherLives wife) :
    ¬ mayRemarryWhileOtherLives husband ∧ ¬ mayRemarryWhileOtherLives wife := by
  exact ⟨fun permitted => explicit (parallel.mp permitted), explicit⟩

/-- IV.35. Two authorities on a marriage after adultery. SCTA pl-l4d35c4-d1e118, pl-l4d35c4-d1e124, pl-l4d35c4-d1e131, pl-l4d35c4-d1e134, pl-l4d35c4-d1e143, pl-l4d35c4-d1e149, pl-l4d35c4-d1e152. -/
theorem different_prior_conduct_allows_the_two_authorities_about_later_marriage_to_be_distinguished {Case : Type}
    (repented planned : Case)
    (earlierAdultery mayMarry : Case → Prop)
    (cleared : earlierAdultery repented ∧ mayMarry repented)
    (aggravated : earlierAdultery planned ∧ ¬ mayMarry planned) :
    ¬ (∀ c, earlierAdultery c → mayMarry c) ∧ ¬ (∀ c, earlierAdultery c → ¬ mayMarry c) := by
  exact ⟨fun all => aggravated.2 (all planned aggravated.1), fun none => none repented cleared.1 cleared.2⟩

/-- IV.38. The quoted reading of 1 Timothy distinguishes willing to marry from the celebration of the marriage. SCTA pl-l4d38c2-d1e125, pl-l4d38c2-d1e137. -/
theorem a_breach_at_the_level_of_intention_does_not_require_the_later_wedding {Person : Type}
    (widow : Person)
    (vowed intendsMarriage married breaches : Person → Prop)
    (promise : vowed widow)
    (intention : intendsMarriage widow)
    (unwed : ¬ married widow)
    (reading : ∀ p, vowed p → intendsMarriage p → breaches p) :
    breaches widow ∧ ¬ (∀ p, breaches p → married p) := by
  have violation := reading widow promise intention
  exact ⟨violation, fun rule => unwed (rule widow violation)⟩

/-- IV.38. Lombard extends the prohibition beyond the widows and virgins named, then examines differing force of vows. SCTA pl-l4d38c2-d1e121, pl-l4d38c2-d1e125, pl-l4d38c2-d1e177. -/
theorem the_prior_vow_can_change_the_licitness_of_an_act_previously_open_to_the_person {State : Type}
    (before after : State)
    (underVow permitted : State → Prop)
    (earlier : permitted before)
    (promise : underVow after)
    (undertaking : ∀ s, underVow s → ¬ permitted s) :
    ¬ permitted after ∧ before ≠ after ∧ ¬ (∀ s t, permitted s → permitted t) := by
  have refusal := undertaking after promise
  exact ⟨refusal, fun same => refusal (same ▸ earlier), fun permanent => refusal (permanent before after earlier)⟩

/-- IV.36. Lombard’s recapitulation distinguishes a permitted dissolution from a compulsory one. SCTA pl-l4d36c1-d1e118, pl-l4d36c1-d1e127, pl-l4d36c4-d1e130. -/
theorem the_optional_dismissal_in_a_case_of_concealed_status_is_distinct_from_an_obligation_to_separate {Union : Type}
    (deceived : Union)
    (mayDismiss mayRemain mustDismiss : Union → Prop)
    (choice : mayDismiss deceived)
    (retention : mayRemain deceived)
    (necessity : ∀ u, mustDismiss u → ¬ mayRemain u) :
    (∃ u, mayDismiss u ∧ ¬ mustDismiss u) ∧ ¬ (∀ u, mayDismiss u → mustDismiss u) := by
  have optional : ¬ mustDismiss deceived := fun must => necessity deceived must retention
  exact ⟨⟨deceived, choice, optional⟩, fun general => optional (general deceived choice)⟩

/-- IV.35. Jerome, Innocent and Augustine address the same marital rule from the perspectives of standing, evidence and the accusing party’s conduct. SCTA pl-l4d35c1-d1e115, pl-l4d35c1-d1e118, pl-l4d35c1-d1e127, pl-l4d35c1-d1e134, pl-l4d35c2-d1e115, pl-l4d35c2-d1e118, pl-l4d35c2-d1e137. -/
theorem equal_standing_to_accuse_and_disqualification_for_ones_own_fault_apply_under_distinct_conditions {Person : Type}
    (husband wife : Person)
    (party hasStanding guilty mayExerciseGround : Person → Prop)
    (spouses : party husband ∧ party wife)
    (standing : ∀ p, party p → hasStanding p)
    (his : guilty husband)
    (hers : guilty wife)
    (equity : ∀ p, mayExerciseGround p → ¬ guilty p) :
    (hasStanding husband ∧ hasStanding wife) ∧ ¬ mayExerciseGround husband ∧ ¬ mayExerciseGround wife := by
  have both := mutual_guilt_defeats_each_spouses_accusation_on_this_ground husband wife guilty mayExerciseGround his hers equity
  exact ⟨⟨standing husband spouses.1, standing wife spouses.2⟩, both⟩

/-- IV.35. Paul’s disjunction is interpreted symmetrically, with the earlier bond still in place. SCTA pl-l4d35c3-d1e115, pl-l4d35c3-d1e118, pl-l4d35c3-d1e130, pl-l4d35c3-d1e140, pl-l4d35c3-d1e149, pl-l4d35c3-d1e155, pl-l4d35c3-d1e161. -/
theorem a_permitted_separation_leaves_the_options_of_remaining_unmarried_or_restoring_the_existing_union {Party : Type}
    (husband wife : Party)
    (mayRemarry mayRemainUnmarried mayReconcile : Party → Prop)
    (explicitRule : ¬ mayRemarry wife)
    (sameRule : mayRemarry husband ↔ mayRemarry wife)
    (possibilities : ∀ p, ¬ mayRemarry p → mayRemainUnmarried p ∨ mayReconcile p) :
    (¬ mayRemarry husband ∧ ¬ mayRemarry wife) ∧ (mayRemainUnmarried husband ∨ mayReconcile husband) ∧ (mayRemainUnmarried wife ∨ mayReconcile wife) := by
  have both := an_omitted_parallel_clause_need_not_confer_a_different_permission_to_remarry husband wife mayRemarry explicitRule sameRule
  exact ⟨both, possibilities husband both.1, possibilities wife both.2⟩

/-- IV.35. The descriptions of complicity and of remission must be tested at the appropriate time. SCTA pl-l4d35c3-d1e164, pl-l4d35c3-d1e173, pl-l4d35c3-d1e186, pl-l4d35c3-d1e198, pl-l4d35c3-d1e201, pl-l4d35c3-d1e207, pl-l4d35c3-d1e216, pl-l4d35c3-d1e222, pl-l4d35c3-d1e232. -/
theorem the_citations_on_persistent_adultery_and_the_penitents_return_apply_to_different_moral_states {Case : Type}
    (unrepentant restored : Case)
    (persists repents condones mayReconcile presentlyCharged : Case → Prop)
    (persistence : persists unrepentant)
    (warning : ∀ c, persists c → condones c → presentlyCharged c)
    (amendment : repents restored)
    (desists : ∀ c, repents c → ¬ persists c)
    (complicity : ∀ c, condones c → persists c)
    (pardon : ∀ c, repents c → mayReconcile c) :
    (condones unrepentant → presentlyCharged unrepentant) ∧ (mayReconcile restored ∧ ¬ condones restored) ∧ unrepentant ≠ restored := by
  have amended := a_prohibition_on_condoning_continued_adultery_does_not_exclude_reconciliation_after_repentance restored repents persists condones mayReconcile amendment desists complicity pardon
  exact ⟨warning unrepentant persistence, amended, fun same => desists restored amendment (same ▸ persistence)⟩

/-- IV.35. Lombard distinguishes Leo, two separate Augustinian testimonies, and the further aggravating circumstances. SCTA pl-l4d35c4-d1e118, pl-l4d35c4-d1e124, pl-l4d35c4-d1e131, pl-l4d35c4-d1e134, pl-l4d35c4-d1e143, pl-l4d35c4-d1e149, pl-l4d35c4-d1e152. -/
theorem an_adulterous_pledge_before_death_and_a_later_honorable_pact_between_otherwise_free_parties_have_different_impediments {Case : Type}
    (cleared aggravated : Case)
    (priorAdultery repented earlierPledge plottedDeath firstMarriageEnded mayMarry : Case → Prop)
    (bothEnded : firstMarriageEnded cleared ∧ firstMarriageEnded aggravated)
    (clearedCase : priorAdultery cleared ∧ repented cleared ∧ ¬ earlierPledge cleared ∧ ¬ plottedDeath cleared)
    (aggravatedCase : priorAdultery aggravated ∧ (earlierPledge aggravated ∨ plottedDeath aggravated))
    (sufficient : ∀ c, firstMarriageEnded c → repented c → ¬ earlierPledge c → ¬ plottedDeath c → mayMarry c)
    (prohibition : ∀ c, earlierPledge c ∨ plottedDeath c → ¬ mayMarry c) :
    (mayMarry cleared ∧ firstMarriageEnded aggravated ∧ ¬ mayMarry aggravated) ∧ ¬ (∀ c, priorAdultery c → mayMarry c) ∧ ¬ (∀ c, priorAdultery c → ¬ mayMarry c) := by
  have free := sufficient cleared bothEnded.1 clearedCase.2.1 clearedCase.2.2.1 clearedCase.2.2.2
  have bar := prohibition aggravated aggravatedCase.2
  have scope := different_prior_conduct_allows_the_two_authorities_about_later_marriage_to_be_distinguished cleared aggravated priorAdultery mayMarry ⟨clearedCase.1, free⟩ ⟨aggravatedCase.1, bar⟩
  exact ⟨⟨free, bothEnded.2, bar⟩, scope⟩

/-- IV.36. The specific status case deferred in IV.30 is here limited by knowledge at the time of the contract. SCTA pl-l4d36c1-d1e118, pl-l4d36c1-d1e127, pl-l4d36c1-d1e137, pl-l4d36c4-d1e130. -/
theorem the_known_status_of_a_spouse_and_a_mistake_about_that_status_lead_to_different_options_under_the_cited_rule {Union : Type}
    (knowing deceived : Union)
    (statusKnown choiceToRemain mayDismissOnStatus mustSeparate : Union → Prop)
    (informed : statusKnown knowing)
    (fraud : ¬ statusKnown deceived)
    (knownRule : ∀ u, statusKnown u → ¬ mayDismissOnStatus u)
    (unknownRule : ∀ u, ¬ statusKnown u → mayDismissOnStatus u)
    (canStay : choiceToRemain deceived)
    (exclusion : ∀ u, mustSeparate u → ¬ choiceToRemain u) :
    (¬ mayDismissOnStatus knowing ∧ mayDismissOnStatus deceived) ∧ ¬ mustSeparate deceived ∧ ¬ (∀ u, mayDismissOnStatus u → mustSeparate u) := by
  have may := unknownRule deceived fraud
  have choice := the_optional_dismissal_in_a_case_of_concealed_status_is_distinct_from_an_obligation_to_separate deceived mayDismissOnStatus choiceToRemain mustSeparate may canStay exclusion
  exact ⟨⟨knownRule knowing informed, may⟩, fun forced => exclusion deceived forced canStay, choice.2⟩

/-- IV.36. Lombard distinguishes what the canon expressly protects from the two readings of its concluding condition. SCTA pl-l4d36c2-d1e121, pl-l4d36c2-d1e130, pl-l4d36c2-d1e134. -/
theorem a_canon_protecting_a_recognized_marriage_does_not_by_itself_settle_the_disputed_case_where_the_masters_were_unaware {Union : Type}
    (recognized unreported : Union)
    (mastersConsent otherwiseRecognized protectedByCanon realMarriage : Union → Prop)
    (first : mastersConsent recognized ∧ otherwiseRecognized recognized)
    (rule : ∀ u, otherwiseRecognized u → mastersConsent u → protectedByCanon u)
    (second : ¬ mastersConsent unreported) :
    protectedByCanon recognized ∧ (realMarriage unreported → ¬ (∀ u, realMarriage u → mastersConsent u)) := by
  exact ⟨rule recognized first.2 first.1, fun marriage required => second (required unreported marriage)⟩

/-- IV.36. The synodal case distinguishes the condition at consent and the later unilateral act. SCTA pl-l4d36c3-d1e115, pl-l4d36c3-d1e121. -/
theorem one_spouses_later_self_enslavement_gives_no_original_mistake_and_no_transfer_of_status_to_the_other_spouse {Person : Type}
    (husband wife : Person)
    (servile free : Person → Prop)
    (bond initialServitude originalError : Prop)
    (atContract : ¬ initialServitude)
    (errorScope : originalError → initialServitude)
    (laterStatus : servile husband)
    (wifesCondition : free wife)
    (exclusive : ∀ p, free p → ¬ servile p)
    (marriage : bond) :
    (bond ∧ servile husband ∧ ¬ servile wife) ∧ ¬ originalError := by
  have continuity := a_later_assumption_of_servitude_does_not_subject_an_existing_spouse_to_the_same_status husband wife servile free bond laterStatus wifesCondition exclusive marriage
  exact ⟨continuity, fun mistake => atContract (errorScope mistake)⟩

/-- IV.36. The historical thresholds are given with a rationale for understanding and a separate later stage of consent. SCTA pl-l4d36c4-d1e115, pl-l4d36c4-d1e124. -/
theorem the_cited_medieval_rules_distinguish_early_betrothal_contractual_capacity_and_a_later_choice_to_continue {Stage : Type}
    (initial later : Stage)
    (understands validBetrothal mature jointlyContinues marriageForms : Stage → Prop)
    (underAge : ¬ understands initial)
    (meaning : ∀ s, validBetrothal s → understands s)
    (subsequent : mature later ∧ jointlyContinues later)
    (formation : ∀ s, mature s → jointlyContinues s → marriageForms s) :
    ¬ validBetrothal initial ∧ marriageForms later := by
  exact ⟨fun pledge => underAge (meaning initial pledge), formation later subsequent.1 subsequent.2⟩

/-- IV.37. Leo’s argument concerns a change of order and the different conditions of an earlier and later permission. SCTA pl-l4d37c1-d1e118, pl-l4d37c1-d1e121, pl-l4d37c1-d1e128, pl-l4d37c1-d1e137, pl-l4d37c1-d1e143. -/
theorem the_same_person_can_have_permission_to_marry_in_a_lesser_order_and_lose_that_permission_on_advancement {Stage : Type}
    (earlier later : Stage)
    (minorWithoutVow major mayMarry : Stage → Prop)
    (minor : minorWithoutVow earlier)
    (promotion : major later)
    (earlyRule : ∀ s, minorWithoutVow s → mayMarry s)
    (laterRule : ∀ s, major s → ¬ mayMarry s) :
    (mayMarry earlier ∧ ¬ mayMarry later) ∧ earlier ≠ later := by
  have before := earlyRule earlier minor
  have afterRule := laterRule later promotion
  exact ⟨⟨before, afterRule⟩, fun same => afterRule (same ▸ before)⟩

/-- IV.37. The second statement by Nicholas excludes a permission which his first statement might appear to imply. SCTA pl-l4d37c2-d1e115, pl-l4d37c2-d1e121, pl-l4d37c2-d1e127, pl-l4d37c2-d1e134. -/
theorem nicholass_qualification_concerning_the_offender_does_not_create_an_exception_to_the_churchs_rule_against_lethal_punishment {Response : Type}
    (killing penance : Response)
    (churchAuthorizes spiritual : Response → Prop)
    (violence : ¬ spiritual killing)
    (discipline : ∀ r, churchAuthorizes r → spiritual r)
    (penitentialRule : churchAuthorizes penance) :
    (¬ churchAuthorizes killing ∧ churchAuthorizes penance) ∧ killing ≠ penance := by
  have refusal := a_rule_about_penance_for_killing_a_spouse_conveys_no_permission_to_kill_an_unfaithful_spouse killing churchAuthorizes spiritual violence discipline
  exact ⟨⟨refusal, penitentialRule⟩, fun same => refusal (same ▸ penitentialRule)⟩

/-- IV.38. The public and private cases differ in evidence and scandal as well as in the author’s description of their violation. SCTA pl-l4d38c2-d1e118, pl-l4d38c2-d1e121. -/
theorem the_secrecy_of_a_vow_can_affect_its_public_proof_while_leaving_the_breach_culpable {Case : Type}
    (hidden publicCase : Case)
    (vowViolated evidence scandal retainContract mustDissolve : Case → Prop)
    (privateBreach : vowViolated hidden)
    (privateEvidence : ¬ evidence hidden)
    (procedure : ∀ c, ¬ evidence c → retainContract c)
    (incompatibility : ∀ c, retainContract c → ¬ mustDissolve c)
    (publicBreach : vowViolated publicCase)
    (publicity : evidence publicCase)
    (publicRule : ∀ c, vowViolated c → evidence c → scandal c) :
    (vowViolated hidden ∧ ¬ mustDissolve hidden) ∧ scandal publicCase ∧ ¬ (∀ c, vowViolated c → mustDissolve c) := by
  have standing := procedure hidden privateEvidence
  have general := private_vow_breach_distinguishes_fault_from_dissolution hidden vowViolated retainContract mustDissolve privateBreach standing incompatibility
  exact ⟨⟨privateBreach, incompatibility hidden standing⟩, publicRule publicCase publicBreach publicity, general⟩

/-- IV.38. The first faith may denote the special vow itself or the baptismal faith dishonored in violating that vow. SCTA pl-l4d38c2-d1e125, pl-l4d38c2-d1e137. -/
theorem the_two_readings_of_first_faith_support_the_charge_of_breach_under_either_interpretation {Person : Type}
    (widow : Person)
    (specialFaithBroken baptismalFidelityOffended underCharge : Person → Prop)
    (readings : specialFaithBroken widow ∨ baptismalFidelityOffended widow)
    (first : ∀ p, specialFaithBroken p → underCharge p)
    (second : ∀ p, baptismalFidelityOffended p → underCharge p) :
    underCharge widow := by
  exact readings.elim (first widow) (second widow)

/-- IV.38. The a fortiori arguments compare the recipient of a pledge and the circumstances of those making it. SCTA pl-l4d38c2-d1e155, pl-l4d38c2-d1e164, pl-l4d38c2-d1e171. -/
theorem innocents_argument_from_a_promise_made_to_god_and_the_comparison_of_widows_with_unveiled_virgins_have_separate_premises {Case : Type}
    (unveiled matureWidow : Case)
    (pledgedToGod disciplinaryCase maturePublicProfession : Case → Prop)
    (promise : pledgedToGod unveiled)
    (greaterRecipient : ∀ c, pledgedToGod c → disciplinaryCase c)
    (publicProfession : maturePublicProfession matureWidow)
    (comparison : ∀ c, disciplinaryCase unveiled → maturePublicProfession c → disciplinaryCase c) :
    disciplinaryCase unveiled ∧ disciplinaryCase matureWidow := by
  have initial := greaterRecipient unveiled promise
  exact ⟨initial, comparison matureWidow initial publicProfession⟩

/-- IV.38. The author supplies the dative reference in the condition attributed to Innocent and appeals to the possibility of worthy penance. SCTA pl-l4d38c2-d1e181, pl-l4d38c2-d1e187, pl-l4d38c2-d1e193. -/
theorem the_requirement_of_desisting_from_an_illicit_union_does_not_require_the_other_partys_physical_death {Case : Type}
    (amended unreformed : Case)
    (withdraws otherAlive admissible : Case → Prop)
    (departure : withdraws amended)
    (life : otherAlive amended)
    (restoration : ∀ c, withdraws c → admissible c)
    (persistence : ¬ withdraws unreformed)
    (requirement : ∀ c, admissible c → withdraws c) :
    (admissible amended ∧ otherAlive amended) ∧ ¬ admissible unreformed ∧ ¬ (∀ c, admissible c → ¬ otherAlive c) := by
  have restored := forgoing_an_illicit_union_can_satisfy_the_interpreted_condition_without_the_other_partys_death amended withdraws otherAlive admissible departure life restoration
  exact ⟨restored, fun welcome => persistence (requirement unreformed welcome), fun literal => literal amended restored.1 restored.2⟩

/-- IV.38. Augustine gives a comparison by relative gravity as a subsidiary argument in the cited material. SCTA pl-l4d38c2-d1e196, pl-l4d38c2-d1e202. -/
theorem the_cited_ordering_of_faults_entails_the_comparisons_across_intervening_ranks {Fault : Type}
    (fornication adultery incest other : Fault)
    (graver : Fault → Fault → Prop)
    (first : graver adultery fornication)
    (second : graver incest adultery)
    (third : graver other incest)
    (ordering : ∀ x y z, graver x y → graver y z → graver x z) :
    graver incest fornication ∧ graver other adultery ∧ graver other fornication := by
  have two := ordering incest adultery fornication second first
  exact ⟨two, ordering other incest adultery third second, ordering other incest fornication third two⟩

/-- IV.38. Leo distinguishes the initial ignorance from the decision taken after the first spouse returns. SCTA pl-l4d38c3-d1e115, pl-l4d38c3-d1e118, pl-l4d38c3-d1e124. -/
theorem the_excuse_for_believing_a_captive_spouse_dead_and_the_charge_for_later_knowing_refusal_are_compatible {Case : Type}
    (initial afterReturn : Case)
    (priorBond secondValid honestMistake excused knows refuses blameworthy : Case → Prop)
    (marriage : priorBond initial)
    (exclusion : ∀ c, priorBond c → ¬ secondValid c)
    (ignorance : honestMistake initial)
    (excuse : ∀ c, honestMistake c → excused c)
    (returnKnown : knows afterReturn)
    (rejection : refuses afterReturn)
    (charge : ∀ c, knows c → refuses c → blameworthy c) :
    (¬ secondValid initial ∧ excused initial) ∧ blameworthy afterReturn := by
  have earlier := an_existing_legal_bond_and_an_innocent_mistake_can_coexist_in_a_putative_second_union initial priorBond secondValid honestMistake excused marriage exclusion ignorance excuse
  exact ⟨earlier, charge afterReturn returnKnown rejection⟩

/-- IV.38. Lombard distributes knowledge, fault, and the later limited excuse differently in the distant-country case. SCTA pl-l4d38c3-d1e128, pl-l4d38c3-d1e131, pl-l4d38c3-d1e134. -/
theorem the_courts_ignorance_and_the_partners_different_knowledge_do_not_make_the_second_union_valid {Person : Type}
    (husband newPartner : Person)
    (knowsFirstBond excusedInitially : Person → Prop)
    (priorBond secondValid compelledRespond limitedExcuse mayInitiate : Prop)
    (first : priorBond)
    (bar : priorBond → ¬ secondValid)
    (knowledge : knowsFirstBond husband)
    (ignorance : ¬ knowsFirstBond newPartner)
    (honest : ∀ p, ¬ knowsFirstBond p → excusedInitially p)
    (obedience : compelledRespond → limitedExcuse)
    (limited : limitedExcuse → ¬ mayInitiate) :
    ¬ secondValid ∧ (knowsFirstBond husband ∧ excusedInitially newPartner) ∧ (compelledRespond → ¬ mayInitiate) := by
  exact ⟨bar first, ⟨knowledge, honest newPartner ignorance⟩, fun compelled => limited (obedience compelled)⟩

/-- IV.38 c.1, SCTA pl-l4d38c1-d1e115. A properly made vow testifies to
a voluntary promise addressed to God about the things of God. -/
def IsProperVow {Undertaking Promise : Type}
    (attests : Undertaking → Promise → Prop)
    (voluntary toGod concerningGod : Promise → Prop) (v : Undertaking) : Prop :=
  ∃ p, attests v p ∧ voluntary p ∧ toGod p ∧ concerningGod p

/-- IV.38. Lombard’s definition is used with its proper normative qualification. Testimony is distinguished from any particular kind of witness. SCTA pl-l4d38c1-d1e115. -/
theorem a_proper_vow_attests_a_voluntary_promise_to_god_concerning_the_things_of_god {Undertaking Promise : Type}
    (v : Undertaking)
    (attests : Undertaking → Promise → Prop)
    (voluntary toGod concerningGod : Promise → Prop)
    (proper : IsProperVow attests voluntary toGod concerningGod v) :
    (∃ p, attests v p ∧ voluntary p ∧ toGod p ∧ concerningGod p) ∧ ¬ (∀ p, attests v p → ¬ toGod p) := by
  obtain ⟨p, testimony, freedom, recipient, subjectMatter⟩ := proper
  exact ⟨⟨p, testimony, freedom, recipient, subjectMatter⟩, fun excludesGod => excludesGod p testimony recipient⟩

/-- IV.38. Lombard identifies the baptismal renunciation as an example expressly included under common vows. SCTA pl-l4d38c2-d1e115. -/
theorem the_common_baptismal_renunciation_is_an_instance_of_a_vow {Undertaking : Type}
    (baptism : Undertaking)
    (common particular vow renounces : Undertaking → Prop)
    (baptismal : common baptism)
    (renunciation : renounces baptism)
    (inclusion : ∀ u, common u → vow u)
    (distinction : ∀ u, common u → ¬ particular u) :
    (vow baptism ∧ renounces baptism) ∧ ¬ (∀ u, vow u → particular u) := by
  have instanceOfVow := inclusion baptism baptismal
  exact ⟨⟨instanceOfVow, renunciation⟩, fun onlyParticular => distinction baptism baptismal (onlyParticular baptism instanceOfVow)⟩

/-- IV.38. The closing sentence qualifies the response owed to an undertaking called a vow. SCTA pl-l4d38c1-d1e115. -/
theorem the_foolish_vow_lombard_says_to_break_prevents_a_rule_of_performance_for_every_undertaking_called_a_vow {Undertaking : Type}
    (foolish : Undertaking)
    (calledVow oughtBreak oughtPerform : Undertaking → Prop)
    (usage : calledVow foolish)
    (correction : oughtBreak foolish)
    (incompatible : ∀ u, oughtBreak u → ¬ oughtPerform u) :
    (calledVow foolish ∧ ¬ oughtPerform foolish) ∧ ¬ (∀ u, calledVow u → oughtPerform u) := by
  have bar := incompatible foolish correction
  exact ⟨⟨usage, bar⟩, fun all => bar (all foolish usage)⟩

/-- IV.35. The argument addresses men objecting to the same punishment for adultery. Their claimed greater duty of setting an example counts against an exemption under the stated principle of proportional responsibility. SCTA pl-l4d35c2-d1e130. -/
theorem greater_responsibility_for_example_cannot_justify_a_lighter_penalty_for_the_same_adultery {Person : Type}
    (husband wife : Person)
    (exampleDuty penalty : Person → Nat)
    (adulterous : Person → Prop)
    (both : adulterous husband ∧ adulterous wife)
    (greaterDuty : exampleDuty wife < exampleDuty husband)
    (proportion : ∀ p q, adulterous p → adulterous q → exampleDuty p < exampleDuty q → penalty p < penalty q) :
    penalty wife < penalty husband ∧ ¬ (penalty husband < penalty wife) ∧ husband ≠ wife := by
  have heavier := proportion wife husband both.2 both.1 greaterDuty
  refine ⟨heavier, ?_, ?_⟩
  · omega
  · intro same
    subst husband
    exact (Nat.lt_irrefl _) greaterDuty

end Lombard
