import Scholasticism.Lombard.ConsentErrorAndNuptialGoodsArguments
namespace Lombard

/-- IV.32.1–2. The lack of a right to dispose of another’s claim defeats a unilateral pledge. SCTA pl-l4d32c1-d1e121, pl-l4d32c1-d1e133, pl-l4d32c2-d1e118, pl-l4d32c2-d1e137, pl-l4d32c2-d1e143, pl-l4d32c2-d1e158. -/
theorem one_spouse_cannot_by_a_unilateral_vow_dispose_of_a_claim_belonging_to_the_other {Pledge : Type}
    (privateVow : Pledge)
    (involvesOther otherAgrees authorized : Pledge → Prop)
    (shared : involvesOther privateVow)
    (noAssent : ¬ otherAgrees privateVow)
    (claims : ∀ v, authorized v → involvesOther v → otherAgrees v) :
    ¬ authorized privateVow := by
  intro authority
  exact noAssent (claims privateVow authority shared)

/-- IV.32.3. The distinct roles in the specified discipline exclude equating permission to request and to answer. SCTA pl-l4d32c3-d1e115, pl-l4d32c3-d1e118, pl-l4d32c3-d1e127, pl-l4d32c3-d1e134. -/
theorem a_restriction_on_requesting_does_not_by_itself_restrict_answering_a_request {Day : Type}
    (fast : Day)
    (mayAsk mayRespond : Day → Prop)
    (restricted : ¬ mayAsk fast)
    (response : mayRespond fast) :
    ¬ (∀ t, mayRespond t → mayAsk t) := by
  intro all
  exact restricted (all fast response)

/-- IV.33.2. Augustine distinguishes the habit of continence from its outward exercise under a particular historical office. SCTA pl-l4d33c1-d1e161, pl-l4d33c2-d1e112, pl-l4d33c2-d1e133. -/
theorem different_outward_states_can_exemplify_equal_readiness_for_continence {Person : Type}
    (abraham john : Person)
    (ready practicesCelibacy : Person → Prop)
    (patriarch : ready abraham)
    (apostle : ready john)
    (married : ¬ practicesCelibacy abraham)
    (virgin : practicesCelibacy john) :
    (ready abraham ∧ ready john ∧ practicesCelibacy john) ∧ ¬ (∀ p, ready p → practicesCelibacy p) := by
  exact ⟨⟨patriarch, apostle, virgin⟩, fun all => married (all abraham patriarch)⟩

/-- IV.33.4. Augustine’s case of a child who does not imitate the parents distinguishes personal guilt from the circumstances of birth. SCTA pl-l4d33c4-d1e183. -/
theorem the_wrongdoing_of_parents_does_not_by_itself_assign_the_same_fault_to_a_child {Person : Type}
    (child : Person)
    (irregularOrigin imitates bearsSameFault : Person → Prop)
    (origin : irregularOrigin child)
    (independence : ¬ imitates child)
    (personal : ∀ p, bearsSameFault p → imitates p) :
    irregularOrigin child ∧ ¬ bearsSameFault child := by
  exact ⟨origin, fun guilt => independence (personal child guilt)⟩

/-- IV.34.4. A person who becomes incapable after valid formation supplies distinct cases for the rules of contracting and dissolution. SCTA pl-l4d34c4-d1e115, pl-l4d34c4-d1e118, pl-l4d34c4-d1e124. -/
theorem a_condition_preventing_a_new_marriage_does_not_necessarily_dissolve_an_existing_one {Stage : Type}
    (afterward : Stage)
    (canContract capacity bound : Stage → Prop)
    (illness : ¬ capacity afterward)
    (needed : ∀ t, canContract t → capacity t)
    (earlierMarriage : bound afterward) :
    bound afterward ∧ ¬ canContract afterward := by
  exact ⟨earlierMarriage, fun newPact => illness (needed afterward newPact)⟩

/-- IV.34.5–6. A separation while the original bond subsists cannot by itself imply freedom to contract another marriage. SCTA pl-l4d34c5-d1e118, pl-l4d34c5-d1e124, pl-l4d34c5-d1e131, pl-l4d34c5-d1e140, pl-l4d34c5-d1e149. -/
theorem recognizing_an_injury_as_a_ground_for_bodily_separation_does_not_by_itself_grant_a_new_marriage {Case : Type}
    (separated : Case)
    (apart firstBond mayRemarry : Case → Prop)
    (division : apart separated)
    (bond : firstBond separated)
    (exclusive : ∀ c, firstBond c → ¬ mayRemarry c) :
    apart separated ∧ ¬ mayRemarry separated := by
  exact ⟨division, exclusive separated bond⟩

/-- IV.34. Rigorous wording and judicial review. SCTA pl-l4d34c3-d1e115, pl-l4d34c3-d1e121. -/
theorem a_requirement_of_ecclesial_judgment_differs_from_an_absolute_bar_to_reconciliation {Case : Type}
    (reviewed : Case)
    (mayReconcile hasJudgment : Case → Prop)
    (approved : mayReconcile reviewed)
    (judicial : ∀ c, mayReconcile c → hasJudgment c) :
    (∃ c, mayReconcile c ∧ hasJudgment c) ∧ ¬ (∀ c, ¬ mayReconcile c) := by
  exact ⟨⟨reviewed, approved, judicial reviewed approved⟩, fun universal => universal reviewed approved⟩

/-- IV.34. The cited ruling tests an unrestricted incapacity by contrary subsequent evidence. SCTA pl-l4d34c2-d1e127. -/
theorem a_later_consummated_union_conflicts_with_a_sworn_claim_of_universal_incapacity {Partner : Type}
    (later : Partner)
    (canUnite united : Partner → Prop)
    (event : united later)
    (actual : ∀ p, united p → canUnite p) :
    canUnite later ∧ ¬ (∀ p, ¬ canUnite p) := by
  have capacity := actual later event
  exact ⟨capacity, fun sworn => sworn later capacity⟩

/-- IV.32. The same reasoning is applied separately to the two directions of the apostolic command. SCTA pl-l4d32c1-d1e115, pl-l4d32c1-d1e121, pl-l4d32c1-d1e133, pl-l4d32c2-d1e143, pl-l4d32c2-d1e158. -/
theorem pauls_reciprocal_language_assigns_the_claim_to_each_spouse_and_prevents_either_from_disposing_of_it_alone {Person Pledge : Type}
    (husband wife : Person)
    (first second : Pledge)
    (involves assent : Person → Pledge → Prop)
    (authorized : Pledge → Prop)
    (herClaim : involves wife first)
    (hisClaim : involves husband second)
    (unagreedFirst : ¬ assent wife first)
    (unagreedSecond : ¬ assent husband second)
    (right : ∀ p v, authorized v → involves p v → assent p v) :
    ¬ authorized first ∧ ¬ authorized second := by
  constructor
  · exact one_spouse_cannot_by_a_unilateral_vow_dispose_of_a_claim_belonging_to_the_other first (involves wife) (assent wife) authorized herClaim unagreedFirst (right wife)
  · exact one_spouse_cannot_by_a_unilateral_vow_dispose_of_a_claim_belonging_to_the_other second (involves husband) (assent husband) authorized hisClaim unagreedSecond (right husband)

/-- IV.32. Augustine assesses the intention of a person freely foregoing a claim and responding from fidelity. SCTA pl-l4d32c1-d1e133, pl-l4d32c2-d1e118, pl-l4d32c2-d1e127. -/
theorem augustine_credits_continence_to_the_spouse_who_acts_for_the_others_sake_without_requesting_the_act {Person : Type}
    (responder : Person)
    (forgoesDemand respondsInFidelity actsForOwnPleasure creditedContinence : Person → Prop)
    (restraint : forgoesDemand responder)
    (response : respondsInFidelity responder)
    (intention : ∀ p, respondsInFidelity p → forgoesDemand p → ¬ actsForOwnPleasure p)
    (assessment : ∀ p, respondsInFidelity p → ¬ actsForOwnPleasure p → creditedContinence p) :
    creditedContinence responder ∧ (respondsInFidelity responder ∧ ¬ actsForOwnPleasure responder) := by
  have purpose := intention responder response restraint
  exact ⟨assessment responder response purpose, response, purpose⟩

/-- IV.32. Lombard distinguishes an interpretation of permission from its timing and gives a countercase involving a change of habit. SCTA pl-l4d32c2-d1e152, pl-l4d32c2-d1e161, pl-l4d32c2-d1e167. -/
theorem a_revocation_before_the_vow_and_an_attempted_recall_after_the_change_of_habit_fall_under_different_rules {Case : Type}
    (beforeVow afterHabit : Case)
    (withdrawnBeforeVow changedHabit mayRecall mayProceedUnderPermission : Case → Prop)
    (withdrawal : withdrawnBeforeVow beforeVow)
    (habit : changedHabit afterHabit)
    (earlyRule : ∀ c, withdrawnBeforeVow c → ¬ mayProceedUnderPermission c)
    (lateRule : ∀ c, changedHabit c → ¬ mayRecall c) :
    (withdrawnBeforeVow beforeVow ∧ ¬ mayProceedUnderPermission beforeVow) ∧ (changedHabit afterHabit ∧ ¬ mayRecall afterHabit) := by
  exact ⟨⟨withdrawal, earlyRule beforeVow withdrawal⟩, habit, lateRule afterHabit habit⟩

/-- IV.32. The argument from the bread of the Presence is set out separately from the author’s restriction to ministers exercising their office. SCTA pl-l4d32c3-d1e143, pl-l4d32c3-d1e152, pl-l4d32c3-d1e161, pl-l4d32c3-d1e164. -/
theorem jeromes_argument_from_showbread_requires_both_the_higher_sacred_use_and_the_scope_lombard_gives_the_rule {Person : Type}
    (minister : Person)
    (oldRestriction higherRestriction morallyFaultless : Person → Prop)
    (analogy : oldRestriction minister)
    (hierarchy : ∀ p, oldRestriction p → higherRestriction p)
    (lawful : morallyFaultless minister) :
    (higherRestriction minister ∧ morallyFaultless minister) ∧ ¬ (∀ p, higherRestriction p → ¬ morallyFaultless p) := by
  have liturgical := hierarchy minister analogy
  exact ⟨⟨liturgical, lawful⟩, fun blame => blame minister liturgical lawful⟩

/-- IV.32. The chapter extends the discussion of times from marital conduct to the celebration of weddings. SCTA pl-l4d32c3-d1e115, pl-l4d32c4-d1e115, pl-l4d32c4-d1e121. -/
theorem a_rule_about_times_for_weddings_has_a_different_object_from_the_rule_governing_an_existing_marriage {Day : Type}
    (lent : Day)
    (weddingPermitted mayRequest mayRespond : Day → Prop)
    (wedding : ¬ weddingPermitted lent)
    (request : ¬ mayRequest lent)
    (response : mayRespond lent) :
    (¬ weddingPermitted lent ∧ mayRespond lent) ∧ ¬ (∀ d, mayRespond d → mayRequest d) := by
  have different := a_restriction_on_requesting_does_not_by_itself_restrict_answering_a_request lent mayRequest mayRespond request response
  exact ⟨⟨wedding, response⟩, different⟩

/-- IV.33. Lombard distinguishes the early monogamous institution, the reproved motive of Lamech, and the dispensatory argument about a people preserving worship. SCTA pl-l4d33c1-d1e118, pl-l4d33c1-d1e130, pl-l4d33c1-d1e152, pl-l4d33c1-d1e161, pl-l4d33c1-d1e170, pl-l4d33c2-d1e151. -/
theorem lamech_and_the_patriarchs_can_share_an_outward_description_while_their_ends_and_dispensations_differ {Person : Type}
    (lamech patriarch : Person)
    (severalWives privatePleasure servesCommission reproved : Person → Prop)
    (first : severalWives lamech ∧ privatePleasure lamech)
    (second : severalWives patriarch ∧ servesCommission patriarch)
    (rebuke : ∀ p, privatePleasure p → reproved p)
    (permission : ∀ p, servesCommission p → ¬ reproved p) :
    (severalWives lamech ∧ reproved lamech) ∧ (severalWives patriarch ∧ ¬ reproved patriarch) ∧ ¬ (∀ p, severalWives p → reproved p) := by
  have approved := permission patriarch second.2
  exact ⟨⟨first.1, rebuke lamech first.2⟩, ⟨second.1, approved⟩, fun uniform => approved (uniform patriarch second.1)⟩

/-- IV.33. Ambrose’s chronological defense and Augustine’s three distinct criteria address different possible objections. SCTA pl-l4d33c1-d1e130, pl-l4d33c1-d1e143, pl-l4d33c1-d1e152, pl-l4d33c1-d1e170. -/
theorem a_later_prohibition_cannot_by_itself_show_that_abraham_transgressed_it_before_its_promulgation {Person : Type}
    (abraham : Person)
    (underLaterLaw violatesLaterLaw violatesNature violatesCustom : Person → Prop)
    (earlier : ¬ underLaterLaw abraham)
    (legalScope : ∀ p, violatesLaterLaw p → underLaterLaw p)
    (purpose : ¬ violatesNature abraham)
    (custom : ¬ violatesCustom abraham) :
    ¬ (violatesLaterLaw abraham ∨ violatesNature abraham ∨ violatesCustom abraham) := by
  intro objections
  rcases objections with law | nature | usage
  · exact earlier (legalScope abraham law)
  · exact purpose nature
  · exact custom usage

/-- IV.33. Augustine compares nourishment for an individual with the generative office for a community. SCTA pl-l4d33c1-d1e194. -/
theorem pleasure_accompanying_a_temperate_act_of_sustenance_need_not_be_its_intended_end {Act : Type}
    (nourishment maritalOffice : Act)
    (pleasurable orderedToDuty intemperate : Act → Prop)
    (food : pleasurable nourishment ∧ orderedToDuty nourishment)
    (office : pleasurable maritalOffice ∧ orderedToDuty maritalOffice)
    (temperance : ∀ a, orderedToDuty a → ¬ intemperate a) :
    (¬ intemperate nourishment ∧ ¬ intemperate maritalOffice) ∧ ¬ (∀ a, pleasurable a → intemperate a) := by
  have first := temperance nourishment food.2
  have second := temperance maritalOffice office.2
  exact ⟨⟨first, second⟩, fun uniform => second (uniform maritalOffice office.1)⟩

/-- IV.33. The comparison of John and Abraham is explained by the earlier distinction between the habit of continence and its exercise. SCTA pl-l4d33c1-d1e161, pl-l4d33c2-d1e112, pl-l4d33c2-d1e133. -/
theorem abrahams_marriage_and_johns_celibacy_can_coexist_with_equal_merit_of_readiness_in_augustines_comparison {Person : Type}
    (abraham john : Person)
    (ready celibate : Person → Prop)
    (sameReadiness : Person → Person → Prop)
    (meritOfReadiness : Person → Nat)
    (patriarch : ready abraham)
    (apostle : ready john)
    (married : ¬ celibate abraham)
    (virgin : celibate john)
    (comparison : sameReadiness abraham john)
    (equalHabit : ∀ x y, ready x → ready y → sameReadiness x y → meritOfReadiness x = meritOfReadiness y) :
    (meritOfReadiness abraham = meritOfReadiness john ∧ ¬ celibate abraham ∧ celibate john) ∧ ¬ (∀ x, ready x → celibate x) := by
  have habit := different_outward_states_can_exemplify_equal_readiness_for_continence abraham john ready celibate patriarch apostle married virgin
  exact ⟨⟨equalHabit abraham john habit.1.1 habit.1.2.1 comparison, married, habit.1.2.2⟩, habit.2⟩

/-- IV.33. Christ’s account of hardness of heart is used to distinguish limiting a greater wrong from granting a good. SCTA pl-l4d33c3-d1e115. -/
theorem the_mosaic_toleration_of_repudiation_in_the_reported_argument_does_not_amount_to_a_judgment_of_positive_rectitude {Act : Type}
    (repudiation : Act)
    (tolerated limitsGreaterWrong positivelyRight : Act → Prop)
    (mosaic : tolerated repudiation)
    (reason : limitsGreaterWrong repudiation)
    (assessment : ¬ positivelyRight repudiation) :
    (tolerated repudiation ∧ limitsGreaterWrong repudiation) ∧ ¬ (∀ a, tolerated a → positivelyRight a) := by
  exact ⟨⟨mosaic, reason⟩, fun approve => assessment (approve repudiation mosaic)⟩

/-- IV.33. The stated rule about royal wives is read according to its qualifying language about captivation of the heart. SCTA pl-l4d33c4-d1e115, pl-l4d33c4-d1e118, pl-l4d33c4-d1e124. -/
theorem augustines_distinction_between_several_and_excessive_numbers_preserves_the_distinct_judgments_on_david_and_solomon {King : Type}
    (david solomon : King)
    (several excessive transgresses : King → Prop)
    (first : several david ∧ ¬ excessive david)
    (second : several solomon ∧ excessive solomon)
    (reading : ∀ k, transgresses k ↔ excessive k) :
    (¬ transgresses david ∧ transgresses solomon) ∧ ¬ (∀ k, several k → transgresses k) := by
  have noFault : ¬ transgresses david := fun h => first.2 ((reading david).1 h)
  have excess := (reading solomon).2 second.2
  exact ⟨⟨noFault, excess⟩, fun count => noFault (count david first.1)⟩

/-- IV.33. Lombard reads the preceding statements about body and mind as referring to sinful corruption. SCTA pl-l4d33c4-d1e152, pl-l4d33c4-d1e155, pl-l4d33c4-d1e167, pl-l4d33c4-d1e173, pl-l4d33c4-d1e180. -/
theorem a_forced_bodily_violation_does_not_entail_personal_guilt_under_the_authorities_moral_reading_of_corruption {Person : Type}
    (victim : Person)
    (sufferedViolation inwardlyConsented personallyCulpable : Person → Prop)
    (suffered : sufferedViolation victim)
    (innocent : ¬ inwardlyConsented victim)
    (imputation : ∀ p, personallyCulpable p → inwardlyConsented p) :
    (sufferedViolation victim ∧ ¬ personallyCulpable victim) ∧ ¬ (∀ p, sufferedViolation p → personallyCulpable p) := by
  have free : ¬ personallyCulpable victim := fun guilt => innocent (imputation victim guilt)
  exact ⟨⟨suffered, free⟩, fun transfer => free (transfer victim suffered)⟩

/-- IV.33. Augustine distinguishes the created good, the conduct of a parent, and the subsequent conduct of the child. SCTA pl-l4d33c4-d1e183. -/
theorem a_good_created_child_and_a_good_end_do_not_justify_any_means_of_seeking_offspring {Act Person : Type}
    (course : Act)
    (child : Person)
    (aimsAtOffspring illicit : Act → Prop)
    (irregularOrigin imitates bearsSameFault goodCreation : Person → Prop)
    (endSought : aimsAtOffspring course)
    (means : illicit course)
    (creation : goodCreation child)
    (origin : irregularOrigin child)
    (independence : ¬ imitates child)
    (personal : ∀ p, bearsSameFault p → imitates p) :
    ¬ (∀ a, aimsAtOffspring a → ¬ illicit a) ∧ goodCreation child ∧ ¬ bearsSameFault child := by
  have parentage := the_wrongdoing_of_parents_does_not_by_itself_assign_the_same_fault_to_a_child child irregularOrigin imitates bearsSameFault origin independence personal
  exact ⟨fun approve => approve course endSought means, creation, parentage.2⟩

/-- IV.34. The qualified class differs from the full eligibility and complete ineligibility also enumerated in the text. SCTA pl-l4d34c1-d1e118, pl-l4d34c1-d1e121, pl-l4d34c1-d1e125, pl-l4d34c1-d1e128. -/
theorem the_middle_class_of_marital_impediments_requires_a_further_condition_to_select_between_remaining_and_separation {Union : Type}
    (retained separable : Union)
    (middle furtherGround mayRemain maySeparate : Union → Prop)
    (first : middle retained ∧ furtherGround retained)
    (second : middle separable ∧ ¬ furtherGround separable)
    (continuance : ∀ u, middle u → furtherGround u → mayRemain u)
    (division : ∀ u, middle u → ¬ furtherGround u → maySeparate u) :
    (middle retained ∧ mayRemain retained) ∧ (middle separable ∧ maySeparate separable) ∧ retained ≠ separable := by
  have apart : retained ≠ separable := fun same => second.2 (same ▸ first.2)
  exact ⟨⟨first.1, continuance retained first.1 first.2⟩, ⟨second.1, division separable second.1 second.2⟩, apart⟩

/-- IV.34. Gregory’s witnesses and the separate canon on conflicting accounts are distinguished as procedures. SCTA pl-l4d34c2-d1e115, pl-l4d34c2-d1e121, pl-l4d34c2-d1e127, pl-l4d34c2-d1e137, pl-l4d34c2-d1e143. -/
theorem the_historical_rules_for_concordant_and_disputed_testimony_do_not_give_the_same_ground_of_judgment {Case : Type}
    (concordant disputed : Case)
    (agreedSwornAccount denialAndAffirmation useJointOath useConflictingRule : Case → Prop)
    (oath : agreedSwornAccount concordant)
    (dispute : denialAndAffirmation disputed)
    (first : ∀ c, agreedSwornAccount c → useJointOath c)
    (second : ∀ c, denialAndAffirmation c → useConflictingRule c)
    (contrary : ∀ c, denialAndAffirmation c → ¬ agreedSwornAccount c) :
    (useJointOath concordant ∧ useConflictingRule disputed) ∧ concordant ≠ disputed := by
  have difference : concordant ≠ disputed := fun same => contrary disputed dispute (same ▸ oath)
  exact ⟨⟨first concordant oath, second disputed dispute⟩, difference⟩

/-- IV.34. The cited decision includes reconsideration on later evidence against an asserted universal incapacity. SCTA pl-l4d34c2-d1e127. -/
theorem a_later_act_may_undermine_the_basis_of_an_earlier_judgment_without_showing_that_every_failed_union_was_fraudulent {Partner : Type}
    (later : Partner)
    (canUnite united : Partner → Prop)
    (originalGroundStanding : Prop)
    (event : united later)
    (actual : ∀ p, united p → canUnite p)
    (ground : originalGroundStanding → ∀ p, ¬ canUnite p) :
    canUnite later ∧ ¬ originalGroundStanding := by
  have contrary := a_later_consummated_union_conflicts_with_a_sworn_claim_of_universal_incapacity later canUnite united event actual
  exact ⟨contrary.1, fun standing => contrary.2 (ground standing)⟩

/-- IV.34. Lombard uses Gregory to supply the omitted temporal condition and distinguishes the sanction on the offending relatives. SCTA pl-l4d34c5-d1e118, pl-l4d34c5-d1e124, pl-l4d34c5-d1e131, pl-l4d34c5-d1e140, pl-l4d34c5-d1e149. -/
theorem the_innocent_spouses_permission_under_zacharys_rule_is_restricted_to_a_time_after_the_first_spouses_death {Case : Type}
    (during after : Case)
    (firstAlive innocent mayRemarry : Case → Prop)
    (life : firstAlive during)
    (innocence : innocent during ∧ innocent after)
    (death : ¬ firstAlive after)
    (bond : ∀ c, firstAlive c → ¬ mayRemarry c)
    (permission : ∀ c, innocent c → ¬ firstAlive c → mayRemarry c) :
    (innocent during ∧ ¬ mayRemarry during) ∧ (innocent after ∧ mayRemarry after) := by
  exact ⟨⟨innocence.1, bond during life⟩, innocence.2, permission after innocence.2 death⟩

/-- IV.34. The author extends the rule on later incapacity to the obligation of mutual assistance. SCTA pl-l4d34c4-d1e118, pl-l4d34c4-d1e124, pl-l4d34c6-d1e115, pl-l4d34c6-d1e118. -/
theorem later_illness_can_ground_a_duty_of_assistance_while_leaving_the_existing_bond_in_place {Stage : Type}
    (afterward : Stage)
    (canContract capacity bound needsAid owesAid : Stage → Prop)
    (incapacity : ¬ capacity afterward)
    (condition : ∀ t, canContract t → capacity t)
    (original : bound afterward)
    (need : needsAid afterward)
    (fidelity : ∀ t, bound t → needsAid t → owesAid t) :
    (bound afterward ∧ ¬ canContract afterward) ∧ owesAid afterward := by
  have persistence := a_condition_preventing_a_new_marriage_does_not_necessarily_dissolve_an_existing_one afterward canContract capacity bound incapacity condition original
  exact ⟨persistence, fidelity afterward persistence.1 need⟩

/-- IV.33. Lombard distinguishes scriptural naming from a uniform status for all women named as wives. Genesis calls Bilhah a wife in the account of her union with Jacob and the concubine of his father in the account of Reuben. Lombard singles out Rachel and Leah as wives. SCTA pl-l4d33c2-d1e148. -/
theorem the_two_scriptural_titles_for_bilhah_do_not_make_every_woman_called_a_wife_a_concubine {Person : Type}
    (bilhah rachel leah : Person)
    (calledWife calledConcubine wifeInProperSense : Person → Prop)
    (overlap : calledWife bilhah ∧ calledConcubine bilhah)
    (sisters : (calledWife rachel ∧ wifeInProperSense rachel ∧ ¬ calledConcubine rachel) ∧ (calledWife leah ∧ wifeInProperSense leah ∧ ¬ calledConcubine leah))
    (two : rachel ≠ leah) :
    (∃ p, calledWife p ∧ calledConcubine p) ∧ (∃ p q, wifeInProperSense p ∧ wifeInProperSense q ∧ p ≠ q) ∧ ¬ (∀ p, calledWife p → calledConcubine p) ∧ ¬ (∀ p, calledWife p → ¬ calledConcubine p) := by
  exact ⟨⟨bilhah, overlap⟩, ⟨rachel, leah, sisters.1.2.1, sisters.2.2.1, two⟩, fun all => sisters.1.2.2 (all rachel sisters.1.1), fun exclusive => exclusive bilhah overlap.1 overlap.2⟩

/-- IV.33. Lombard answers the objection against fidelity by the identity of the partners under the earlier dispensation. Restricting every union to those within that bond is compatible with there being more than one such woman. SCTA pl-l4d33c2-d1e151. -/
theorem a_plurality_of_permitted_partners_does_not_entail_an_act_with_someone_outside_the_bond_under_that_dispensation {Person : Type}
    (first second : Person)
    (partner withinBond : Person → Prop)
    (faithful : Prop)
    (plural : partner first ∧ partner second ∧ first ≠ second)
    (restricted : ∀ x, partner x → withinBond x)
    (fidelity : (∀ x, partner x → withinBond x) → faithful) :
    (faithful ∧ ¬ (∃ p, partner p ∧ ¬ withinBond p)) ∧ (∃ x y, withinBond x ∧ withinBond y ∧ x ≠ y) ∧ ¬ (faithful → ∀ x y, partner x → partner y → x = y) := by
  refine ⟨⟨fidelity restricted, fun ⟨x, p, outside⟩ => outside (restricted x p)⟩, ⟨first, second, restricted first plural.1, restricted second plural.2.1, plural.2.2⟩, ?_⟩
  intro singleton
  exact plural.2.2 (singleton (fidelity restricted) first second plural.1 plural.2.1)

/-- IV.33. Augustine compares two instances where delight accompanies an act directed to another good. Appreciation of praise does not identify the apostolic end any more than marital pleasure identifies the patriarchal end. SCTA pl-l4d33c1-d1e152. -/
theorem the_apostles_delight_in_a_favorable_hearing_and_the_patriarchs_delight_in_marriage_do_not_identify_the_end_of_either_act {Act Good : Type}
    (preaching marriage : Act)
    (praise truth pleasure offspring : Good)
    (enjoys seeks : Act → Good → Prop)
    (apostle : enjoys preaching praise ∧ seeks preaching truth ∧ ¬ seeks preaching praise)
    (patriarch : enjoys marriage pleasure ∧ seeks marriage offspring ∧ ¬ seeks marriage pleasure) :
    (praise ≠ truth ∧ pleasure ≠ offspring) ∧ (∃ act g h, enjoys act g ∧ seeks act h ∧ ¬ seeks act g) ∧ ¬ (∀ act g, enjoys act g → seeks act g) := by
  have first : praise ≠ truth := fun same => apostle.2.2 (same.symm ▸ apostle.2.1)
  have second : pleasure ≠ offspring := fun same => patriarch.2.2 (same.symm ▸ patriarch.2.1)
  exact ⟨⟨first, second⟩, ⟨marriage, pleasure, offspring, patriarch.1, patriarch.2.1, patriarch.2.2⟩, fun uniform => apostle.2.2 (uniform preaching praise apostle.1)⟩

/-- IV.33. The earlier reason for propagation depended on succession in a worshipping people and in its ministry. Lombard contrasts this historical ground with later selection for life and knowledge, and distinguishes a qualification for office from a rule ensuring appointment. SCTA pl-l4d33c1-d1e130, pl-l4d33c4-d1e134, pl-l4d33c4-d1e146. -/
theorem the_historical_ground_for_propagation_can_cease_while_life_and_learning_remain_relevant_to_choosing_a_minister {Age Person : Type}
    (early later : Age)
    (candidate : Person)
    (propagation ground : Age → Prop)
    (family life learning mayBeConsidered : Person → Prop)
    (earlyDuty : propagation early)
    (changed : ¬ propagation later)
    (reason : ∀ a, ground a → propagation a)
    (merit : life candidate ∧ learning candidate)
    (outside : ¬ family candidate)
    (laterCriterion : ∀ p, life p → learning p → mayBeConsidered p) :
    (propagation early ∧ ¬ ground later) ∧ (mayBeConsidered candidate ∧ ¬ family candidate) ∧ ¬ (∀ p, mayBeConsidered p → family p) := by
  have history := the_patriarchal_justification_depends_on_its_historical_ground early later propagation ground earlyDuty changed reason
  have eligible := laterCriterion candidate merit.1 merit.2
  exact ⟨history, ⟨eligible, outside⟩, fun lineage => outside (lineage candidate eligible)⟩

end Lombard
