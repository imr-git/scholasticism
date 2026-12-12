import Scholasticism.Lombard.MaritalOfficeAndPresentConsentArguments
namespace Lombard

/-- IV.29.1. The temporal separation of coerced and subsequent free agreement avoids attributing consent retroactively. SCTA pl-l4d29c1-d1e115, pl-l4d29c1-d1e124, pl-l4d29c1-d1e131. -/
theorem evidence_of_later_free_agreement_cannot_supply_freedom_to_an_earlier_compelled_act {Stage : Type}
    (forced later : Stage)
    (coerced free assent effective : Stage → Prop)
    (compulsion : coerced forced)
    (incompatible : ∀ t, coerced t → ¬ free t)
    (required : ∀ t, effective t → free t)
    (laterFreedom : free later)
    (laterConsent : assent later)
    (formation : ∀ t, free t → assent t → effective t) :
    ¬ effective forced ∧ effective later := by
  exact ⟨fun h => incompatible forced compulsion (required forced h), formation later laterFreedom laterConsent⟩

/-- IV.30.1. A mistake about fortune can coexist with consent directed to the actual person. SCTA pl-l4d30c1-d1e118, pl-l4d30c1-d1e134, pl-l4d30c1-d1e165. -/
theorem correct_identification_of_a_person_does_not_require_accuracy_about_all_that_persons_attributes {Person : Type}
    (spouse : Person)
    (intended consented thoughtRich rich : Person → Prop)
    (object : intended spouse)
    (directed : ∀ p, intended p → consented p)
    (belief : thoughtRich spouse)
    (poor : ¬ rich spouse) :
    consented spouse ∧ ¬ (∀ p, consented p → thoughtRich p → rich p) := by
  have assent := directed spouse object
  exact ⟨assent, fun all => poor (all spouse assent belief)⟩

/-- IV.30.2. Lombard assigns offspring, faith, and sacrament to the Marian marriage while preserving virginity. SCTA pl-l4d30c2-d1e149, pl-l4d30c2-d1e152, pl-l4d30c2-d1e161, pl-l4d30c2-d1e167. -/
theorem the_three_marital_goods_can_be_present_without_bodily_union_in_the_marian_case {Union : Type}
    (holyFamily : Union)
    (offspring fidelity bond bodily : Union → Prop)
    (child : offspring holyFamily)
    (faith : fidelity holyFamily)
    (indissoluble : bond holyFamily)
    (continence : ¬ bodily holyFamily) :
    ¬ (∀ x, offspring x → fidelity x → bond x → bodily x) := by
  intro requirement
  exact continence (requirement holyFamily child faith indissoluble)

/-- IV.30.3–4. The presence of a lower motive does not eliminate the effect of a present marital pact. SCTA pl-l4d30c3-d1e118, pl-l4d30c3-d1e131, pl-l4d30c3-d1e136, pl-l4d30c3-d1e146, pl-l4d30c4-d1e112. -/
theorem a_less_honorable_motive_does_not_defeat_a_marriage_formed_by_present_mutual_consent {Pact : Type}
    (union : Pact)
    (present married lowerMotive : Pact → Prop)
    (agreement : present union)
    (endOfParty : lowerMotive union)
    (efficientCause : ∀ x, present x → married x) :
    married union ∧ ¬ (∀ x, lowerMotive x → ¬ married x) := by
  have formed := efficientCause union agreement
  exact ⟨formed, fun all => all union endOfParty formed⟩

/-- IV.31.1–2. Lombard differentiates having children from the intended end constituting the good of offspring. SCTA pl-l4d31c1-d1e121, pl-l4d31c2-d1e149, pl-l4d31c2-d1e157, pl-l4d31c2-d1e164. -/
theorem offspring_as_a_fact_does_not_entail_the_good_of_intending_its_religious_upbringing {Union : Type}
    (heirs : Union)
    (hasChildren desiresFormation goodOfOffspring : Union → Prop)
    (children : hasChildren heirs)
    (merelyTemporal : ¬ desiresFormation heirs)
    (endRule : ∀ u, goodOfOffspring u → desiresFormation u) :
    hasChildren heirs ∧ ¬ goodOfOffspring heirs := by
  exact ⟨children, fun good => merelyTemporal (endRule heirs good)⟩

/-- IV.31.5–8. The presence of an inclination held to be a penalty of sin is distinguished from a culpable purpose in a particular act. SCTA pl-l4d31c5-d1e115, pl-l4d31c5-d1e118, pl-l4d31c7-d1e121, pl-l4d31c7-d1e158, pl-l4d31c8-d1e115, pl-l4d31c8-d1e118. -/
theorem a_disordered_inclination_is_not_in_every_case_a_culpable_choice_of_its_object {Act : Type}
    (faithfulAct : Act)
    (inclination rightEnd culpable : Act → Prop)
    (appetite : inclination faithfulAct)
    (purpose : rightEnd faithfulAct)
    (innocence : ∀ a, rightEnd a → ¬ culpable a) :
    inclination faithfulAct ∧ ¬ (∀ a, inclination a → culpable a) := by
  exact ⟨appetite, fun all => innocence faithfulAct purpose (all faithfulAct appetite)⟩

/-- IV.31. The description of infidelity presupposes a spouse. SCTA pl-l4d31c2-d1e149, pl-l4d31c2-d1e152, pl-l4d31c2-d1e167. -/
theorem the_fault_of_adultery_can_itself_presuppose_the_continuing_marriage {Person : Type}
    (spouse : Person)
    (commitsAdultery married faithfulToSpouse : Person → Prop)
    (offense : commitsAdultery spouse)
    (presupposition : ∀ p, commitsAdultery p → married p)
    (infidelity : ∀ p, commitsAdultery p → ¬ faithfulToSpouse p) :
    (∃ p, married p ∧ ¬ faithfulToSpouse p) ∧ ¬ (∀ p, married p → faithfulToSpouse p) := by
  have marriage := presupposition spouse offense
  have breach := infidelity spouse offense
  exact ⟨⟨spouse, marriage, breach⟩, fun rule => breach (rule spouse marriage)⟩

/-- IV.31. A text attributed to Augustine opposes seminal transmission by considering a case that does not reach birth. SCTA pl-l4d31c4-d1e130. -/
theorem the_objection_to_seminal_transmission_depends_on_what_becomes_of_an_unborn_soul {Case : Type}
    (unfruitful : Case)
    (reachesBirth soulTransmitted soulPerishes : Case → Prop)
    (noBirth : ¬ reachesBirth unfruitful)
    (dilemma : ∀ c, soulTransmitted c → ¬ reachesBirth c → soulPerishes c)
    (rejectsLoss : ¬ soulPerishes unfruitful) :
    ¬ soulTransmitted unfruitful ∧ ¬ (∀ c, soulTransmitted c) := by
  have excluded : ¬ soulTransmitted unfruitful := fun h => rejectsLoss (dilemma unfruitful h noBirth)
  exact ⟨excluded, fun rule => excluded (rule unfruitful)⟩

/-- IV.29. The citation presumes a daughter’s agreement in the absence of manifest dissent. SCTA pl-l4d29c1-d1e131, pl-l4d29c1-d1e137, pl-l4d29c1-d1e143. -/
theorem a_rebuttable_presumption_of_consent_does_not_supply_the_partys_inward_assent {Person : Type}
    (daughter : Person)
    (objectsOpenly presumedAgrees inwardlyAgrees : Person → Prop)
    (silence : ¬ objectsOpenly daughter)
    (presumption : ∀ p, ¬ objectsOpenly p → presumedAgrees p)
    (possibleReluctance : ¬ inwardlyAgrees daughter) :
    presumedAgrees daughter ∧ ¬ (∀ p, presumedAgrees p → inwardlyAgrees p) := by
  have pres := presumption daughter silence
  exact ⟨pres, fun rule => possibleReluctance (rule daughter pres)⟩

/-- IV.31. Lombard draws a historical forensic conclusion from the authorities he cites about formation and animation. SCTA pl-l4d31c4-d1e118, pl-l4d31c4-d1e130, pl-l4d31c4-d1e140, pl-l4d31c4-d1e149. -/
theorem the_cited_qualification_of_homicide_depends_on_the_distinction_drawn_by_the_authorities {Case : Type}
    (earlier later : Case)
    (formed animated classifiedHomicide : Case → Prop)
    (notFormed : ¬ formed earlier)
    (laterConditions : formed later ∧ animated later)
    (criterion : ∀ c, classifiedHomicide c ↔ formed c ∧ animated c) :
    ¬ classifiedHomicide earlier ∧ classifiedHomicide later ∧ earlier ≠ later := by
  have first : ¬ classifiedHomicide earlier := fun h => notFormed ((criterion earlier).1 h).1
  have second := (criterion later).2 laterConditions
  exact ⟨first, second, fun eq => first (eq.symm ▸ second)⟩

/-- IV.29. Urban differentiates the obligation undertaken by the king from the continuing refusal of the intended bride. SCTA pl-l4d29c1-d1e115, pl-l4d29c1-d1e118, pl-l4d29c1-d1e124. -/
theorem a_kings_sworn_promise_of_his_nieces_hand_cannot_supply_the_nieces_own_free_consent {Person : Type}
    (king niece : Person)
    (promised consents : Person → Prop)
    (marriageForms : Prop)
    (royalPromise : promised king)
    (refusal : ¬ consents niece)
    (personal : marriageForms → consents niece) :
    (promised king ∧ ¬ marriageForms) ∧ ¬ (promised king → consents niece) := by
  have invalid : ¬ marriageForms := fun proposed => refusal (personal proposed)
  exact ⟨⟨royalPromise, invalid⟩, fun transfer => refusal (transfer royalPromise)⟩

/-- IV.29. The reported inquiry into the first betrothal is distinct from a subsequent marriage freely chosen by the daughter. SCTA pl-l4d29c1-d1e124, pl-l4d29c1-d1e131. -/
theorem the_legates_evidence_and_the_womans_later_choice_answer_different_questions_in_urbans_second_case {Case : Type}
    (earlier later : Case)
    (coerced free assent binding : Case → Prop)
    (investigated noFurtherObjection firstReportEstablished mayMarryAnother : Prop)
    (constraint : coerced earlier)
    (opposed : ∀ x, coerced x → ¬ free x)
    (necessary : ∀ x, binding x → free x)
    (voluntary : free later)
    (newAssent : assent later)
    (forms : ∀ x, free x → assent x → binding x)
    (finding : investigated → noFurtherObjection → firstReportEstablished)
    (release : firstReportEstablished → mayMarryAnother) :
    (¬ binding earlier ∧ binding later) ∧ (investigated → noFurtherObjection → mayMarryAnother) := by
  have stages := evidence_of_later_free_agreement_cannot_supply_freedom_to_an_earlier_compelled_act earlier later coerced free assent binding constraint opposed necessary voluntary newAssent forms
  exact ⟨stages, fun inquiry cleared => release (finding inquiry cleared)⟩

/-- IV.30. The substitution objection is answered by distinguishing the person and the time of consent. SCTA pl-l4d30c1-d1e137, pl-l4d30c1-d1e140, pl-l4d30c1-d1e144. -/
theorem jacobs_later_agreement_to_leah_does_not_make_her_the_object_of_his_earlier_consent_to_rachel {Person : Type}
    (rachel leah : Person)
    (firstConsent laterConsent thenMarried : Person → Prop)
    (choice : firstConsent rachel)
    (uniqueness : ∀ p, firstConsent p → p = rachel)
    (distinctPersons : leah ≠ rachel)
    (subsequent : laterConsent leah)
    (formation : ∀ p, laterConsent p → thenMarried p) :
    (firstConsent rachel ∧ ¬ firstConsent leah) ∧ thenMarried leah := by
  have objects := consent_to_one_person_does_not_reach_a_substitute rachel leah firstConsent choice uniqueness distinctPersons
  exact ⟨objects, formation leah subsequent⟩

/-- IV.30. The analogies distinguish the intentional object from the material presence of a different person or teaching. SCTA pl-l4d30c1-d1e137, pl-l4d30c1-d1e162. -/
theorem assenting_to_the_catholic_faith_claimed_by_an_impostor_does_not_amount_to_assent_to_the_impostors_other_beliefs {Faith : Type}
    (professed actual : Faith)
    (objectOfAssent : Faith → Prop)
    (intention : objectOfAssent professed)
    (scope : ∀ f, objectOfAssent f → f = professed)
    (deception : actual ≠ professed) :
    objectOfAssent professed ∧ ¬ objectOfAssent actual := by
  exact consent_to_one_person_does_not_reach_a_substitute professed actual objectOfAssent intention scope deception

/-- IV.30. Lombard reasons separately about the object of consent and the culpability of an honestly mistaken participant. SCTA pl-l4d30c1-d1e144, pl-l4d30c1-d1e153. -/
theorem excuse_for_an_act_done_in_good_faith_does_not_depend_on_consent_to_the_person_actually_substituted {Person : Type}
    (participant : Person)
    (believesMarital ignorant deliberateWrong excused : Person → Prop)
    (intention : believesMarital participant)
    (mistake : ignorant participant)
    (imputation : ∀ x, believesMarital x → ignorant x → ¬ deliberateWrong x)
    (excuse : ∀ x, ignorant x → ¬ deliberateWrong x → excused x) :
    ¬ deliberateWrong participant ∧ excused participant := by
  have innocent := imputation participant intention mistake
  exact ⟨innocent, excuse participant mistake innocent⟩

/-- IV.30. Lombard distinguishes willingness to obey a possible divine instruction from actually desiring intercourse. SCTA pl-l4d30c2-d1e118, pl-l4d30c2-d1e121, pl-l4d30c2-d1e137. -/
theorem the_conditional_marian_disposition_to_obey_a_divine_command_can_coexist_with_a_present_purpose_of_virginity {Person : Type}
    (mary : Person)
    (willsVirginity acceptsDivineDisposition desiresIntercourse : Person → Prop)
    (divineInstruction complies : Person → Prop)
    (purpose : willsVirginity mary)
    (submission : acceptsDivineDisposition mary)
    (fidelity : ∀ p, acceptsDivineDisposition p → divineInstruction p → complies p)
    (independence : ¬ desiresIntercourse mary) :
    (willsVirginity mary ∧ (divineInstruction mary → complies mary)) ∧ ¬ (∀ p, acceptsDivineDisposition p → desiresIntercourse p) := by
  exact ⟨⟨purpose, fidelity mary submission⟩, fun desire => independence (desire mary submission)⟩

/-- IV.30. Lombard reuses the earlier distinction of full signification to reconcile Ambrose with the true and holy Marian marriage. SCTA pl-l4d30c2-d1e131, pl-l4d30c2-d1e167. -/
theorem ambroses_bodily_perfection_of_marriage_can_be_read_as_perfection_of_its_signification {Union : Type}
    (marian : Union)
    (married charity bodily fullFigure holy : Union → Prop)
    (marriage : married marian)
    (spiritual : charity marian)
    (virginity : ¬ bodily marian)
    (requirement : ∀ u, fullFigure u → bodily u)
    (holiness : holy marian) :
    (married marian ∧ holy marian ∧ ¬ fullFigure marian) ∧ ¬ (∀ u, married u → fullFigure u) := by
  have earlier := a_true_marriage_can_signify_the_union_of_charity_without_the_full_double_figure marian married charity bodily fullFigure marriage spiritual virginity requirement
  exact ⟨⟨earlier.1.1, holiness, fun figure => virginity (requirement marian figure)⟩, earlier.2⟩

/-- IV.30. Lombard distinguishes the parties’ intention, the efficient cause of the union, and the goodness of the sacrament. SCTA pl-l4d30c3-d1e118, pl-l4d30c3-d1e131, pl-l4d30c3-d1e136, pl-l4d30c3-d1e146, pl-l4d30c4-d1e112. -/
theorem lower_motives_in_a_party_do_not_contaminate_the_sacrament_from_which_the_marriage_is_called_good {Pact : Type}
    (union : Pact)
    (present married lowerMotive sacrament sacredSign good : Pact → Prop)
    (consent : present union)
    (motive : lowerMotive union)
    (formation : ∀ p, present p → married p)
    (classification : ∀ p, married p → sacrament p)
    (character : ∀ p, sacrament p → sacredSign p)
    (worthy : ∀ p, sacredSign p → good p) :
    (lowerMotive union ∧ married union ∧ good union) ∧ ¬ (∀ p, lowerMotive p → ¬ good p) := by
  have formed := a_less_honorable_motive_does_not_defeat_a_marriage_formed_by_present_mutual_consent union present married lowerMotive consent motive formation
  have valued := the_goodness_of_marriage_also_follows_from_its_admitted_status_as_a_sacred_sign union sacrament sacredSign good (classification union formed.1) character worthy
  exact ⟨⟨motive, formed.1, valued.1⟩, fun transfer => transfer union motive valued.1⟩

/-- IV.31. Augustine argues counterfactually from non-repetition at return and then compares the continuing marital bond. SCTA pl-l4d31c2-d1e121, pl-l4d31c2-d1e131. -/
theorem the_nonrenewal_of_baptism_on_return_supports_augustines_analogy_for_a_bond_that_persists_during_separation {Person Union : Type}
    (apostate : Person)
    (pair : Union)
    (lostBaptism mustRenew : Person → Prop)
    (apart livingMarriage endures : Union → Prop)
    (absence : ¬ mustRenew apostate)
    (restoration : ∀ p, lostBaptism p → mustRenew p)
    (separation : apart pair)
    (life : livingMarriage pair)
    (maritalRule : ∀ u, livingMarriage u → endures u) :
    ¬ lostBaptism apostate ∧ (∃ u, apart u ∧ endures u) := by
  have baptism : ¬ lostBaptism apostate := fun loss => absence (restoration apostate loss)
  exact ⟨baptism, bodily_separation_need_not_terminate_the_bond pair apart livingMarriage endures separation life maritalRule⟩

/-- IV.31. The third good and the concrete marriage can be distinguished while signifying the same inseparable spiritual union. SCTA pl-l4d31c2-d1e143. -/
theorem the_good_called_sacrament_can_share_the_marriages_signified_reality_without_being_identical_to_the_entire_marriage {Sign Reality : Type}
    (marriage itsBond : Sign)
    (churchUnion : Reality)
    (signifies : Sign → Reality)
    (isWholeMarriage : Sign → Prop)
    (whole : isWholeMarriage marriage)
    (particular : ¬ isWholeMarriage itsBond)
    (wholeSign : signifies marriage = churchUnion)
    (bondSign : signifies itsBond = churchUnion) :
    marriage ≠ itsBond ∧ signifies marriage = signifies itsBond := by
  exact ⟨fun same => particular (same ▸ whole), wholeSign.trans bondSign.symm⟩

/-- IV.31. The text explicitly distinguishes separation in residence from sacramental dissolution for eligible spouses. SCTA pl-l4d31c2-d1e112, pl-l4d31c2-d1e115, pl-l4d31c2-d1e118, pl-l4d31c2-d1e121, pl-l4d31c2-d1e137, pl-l4d31c2-d1e167. -/
theorem two_authorized_grounds_of_bodily_separation_do_not_give_a_general_ground_to_remarry_while_the_spouses_live {Union : Type}
    (pair : Union)
    (adulteryCause jointReligiousCause mayLiveApart lawfulLivingMarriage bond mayTakeAnother : Union → Prop)
    (ground : adulteryCause pair ∨ jointReligiousCause pair)
    (first : ∀ u, adulteryCause u → mayLiveApart u)
    (second : ∀ u, jointReligiousCause u → mayLiveApart u)
    (qualified : lawfulLivingMarriage pair)
    (continuity : ∀ u, lawfulLivingMarriage u → bond u)
    (excludes : ∀ u, bond u → ¬ mayTakeAnother u) :
    (mayLiveApart pair ∧ bond pair) ∧ ¬ mayTakeAnother pair := by
  have apart : mayLiveApart pair := ground.elim (first pair) (second pair)
  have existing := continuity pair qualified
  exact ⟨⟨apart, existing⟩, excludes pair existing⟩

/-- IV.31. Augustine distinguishes a particular end for marrying, lasting fidelity, and the partners’ attitude to offspring. SCTA pl-l4d31c2-d1e170, pl-l4d31c2-d1e179. -/
theorem not_marrying_for_the_purpose_of_children_differs_from_the_joint_exclusion_of_children_in_the_quoted_test {Union : Type}
    (caseInView : Union)
    (seeksChildren openToChildren lifelongFidelity qualifies : Union → Prop)
    (motive : ¬ seeksChildren caseInView)
    (acceptance : openToChildren caseInView)
    (constancy : lifelongFidelity caseInView)
    (quotedRule : ∀ u, openToChildren u → lifelongFidelity u → qualifies u) :
    (qualifies caseInView ∧ ¬ seeksChildren caseInView) ∧ ¬ (∀ u, ¬ seeksChildren u → ¬ openToChildren u) := by
  have recognition := quotedRule caseInView acceptance constancy
  exact ⟨⟨recognition, motive⟩, fun opposed => opposed caseInView motive acceptance⟩

/-- IV.31. Lombard contrasts a blameless use with a venial exercise attributed to incontinence and also quotes warnings about excess. SCTA pl-l4d31c5-d1e115, pl-l4d31c5-d1e118, pl-l4d31c5-d1e127, pl-l4d31c5-d1e134, pl-l4d31c5-d1e143, pl-l4d31c5-d1e152. -/
theorem the_two_augustinian_judgments_about_marital_acts_differ_with_the_end_even_where_fidelity_is_preserved {Act : Type}
    (firstAct secondAct : Act)
    (faithful seeksOffspring forIncontinence blameless venial : Act → Prop)
    (first : faithful firstAct ∧ seeksOffspring firstAct)
    (second : faithful secondAct ∧ forIncontinence secondAct)
    (firstRule : ∀ a, faithful a → seeksOffspring a → blameless a)
    (secondRule : ∀ a, faithful a → forIncontinence a → venial a)
    (distinctJudgments : ∀ a, venial a → ¬ blameless a) :
    (blameless firstAct ∧ venial secondAct) ∧ ¬ (∀ a, faithful a → blameless a) := by
  have benign := firstRule firstAct first.1 first.2
  have lesser := secondRule secondAct second.1 second.2
  exact ⟨⟨benign, lesser⟩, fun sufficient => distinctJudgments secondAct lesser (sufficient secondAct second.1)⟩

/-- IV.31. The reply explicitly returns to the two senses of concession in IV.26. SCTA pl-l4d31c6-d1e118, pl-l4d31c6-d1e127, pl-l4d31c6-d1e136, pl-l4d31c7-d1e112, pl-l4d31c7-d1e138. -/
theorem pauls_language_of_indulgence_cannot_by_itself_make_marriage_as_such_an_instance_of_fault {Act : Type}
    (marriage excess : Act)
    (allowed good culpable : Act → Prop)
    (institution : allowed marriage ∧ good marriage)
    (tolerated : allowed excess ∧ ¬ good excess)
    (particular : culpable excess)
    (integrity : ∀ x, good x → ¬ culpable x) :
    (¬ (∀ x, allowed x → good x) ∧ ¬ (∀ x, allowed x → ¬ good x)) ∧ (culpable excess ∧ ¬ culpable marriage) := by
  have distinction := being_allowed_can_cover_both_a_conceded_good_and_a_tolerated_fault marriage excess allowed good institution tolerated
  exact ⟨distinction, particular, integrity marriage institution.2⟩

/-- IV.30. Lombard explicitly distributes the four headings differently regarding the effect of error on consent. SCTA pl-l4d30c1-d1e118, pl-l4d30c1-d1e134, pl-l4d30c1-d1e137, pl-l4d30c1-d1e165. -/
theorem errors_about_the_party_and_the_status_later_reserved_for_discussion_differ_from_error_about_wealth_or_quality {Case : Type}
    (mistakesPerson mistakesStatus mistakesWealth mistakesQuality impedesConsent : Case → Prop)
    (caseInView : Case)
    (personRule : ∀ c, mistakesPerson c → impedesConsent c)
    (statusRule : ∀ c, mistakesStatus c → impedesConsent c)
    (wealthRule : ∀ c, mistakesWealth c → ¬ impedesConsent c)
    (qualityRule : ∀ c, mistakesQuality c → ¬ impedesConsent c) :
    ((mistakesPerson caseInView ∨ mistakesStatus caseInView) → impedesConsent caseInView) ∧ ((mistakesWealth caseInView ∨ mistakesQuality caseInView) → ¬ impedesConsent caseInView) := by
  exact ⟨fun h => h.elim (personRule caseInView) (statusRule caseInView), fun h => h.elim (wealthRule caseInView) (qualityRule caseInView)⟩

/-- IV.30. Lombard explains the one feature absent in a marriage possessing all three marital goods. SCTA pl-l4d30c2-d1e161. -/
theorem the_willed_absence_of_the_disordered_desire_in_christs_conception_excludes_the_ordinary_bodily_mode_assumed_in_the_argument {Conception : Type}
    (christ : Conception)
    (takesPlace ordinaryMode accompaniedByDesire : Conception → Prop)
    (birth : takesPlace christ)
    (ordinary : ∀ c, ordinaryMode c → accompaniedByDesire c)
    (chosen : ¬ accompaniedByDesire christ) :
    (takesPlace christ ∧ ¬ ordinaryMode christ) ∧ ¬ (∀ c, takesPlace c → accompaniedByDesire c) := by
  have exceptional : ¬ ordinaryMode christ := fun common => chosen (ordinary christ common)
  exact ⟨⟨birth, exceptional⟩, fun all => chosen (all christ birth)⟩

/-- IV.30. The final passage gives protection from suspicion as a further end alongside companionship and concealment. SCTA pl-l4d30c4-d1e115. -/
theorem josephs_witness_to_marys_chastity_provides_a_distinct_reason_for_the_marriage_among_the_special_ends_listed {Person : Type}
    (joseph mary : Person)
    (credibleWitness protectsFromSuspicion : Person → Person → Prop)
    (canDefend : Person → Person → Prop)
    (witness : credibleWitness joseph mary)
    (testimony : ∀ w p, credibleWitness w p → canDefend w p)
    (purpose : ∀ w p, canDefend w p → protectsFromSuspicion w p) :
    (∃ p, canDefend p mary) ∧ protectsFromSuspicion joseph mary := by
  have defense := testimony joseph mary witness
  exact ⟨⟨joseph, defense⟩, purpose joseph mary defense⟩

/-- IV.31. Augustine distinguishes the agent’s end in asking from the end in responding faithfully. SCTA pl-l4d31c7-d1e121, pl-l4d31c7-d1e138, pl-l4d31c7-d1e158. -/
theorem the_same_marital_encounter_can_be_assessed_differently_for_the_requesting_and_the_responding_party {Person : Type}
    (requester responder : Person)
    (demandsForPleasure respondsInFidelity carriesFault blameless : Person → Prop)
    (request : demandsForPleasure requester)
    (response : respondsInFidelity responder)
    (first : ∀ p, demandsForPleasure p → carriesFault p)
    (second : ∀ p, respondsInFidelity p → blameless p)
    (opposed : ∀ p, blameless p → ¬ carriesFault p) :
    (carriesFault requester ∧ ¬ carriesFault responder) ∧ requester ≠ responder := by
  have one := first requester request
  have other := opposed responder (second responder response)
  exact ⟨⟨one, other⟩, fun same => other (same ▸ one)⟩

/-- IV.31. Lombard reasons from the divine command after the fall and the possibility of its blameless fulfilment. SCTA pl-l4d31c7-d1e158, pl-l4d31c8-d1e115, pl-l4d31c8-d1e118. -/
theorem the_postdiluvian_command_supplies_a_counterinstance_to_the_claim_that_its_marital_fulfilment_must_invariably_be_sinful {Act : Type}
    (postdiluvian : Act)
    (faithfullyFulfilsCommand blameless includesFallenDesire : Act → Prop)
    (command : faithfullyFulfilsCommand postdiluvian)
    (compliance : ∀ a, faithfullyFulfilsCommand a → blameless a)
    (condition : includesFallenDesire postdiluvian) :
    (includesFallenDesire postdiluvian ∧ blameless postdiluvian) ∧ ¬ (∀ a, includesFallenDesire a → ¬ blameless a) := by
  have fulfilment := compliance postdiluvian command
  exact ⟨⟨condition, fulfilment⟩, fun unavoidable => unavoidable postdiluvian condition fulfilment⟩

/-- IV.31. Lombard reads the first Gregorian testimony according to a qualification in its continuation. SCTA pl-l4d31c8-d1e121, pl-l4d31c8-d1e131, pl-l4d31c8-d1e134. -/
theorem gregorys_later_instruction_to_leave_admission_to_the_persons_judgment_limits_an_apparently_universal_prohibition {Person : Type}
    (rightlyOrdered pleasureGoverned : Person)
    (bodilyUnion prohibited leaveToJudgment : Person → Prop)
    (faithful : bodilyUnion rightlyOrdered)
    (qualified : leaveToJudgment rightlyOrdered)
    (liberty : ∀ p, leaveToJudgment p → ¬ prohibited p)
    (contraryCase : bodilyUnion pleasureGoverned)
    (restriction : prohibited pleasureGoverned) :
    (¬ prohibited rightlyOrdered ∧ bodilyUnion pleasureGoverned ∧ prohibited pleasureGoverned) ∧ ¬ (∀ p, bodilyUnion p → prohibited p) := by
  have freedom := liberty rightlyOrdered qualified
  exact ⟨⟨freedom, contraryCase, restriction⟩, fun universal => freedom (universal rightlyOrdered faithful)⟩

/-- IV.31. Augustine distinguishes the agreed goods of marriage as an institution from the culpability of a particular use discussed in the preceding paragraph. SCTA pl-l4d31c7-d1e145. -/
theorem the_good_of_marriage_in_its_kind_is_compatible_with_fault_in_a_particular_request {Marriage Act : Type}
    (union : Marriage)
    (request : Act)
    (belongs : Act → Marriage → Prop)
    (fidelity children permanence goodInKind : Marriage → Prop)
    (culpable : Act → Prop)
    (bed : fidelity union)
    (offspring : children union)
    (bond : permanence union)
    (grounds : ∀ m, fidelity m → children m → permanence m → goodInKind m)
    (within : belongs request union)
    (disorder : culpable request) :
    goodInKind union ∧ (∃ a, belongs a union ∧ culpable a) ∧ ¬ (∀ m, goodInKind m → (∀ a, belongs a m → ¬ culpable a)) := by
  have good := grounds union bed offspring bond
  exact ⟨good, ⟨request, within, disorder⟩, fun unqualified => unqualified union good request within disorder⟩

/-- IV.31. The Master names the holiness of the marriage. Its source in Augustine defends the holiness of the faithful spouse in body as well as in spirit against an exclusive reading of Paul on the unmarried. SCTA pl-l4d31c7-d1e152. -/
theorem the_unbelief_of_the_other_spouse_does_not_defile_the_faithful_spouses_body_merely_by_their_marriage {Person : Type}
    (believer partner : Person)
    (faithful temple pureInBody : Person → Prop)
    (married benefits : Person → Person → Prop)
    (first : faithful believer)
    (other : ¬ faithful partner)
    (bond : married believer partner)
    (templeRule : ∀ p, faithful p → temple p)
    (holiness : ∀ p, temple p → pureInBody p)
    (apostle : ∀ p q, married p q → faithful p → ¬ faithful q → benefits p q) :
    (married believer partner ∧ pureInBody believer ∧ benefits believer partner) ∧ ¬ (∀ p q, married p q → ¬ faithful q → ¬ pureInBody p) ∧ ¬ (∀ p q, benefits p q → faithful q) := by
  have pure := holiness believer (templeRule believer first)
  have benefit := apostle believer partner bond first other
  exact ⟨⟨bond,pure,benefit⟩, fun contaminates => contaminates believer partner bond other pure, fun converts => other (converts believer partner benefit)⟩

/-- IV.31. Lombard’s own Pauline gloss offers a historical reading about people who came to faith and a relational reading about the believer suffering no defilement. The temporal conversion and the present relational judgment have different conditions. SCTA pl-l4d31c7-d1e152. -/
theorem an_actual_conversion_through_marriage_and_cleanness_relative_to_a_believing_partner_are_distinct_readings_of_sanctification {Person : Type}
    (believer partner former : Person)
    (faithful temple pureInBody cameToFaith : Person → Prop)
    (married benefits : Person → Person → Prop)
    (first : faithful believer)
    (other : ¬ faithful partner)
    (bond : married believer partner)
    (templeRule : ∀ p, faithful p → temple p)
    (holiness : ∀ p, temple p → pureInBody p)
    (apostle : ∀ p q, married p q → faithful p → ¬ faithful q → benefits p q)
    (history : cameToFaith former)
    (conversion : ∀ p, cameToFaith p → faithful p) :
    (∃ p, cameToFaith p ∧ faithful p) ∧ (∃ p q, married p q ∧ pureInBody p ∧ benefits p q ∧ ¬ cameToFaith q) ∧ former ≠ partner := by
  have present := the_unbelief_of_the_other_spouse_does_not_defile_the_faithful_spouses_body_merely_by_their_marriage believer partner faithful temple pureInBody married benefits first other bond templeRule holiness apostle
  have waiting : ¬ cameToFaith partner := fun converted => other (conversion partner converted)
  exact ⟨⟨former,history,conversion former history⟩, ⟨believer,partner,present.1.1,present.1.2.1,present.1.2.2,waiting⟩, fun same => waiting (same ▸ history)⟩

/-- IV.30. The promised material and intended person are the respective objects of two acts of will. Gratian C.29 q.1 §§2,5 gives both the Master’s gold/brass and a counterexample concerning the quality of the very field purchased. The Master substitutes the married person’s mistaken attribution of wealth or chastity for this latter example. SCTA pl-l4d30c1-d1e115, pl-l4d30c1-d1e118, pl-l4d30c1-d1e137, pl-l4d30c1-d1e165. -/
theorem the_brass_substituted_for_gold_and_the_person_substituted_for_another_both_fail_to_meet_the_object_specified_by_the_act_of_will {Material Person : Type}
    (gold brass : Material)
    (intended offered : Person)
    (purchase : Material → Prop)
    (willBuy : Material → Prop)
    (marital : Person → Prop)
    (believedRich rich : Person → Prop)
    (promise : purchase gold)
    (willing : ∀ m, purchase m → willBuy m)
    (metal : ∀ m, willBuy m → m = gold)
    (differentMetal : brass ≠ gold)
    (choice : marital intended)
    (object : ∀ who, marital who → who = intended)
    (differentPerson : offered ≠ intended)
    (estimate : believedRich intended)
    (poverty : ¬ rich intended) :
    (purchase gold ∧ ¬ purchase brass) ∧ (marital intended ∧ ¬ marital offered) ∧ ¬ (∀ who, marital who → believedRich who → rich who) := by
  have noBrass := fun h => differentMetal (metal brass (willing brass h))
  have persons := consent_to_one_person_does_not_reach_a_substitute intended offered marital choice object differentPerson
  exact ⟨⟨promise,noBrass⟩,persons,fun all => poverty (all intended persons.1 estimate)⟩

/-- IV.30. The Master uses the disguised messenger as an analogy for an excusable mistake. Gratian preserves the invitation to share supposed beatitude. Augustine Enchiridion 60 and Lombard’s own gloss on 2 Cor 11:14 distinguish sensory mistake from abandoning a true judgment when the disguised speaker leads the hearer to his own ends. SCTA pl-l4d30c1-d1e144, pl-l4d30c1-d1e153. -/
theorem the_disguised_messengers_proposal_of_beatitude_does_not_by_itself_win_consent_to_his_actual_end {End Stage : Type}
    (blessed lost : End)
    (appearance temptation : Stage)
    (seeks : End → Prop)
    (followsIntoError unsoundJudgment perilous : Stage → Prop)
    (aim : seeks blessed)
    (sole : ∀ e, seeks e → e = blessed)
    (opposed : lost ≠ blessed)
    (unchanged : ¬ unsoundJudgment appearance)
    (danger : ∀ t, perilous t → unsoundJudgment t)
    (leads : ∀ t, followsIntoError t → unsoundJudgment t ∧ perilous t) :
    (seeks blessed ∧ ¬ seeks lost) ∧ ¬ perilous appearance ∧ (followsIntoError temptation → perilous temptation ∧ appearance ≠ temptation) := by
  have ends := consent_to_one_person_does_not_reach_a_substitute blessed lost seeks aim sole opposed
  have safe := fun h => unchanged (danger appearance h)
  refine ⟨ends,safe,?_⟩
  intro follows
  have later := leads temptation follows
  exact ⟨later.2,fun same => safe (same ▸ later.2)⟩

/-- IV.30. Lombard follows Gratian in comparing a heretic impersonating Augustine or Ambrose with the spouse who is not the intended person. Aquinas directly glosses this line in Scriptum IV.30: if the impostor expressly teaches an error and the hearer assents to it, a distinct danger of unbelief arises. SCTA pl-l4d30c1-d1e162. -/
theorem assent_to_a_sound_profession_and_later_assent_to_an_expressly_false_article_require_two_separate_judgments {Teaching Article Stage : Type}
    (confessed concealed : Teaching)
    (falseArticle : Article)
    (invitation later : Stage)
    (intends : Teaching → Prop)
    (utters assents : Stage → Article → Prop)
    (falsehood : Article → Prop)
    (atRisk : Stage → Prop)
    (profession : intends confessed)
    (scope : ∀ t, intends t → t = confessed)
    (deception : concealed ≠ confessed)
    (hidden : ¬ utters invitation falseArticle)
    (error : falsehood falseArticle)
    (test : ∀ s a, utters s a → assents s a → falsehood a → atRisk s) :
    (intends confessed ∧ ¬ intends concealed) ∧ ¬ (utters invitation falseArticle ∧ assents invitation falseArticle) ∧ (utters later falseArticle → assents later falseArticle → atRisk later ∧ invitation ≠ later) := by
  have teachings := assenting_to_the_catholic_faith_claimed_by_an_impostor_does_not_amount_to_assent_to_the_impostors_other_beliefs confessed concealed intends profession scope deception
  refine ⟨teachings,fun both => hidden both.1,?_⟩
  intro said accepted
  exact ⟨test later falseArticle said accepted error,fun eq => hidden (eq ▸ said)⟩

/-- IV.31. Augustine distinguishes an exclusive lifelong undertaking lacking a procreative motive from a temporary arrangement pending a socially desirable match. The latter fails the test by its present intention, independently of its presently exclusive practice. SCTA pl-l4d31c2-d1e170, pl-l4d31c2-d1e179. -/
theorem an_arrangement_conditioned_on_finding_a_socially_preferred_spouse_fails_the_shared_lifelong_purpose_even_if_currently_exclusive {Union : Type}
    (permanent temporary : Union)
    (seeksChildren openToChildren lifelong qualifies currentlyExclusive intendsReplacement : Union → Prop)
    (motive : ¬ seeksChildren permanent)
    (reception : openToChildren permanent)
    (vow : lifelong permanent)
    (positive : ∀ x, openToChildren x → lifelong x → qualifies x)
    (now : currentlyExclusive permanent ∧ currentlyExclusive temporary)
    (plan : intendsReplacement temporary)
    (contrary : ∀ x, intendsReplacement x → ¬ lifelong x)
    (negative : ∀ x, qualifies x → lifelong x) :
    (qualifies permanent ∧ ¬ seeksChildren permanent ∧ currentlyExclusive permanent) ∧ (currentlyExclusive temporary ∧ ¬ lifelong temporary ∧ ¬ qualifies temporary) ∧ ¬ (∀ x, currentlyExclusive x → qualifies x) := by
  have accepted := not_marrying_for_the_purpose_of_children_differs_from_the_joint_exclusion_of_children_in_the_quoted_test permanent seeksChildren openToChildren lifelong qualifies motive reception vow positive
  have timeLimit := contrary temporary plan
  have noMatch : ¬ qualifies temporary := fun h => timeLimit (negative temporary h)
  exact ⟨⟨accepted.1.1,accepted.1.2,now.1⟩,⟨now.2,timeLimit,noMatch⟩,fun enough => noMatch (enough temporary now.2)⟩

/-- IV.31. Augustine distinguishes both partners sharing the stated purpose from the wrongdoing of just one. He also expressly distinguishes being of that intention from the beginning from a report about a later occasion. His unilateral judgments use qualified and person-specific language. SCTA pl-l4d31c3-d1e115. -/
theorem a_unilateral_refusal_cannot_by_itself_establish_an_initial_joint_purpose_to_exclude_offspring {Person : Type}
    (one other : Person)
    (opposesInitially opposesNow : Person → Prop)
    (jointInitialBad laterEither singlyAtFault : Prop)
    (current : opposesNow one ∧ ¬ opposesNow other)
    (history : ¬ opposesInitially other)
    (atInception : jointInitialBad ↔ (opposesInitially one ∧ opposesInitially other))
    (presentEither : laterEither ↔ (opposesNow one ∨ opposesNow other))
    (sole : opposesNow one → ¬ opposesNow other → singlyAtFault) :
    (laterEither ∧ singlyAtFault ∧ ¬ jointInitialBad) ∧ (one ≠ other ∧ ¬ (laterEither → jointInitialBad)) := by
  have now := presentEither.mpr (Or.inl current.1)
  have fault := sole current.1 current.2
  have notJoint : ¬ jointInitialBad := fun h => history (atInception.mp h).2
  exact ⟨⟨now,fault,notJoint⟩,⟨fun same => current.2 (same ▸ current.1),fun infer => notJoint (infer now)⟩⟩

/-- IV.31. Augustine on Marriage and Concupiscence I.11.12 grounds continence in freely concordant purposes. In the original he follows with Joseph and Mary, the same positive case as Lombard IV.30 c.2. The growing strength at issue concerns the affective concord of the spouses. SCTA pl-l4d31c2-d1e137. -/
theorem the_agreed_practice_of_continence_can_deepen_concord_without_dissolving_the_existing_bond {Union Stage : Type}
    (marian : Union)
    (earlier later : Stage)
    (offspring fidelity bond bodily : Union → Prop)
    (agreement concord : Stage → Nat)
    (bodilyUse : Stage → Prop)
    (child : offspring marian)
    (faith : fidelity marian)
    (vinculum : bond marian)
    (continence : ¬ bodily marian)
    (chosen : agreement earlier < agreement later)
    (personalPact : ∀ s t, agreement s < agreement t → concord s < concord t)
    (abstention : ¬ bodilyUse later) :
    (¬ (∀ x, offspring x → fidelity x → bond x → bodily x)) ∧ (concord earlier < concord later ∧ ¬ bodilyUse later) ∧ ¬ (∀ s t, concord s < concord t → bodilyUse t) := by
  have household := the_three_marital_goods_can_be_present_without_bodily_union_in_the_marian_case marian offspring fidelity bond bodily child faith vinculum continence
  have grows := personalPact earlier later chosen
  exact ⟨household,⟨grows,abstention⟩,fun required => abstention (required earlier later grows)⟩

/-- IV.31. Lombard uses two ordinary delights of a holy person, rest after labor and eating after hunger, to exclude a general inference from bodily delight to personal fault. SCTA pl-l4d31c8-d1e115, pl-l4d31c8-d1e118. -/
theorem food_after_hunger_and_rest_after_labor_disprove_the_inference_from_a_bodily_delight_to_a_fault {Case : Type}
    (rest food married : Case)
    (felt measured disordered guilty : Case → Prop)
    (examples : felt rest ∧ felt food)
    (due : measured rest ∧ measured food)
    (limit : ∀ c, measured c → ¬ disordered c)
    (assessment : ∀ c, guilty c → disordered c)
    (application : felt married ∧ measured married) :
    ((felt rest ∧ ¬ guilty rest) ∧ (felt food ∧ ¬ guilty food)) ∧ (felt married ∧ ¬ guilty married) ∧ ¬ (∀ c, felt c → guilty c) := by
  have proper : ∀ c, measured c → ¬ guilty c := fun c h accusation => limit c h (assessment c accusation)
  have first := proper rest due.1
  have second := proper food due.2
  exact ⟨⟨⟨examples.1,first⟩,examples.2,second⟩,⟨application.1,proper married application.2⟩,fun all => first (all rest examples.1)⟩

/-- IV.31. The scholastic and canon-law texts predicate the first maxim of voluptas; the text in Bede has voluntas. The later qualification expressly distinguishes an aim at offspring from the dominance of the pursuit of pleasure. SCTA pl-l4d31c8-d1e121, pl-l4d31c8-d1e131, pl-l4d31c8-d1e134. -/
theorem the_pleasure_word_and_the_willing_word_in_the_responsum_require_different_premises_about_the_case_under_review {Occasion : Type}
    (ordered dominated : Occasion)
    (pleasant pursuesPleasure : Occasion → Prop)
    (orderedCase : pleasant ordered ∧ ¬ pursuesPleasure ordered)
    (governed : pleasant dominated ∧ pursuesPleasure dominated) :
    (ordered ≠ dominated ∧ pleasant dominated ∧ pursuesPleasure dominated) ∧ ¬ (∀ t, pleasant t → pursuesPleasure t) ∧ (∃ blame : Occasion → Prop, (∀ t, pursuesPleasure t → blame t) ∧ ¬ (∀ t, pleasant t → blame t)) := by
  have diff : ordered ≠ dominated := fun same => orderedCase.2 (same ▸ governed.2)
  have separate := fun (transfer : ∀ t, pleasant t → pursuesPleasure t) => orderedCase.2 (transfer ordered orderedCase.1)
  exact ⟨⟨diff,governed⟩,separate,⟨pursuesPleasure,(fun _ h => h),separate⟩⟩

/-- IV.31. The Master grants that persons who sometimes seek pleasure are commonplace, then restricts abstention to the occasions concerned. The frequency of one cause cannot decide every case for one spouse. SCTA pl-l4d31c8-d1e131, pl-l4d31c8-d1e134. -/
theorem a_spouse_can_require_abstention_on_one_occasion_without_being_barred_at_every_other_occasion {Occasion Person : Type}
    (rightly governed : Occasion)
    (spouse : Person)
    (actor : Occasion → Person)
    (union barred discretion : Occasion → Prop)
    (identity : actor rightly = spouse ∧ actor governed = spouse)
    (first : union rightly)
    (decision : discretion rightly)
    (scope : ∀ t, discretion t → ¬ barred t)
    (second : union governed)
    (restriction : barred governed) :
    (rightly ≠ governed ∧ actor rightly = actor governed) ∧ ((∃ t, actor t = spouse ∧ barred t) ∧ (∃ t, actor t = spouse ∧ ¬ barred t)) ∧ ¬ (∀ t, union t → barred t) := by
  have judgement := gregorys_later_instruction_to_leave_admission_to_the_persons_judgment_limits_an_apparently_universal_prohibition rightly governed union barred discretion first decision scope second restriction
  exact ⟨⟨(fun same => judgement.1.1 (same ▸ restriction)),identity.1.trans identity.2.symm⟩,⟨⟨governed,identity.2,restriction⟩,⟨rightly,identity.1,judgement.1.1⟩⟩,judgement.2⟩

/-- IV.31. The historical Roman usage joins washing and a short delay. The closing paragraph permits communion once entry is licit and bathing has taken place. The washing alone is not an automatic license for immediate entry. SCTA pl-l4d31c8-d1e121, pl-l4d31c8-d1e134. -/
theorem the_bath_and_permission_to_enter_have_a_joint_role_in_the_final_sentence_about_communion {Stage : Type}
    (immediate admitted : Stage)
    (washed entry mayReceive : Stage → Prop)
    (bathed : washed immediate ∧ washed admitted)
    (wait : ¬ entry immediate)
    (admission : entry admitted)
    (conclusion : ∀ t, washed t → entry t → mayReceive t) :
    (immediate ≠ admitted ∧ washed immediate ∧ ¬ entry immediate) ∧ (entry admitted ∧ mayReceive admitted) ∧ ¬ (∀ t, washed t → entry t) := by
  exact ⟨⟨(fun same => wait (same ▸ admission)),bathed.1,wait⟩,⟨admission,conclusion admitted bathed.2 admission⟩,fun all => wait (all immediate bathed.1)⟩

/-- IV.29. The opening denies the name of consent to the thing described as coerced consent. The outward response and the free personal assent required to form the bond must be distinguished before applying the rule to the king’s promise. SCTA pl-l4d29c1-d1e115, pl-l4d29c1-d1e118. -/
theorem a_response_given_under_compulsion_can_bear_the_external_name_of_consent_without_the_agreement_required_for_a_marriage {Act : Type}
    (compelled : Act)
    (calledConsent free assent foundsBond : Act → Prop)
    (designation : calledConsent compelled)
    (constraint : ¬ free compelled)
    (meaning : ∀ x, assent x → free x)
    (requiresAssent : ∀ x, foundsBond x → assent x) :
    (calledConsent compelled ∧ ¬ assent compelled ∧ ¬ foundsBond compelled) ∧ ¬ (∀ x, calledConsent x → assent x) := by
  have noAssent : ¬ assent compelled := fun trueAssent => constraint (meaning compelled trueAssent)
  exact ⟨⟨designation,noAssent,fun bond => noAssent (requiresAssent compelled bond)⟩,fun all => noAssent (all compelled designation)⟩

/-- IV.29. The positive branch requires Jordan’s wish to complete the proposal together with the daughter’s own assent. In the alternative branch the legate hears both parties before Jordan’s oath, subject to any further objection from Rainald. Freedom to choose another in the Lord does not oblige that choice. The fuller Ivo witness also names the mother and kindred in the first branch. SCTA pl-l4d29c1-d1e124. -/
theorem the_judgment_permitting_another_marriage_after_a_hearing_and_oath_does_not_choose_or_oblige_the_alternative_spouse {Proceeding : Type}
    (completed declined : Proceeding)
    (fatherWishes daughterAssentsToFirst mayCompleteFirst heardBoth clearFromRainald fatherSwears established permitsAlternative wishesNewSpouse choosesInLord marriesNew : Proceeding → Prop)
    (firstBranch : fatherWishes completed ∧ daughterAssentsToFirst completed)
    (completion : ∀ p, fatherWishes p → daughterAssentsToFirst p → mayCompleteFirst p)
    (inquiry : heardBoth declined ∧ clearFromRainald declined ∧ fatherSwears declined)
    (evidence : ∀ p, heardBoth p → clearFromRainald p → fatherSwears p → established p)
    (permission : ∀ p, established p → permitsAlternative p)
    (requireChoice : ∀ p, marriesNew p → wishesNewSpouse p ∧ choosesInLord p)
    (stillFree : ¬ wishesNewSpouse declined) :
    (mayCompleteFirst completed ∧ fatherWishes completed ∧ daughterAssentsToFirst completed) ∧ (established declined ∧ permitsAlternative declined ∧ ¬ marriesNew declined) ∧ ¬ (∀ p, permitsAlternative p → marriesNew p) ∧ (∀ p, ¬ choosesInLord p → ¬ marriesNew p) := by
  have finding := evidence declined inquiry.1 inquiry.2.1 inquiry.2.2
  have permitted := permission declined finding
  have noNew : ¬ marriesNew declined := fun event => stillFree (requireChoice declined event).1
  exact ⟨⟨completion completed firstBranch.1 firstBranch.2, firstBranch⟩,⟨finding,permitted,noNew⟩,(fun must => noNew (must declined permitted)),fun p outside event => outside (requireChoice p event).2⟩

/-- IV.29. The Master’s presumption from post-coercion cohabitation includes elapsed time, absence of objection and complaint, and an effective opportunity either to leave or to protest. Silence under continuing constraint does not meet this test. SCTA pl-l4d29c1-d1e131. -/
theorem unopposed_cohabitation_for_a_time_supports_the_later_presumption_when_departure_or_protest_was_actually_available {Case : Type}
    (canLeaveCase canProtestCase trapped : Case)
    (period silent canLeave canProtest evidence : Case → Prop)
    (circumstances : ∀ x, evidence x ↔ period x ∧ silent x ∧ (canLeave x ∨ canProtest x))
    (first : period canLeaveCase ∧ silent canLeaveCase ∧ canLeave canLeaveCase)
    (second : period canProtestCase ∧ silent canProtestCase ∧ canProtest canProtestCase)
    (constraint : period trapped ∧ silent trapped ∧ ¬ canLeave trapped ∧ ¬ canProtest trapped) :
    (evidence canLeaveCase ∧ evidence canProtestCase ∧ ¬ evidence trapped) ∧ ¬ (∀ x, period x → silent x → evidence x) := by
  have firstEvidence := (circumstances canLeaveCase).2 ⟨first.1,first.2.1,Or.inl first.2.2⟩
  have secondEvidence := (circumstances canProtestCase).2 ⟨second.1,second.2.1,Or.inr second.2.2⟩
  have noEvidence : ¬ evidence trapped := fun observed => ((circumstances trapped).1 observed).2.2.elim constraint.2.2.1 constraint.2.2.2
  exact ⟨⟨firstEvidence,secondEvidence,noEvidence⟩,fun all => noEvidence (all trapped constraint.1 constraint.2.1)⟩

/-- IV.29. Digest 23.1.7.1 gives filiae patrem, the father presumed to consent to his daughter. Ivo VIII.20 and the Master reverse the direction to the daughter consenting to her father. The same silent party does not supply assent in the reverse direction unless a new rule is introduced. SCTA pl-l4d29c1-d1e137. -/
theorem the_presumption_in_pauls_report_of_julian_and_the_canonical_reading_in_the_master_can_apply_to_opposite_parties {Party : Type}
    (father daughter : Party)
    (dissents : Party → Prop)
    (presumed : Party → Party → Prop)
    (parties : father ≠ daughter)
    (silence : ¬ dissents father)
    (resistance : dissents daughter)
    (roman : ¬ dissents father → presumed father daughter)
    (rebuttal : ∀ p q, dissents p → ¬ presumed p q) :
    (presumed father daughter ∧ ¬ presumed daughter father ∧ father ≠ daughter) ∧ ¬ (∀ p q, presumed p q → presumed q p) := by
  have first := roman silence
  have second := rebuttal daughter father resistance
  exact ⟨⟨first,second,parties⟩,fun swapped => second (swapped father daughter first)⟩

/-- IV.29. Digest 23.1.11 Julian requires the contracting daughter’s assent in both engagement and marriage. The following fragment by Ulpian, 23.1.12 pr., gives the presumption where she does not resist. Her own inward assent has a different logical role from that presumption. SCTA pl-l4d29c1-d1e137, pl-l4d29c1-d1e143. -/
theorem requiring_the_contracting_daughters_assent_at_betrothal_and_marriage_is_compatible_with_presuming_it_when_she_does_not_resist {Person : Type}
    (daughter : Person)
    (objectsOpenly presumedAgrees inwardlyAgrees requiredInBetrothal requiredInMarriage betrothed married : Person → Prop)
    (silence : ¬ objectsOpenly daughter)
    (presumption : ∀ p, ¬ objectsOpenly p → presumedAgrees p)
    (reluctance : ¬ inwardlyAgrees daughter)
    (daughterParty : requiredInMarriage daughter)
    (sameParties : ∀ p, requiredInMarriage p → requiredInBetrothal p)
    (engagement : ∀ p, requiredInBetrothal p → betrothed p → inwardlyAgrees p)
    (nuptials : ∀ p, requiredInMarriage p → married p → inwardlyAgrees p) :
    (presumedAgrees daughter ∧ ¬ betrothed daughter ∧ ¬ married daughter) ∧ ¬ (∀ p, presumedAgrees p → betrothed p ∨ married p) ∧ (∀ p, requiredInMarriage p → ¬ inwardlyAgrees p → ¬ betrothed p ∧ ¬ married p) := by
  have difference := a_rebuttable_presumption_of_consent_does_not_supply_the_partys_inward_assent daughter objectsOpenly presumedAgrees inwardlyAgrees silence presumption reluctance
  have absent : ∀ p, requiredInMarriage p → ¬ inwardlyAgrees p → ¬ betrothed p ∧ ¬ married p :=
    fun p party refusal => ⟨(fun betrothal => refusal (engagement p (sameParties p party) betrothal)),fun marriage => refusal (nuptials p party marriage)⟩
  have daughterCase := absent daughter daughterParty reluctance
  exact ⟨⟨difference.1,daughterCase⟩,(fun all => (all daughter difference.1).elim daughterCase.1 daughterCase.2),absent⟩

/-- IV.29. Urban asks that the king not compel the woman who utterly refuses and persists. The duty to refrain is a distinct judgment from the inability of his pledge to stand for her consent. SCTA pl-l4d29c1-d1e118. -/
theorem the_prohibition_against_compelling_the_persistently_resisting_niece_adds_a_duty_to_the_failure_of_the_pledge_to_form_her_marriage {Person : Type}
    (king niece : Person)
    (promised consents persistsInRefusal : Person → Prop)
    (marriageForms mayCompel : Prop)
    (royalPromise : promised king)
    (present : persistsInRefusal niece)
    (refuses : ∀ p, persistsInRefusal p → ¬ consents p)
    (personal : marriageForms → consents niece)
    (direction : mayCompel → ¬ persistsInRefusal niece) :
    (promised king ∧ ¬ marriageForms ∧ ¬ mayCompel) ∧ ¬ (promised king → mayCompel) := by
  have failure := a_kings_sworn_promise_of_his_nieces_hand_cannot_supply_the_nieces_own_free_consent king niece promised consents marriageForms royalPromise (refuses niece present) personal
  have duty : ¬ mayCompel := fun authority => direction authority present
  exact ⟨⟨failure.1.1,failure.1.2,duty⟩,fun permission => duty (permission royalPromise)⟩

end Lombard
