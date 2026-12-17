import Scholasticism.Lombard.OathObligationAndGraceArguments
namespace Lombard

/-- IV.1.2–6. A figure that signifies the sacred while lacking efficacy is a sacrament only in the broader usage. SCTA pl-l4d1c2-d1e115, pl-l4d1c2-d1e124, pl-l4d1c3-d1e112, pl-l4d1c4-d1e112, pl-l4d1c4-d1e118, pl-l4d1c4-d1e124, pl-l4d1c4-d1e127, pl-l4d1c4-d1e137, pl-l4d1c6-d1e115, pl-l4d1c6-d1e118. -/
theorem a_figure_can_bear_the_broad_sacramental_name_without_meeting_the_strict_criterion {Rite : Type}
    (figure : Rite)
    (signifies broad proper confers : Rite → Prop)
    (figureOfSacred : signifies figure)
    (usage : ∀ x, signifies x → broad x)
    (limited : ¬ confers figure)
    (efficacy : ∀ x, proper x → confers x) :
    broad figure ∧ ¬ proper figure := by
  exact ⟨usage figure figureOfSacred, fun claim => limited (efficacy figure claim)⟩

/-- IV.1.5. Divine freedom to give grace independently distinguishes the instituted route from an exclusive one. SCTA pl-l4d1c5-d1e143. -/
theorem a_divinely_instituted_means_of_grace_does_not_limit_the_giver_to_that_means {Case : Type}
    (extraordinary : Case)
    (grace usesMeans : Case → Prop)
    (instituted : Prop)
    (ordinance : instituted)
    (possibleGift : grace extraordinary)
    (outsideMeans : ¬ usesMeans extraordinary) :
    instituted ∧ ¬ (∀ x, grace x → usesMeans x) := by
  exact ⟨ordinance, fun exclusive => outsideMeans (exclusive extraordinary possibleGift)⟩

/-- IV.1.7–9. Common remission is compatible with a genuine inequality in subsequent assistance. SCTA pl-l4d1c7-d1e115, pl-l4d1c7-d1e137, pl-l4d1c9-d1e140. -/
theorem equal_remission_in_two_rites_does_not_imply_equal_help_for_good_works {Rite : Type}
    (earlier later : Rite)
    (remits assists : Rite → Prop)
    (former : remits earlier)
    (presentRite : remits later)
    (limited : ¬ assists earlier)
    (fuller : assists later) :
    remits earlier ∧ remits later ∧ earlier ≠ later ∧ ¬ (∀ r, remits r → assists r) := by
  refine ⟨former, presentRite, ?_, fun all => limited (all earlier former)⟩
  intro same
  exact limited (same ▸ fuller)

/-- IV.1.10. The proposed emergency exception is consistent with a rule governing early administration in ordinary circumstances. SCTA pl-l4d1c10-d1e115, pl-l4d1c10-d1e118. -/
theorem the_eighth_day_rule_leaves_the_hypothesis_of_an_emergency_exception_open {Case : Type}
    (urgent : Case)
    (ordinary early blameworthy : Case → Prop)
    (exception : ¬ ordinary urgent)
    (acted : early urgent)
    (ordinaryRule : ∀ x, ordinary x → early x → blameworthy x)
    (conjecturedPermission : ∀ x, ¬ ordinary x → ¬ blameworthy x) :
    (∀ x, ordinary x → early x → blameworthy x) ∧ ¬ (∀ x, early x → blameworthy x) := by
  exact ⟨ordinaryRule, fun general => conjecturedPermission urgent exception (general urgent acted)⟩

/-- IV.2.1. Marriage is instituted before the fall for office and sign, then acquires a remedial use. SCTA pl-l4d2c1-d1e121. -/
theorem an_institution_can_acquire_a_remedial_end_after_its_original_office {Stage : Type}
    (innocence fallen : Stage)
    (office remedy corruption : Stage → Prop)
    (originalOffice : office innocence)
    (originalIntegrity : ¬ corruption innocence)
    (remedialEnd : ∀ t, remedy t → corruption t)
    (subsequent : remedy fallen) :
    office innocence ∧ ¬ remedy innocence ∧ remedy fallen := by
  exact ⟨originalOffice, fun h => originalIntegrity (remedialEnd innocence h), subsequent⟩

/-- IV.2.2–5. The legal-sign distinction of IV.1.4–6 is applied expressly to John’s baptism. SCTA pl-l4d2c2-d1e118, pl-l4d2c3-d1e112, pl-l4d2c4-d1e115, pl-l4d2c4-d1e121, pl-l4d2c5-d1e115. -/
theorem johns_preparatory_washing_is_a_sacrament_in_the_figural_sense {Rite : Type}
    (john : Rite)
    (signifies broad proper confers prepares : Rite → Prop)
    (figureOfChrist : signifies john)
    (nameOfFigures : ∀ x, signifies x → broad x)
    (waterOnly : ¬ confers john)
    (properEffect : ∀ x, proper x → confers x)
    (purpose : prepares john) :
    prepares john ∧ broad john ∧ ¬ proper john := by
  exact ⟨purpose, a_figure_can_bear_the_broad_sacramental_name_without_meeting_the_strict_criterion john signifies broad proper confers figureOfChrist nameOfFigures waterOnly properEffect⟩

/-- IV.2.6. What Ambrose calls new rather than repeated is the efficacy of the apostolic baptism in the specified case. SCTA pl-l4d2c6-d1e115, pl-l4d2c6-d1e118, pl-l4d2c6-d1e121, pl-l4d2c6-d1e134, pl-l4d2c6-d1e143. -/
theorem a_first_efficacious_baptism_does_not_repeat_the_earlier_sacramental_effect {Stage : Type}
    (jordan apostolic : Stage)
    (outwardWashing effective : Stage → Prop)
    (repeatEffect : Prop)
    (washed : outwardWashing jordan)
    (priorLack : ¬ effective jordan)
    (newGift : effective apostolic)
    (repetition : repeatEffect → effective jordan) :
    outwardWashing jordan ∧ effective apostolic ∧ ¬ repeatEffect := by
  exact ⟨washed, newGift, fun again => priorLack (repetition again)⟩

/-- IV.1. Why Lombard counts two realities of the sign. SCTA pl-l4d1c9-d1e134. -/
theorem one_circumcision_can_figure_present_spiritual_and_future_bodily_healing {Sign Reality : Type}
    (rite : Sign)
    (present future : Reality)
    (signifies : Sign → Reality → Prop)
    (accomplishedNow : Reality → Prop)
    (spiritual : signifies rite present)
    (bodily : signifies rite future)
    (now : accomplishedNow present)
    (awaited : ¬ accomplishedNow future) :
    ∃ x y, x ≠ y ∧ signifies rite x ∧ signifies rite y := by
  exact ⟨present, future, fun h => awaited (h ▸ now), spiritual, bodily⟩

/-- IV.2. Sacraments of grace are assigned to the coming of the one whose Passion gives them their power. SCTA pl-l4d2c1-d1e118. -/
theorem the_advent_condition_places_the_sacraments_of_grace_after_the_earlier_remedies {Stage : Type}
    (fall : Stage)
    (beforeAdvent institutedNewRites : Stage → Prop)
    (first : beforeAdvent fall)
    (institution : ∀ t, institutedNewRites t → ¬ beforeAdvent t) :
    ¬ institutedNewRites fall ∧ ¬ (∀ t, beforeAdvent t → institutedNewRites t) := by
  have absent : ¬ institutedNewRites fall := fun gave => institution fall gave first
  exact ⟨absent, fun all => absent (all fall first)⟩

/-- IV.1. The visible sign supplies the outward prompt through which the fallen mind learns of interior power. Book II described the original inward apprehension while excluding its identity with the saints final vision. SCTA pl-l4d1c5-d1e123. -/
theorem sacramental_teaching_by_visible_things_presupposes_a_change_in_human_apprehension_without_equating_adams_sight_with_final_vision {State : Type}
    (present innocence finalState : State)
    (inwardPresent finalExcellence apprehendsBySign outwardlyPrompted : State → Prop)
    (ordinary : ¬ inwardPresent present)
    (adam : inwardPresent innocence)
    (limited : ¬ finalExcellence innocence)
    (saints : finalExcellence finalState)
    (instruction : apprehendsBySign present)
    (visible : ∀ s, apprehendsBySign s → outwardlyPrompted s) :
    (apprehendsBySign present ∧ outwardlyPrompted present) ∧ (innocence ≠ present ∧ innocence ≠ finalState) ∧ ¬ (∀ s, inwardPresent s → finalExcellence s) := by
  have distinction := adams_inward_apprehension_of_the_creator_has_a_mode_distinct_from_hearing_alone_and_from_the_saints_final_vision present innocence finalState inwardPresent finalExcellence ordinary adam limited saints
  exact ⟨⟨instruction, visible present instruction⟩, distinction⟩

/-- IV.1. Lombard argues that one may seek salvation through an inferior bodily element in obedience to the Creator, although the element is not the source from which salvation is sought. SCTA pl-l4d1c5-d1e119. -/
theorem seeking_grace_from_god_through_an_inferior_element_is_compatible_with_obedient_submission_to_its_use {Thing : Type}
    (element god : Thing)
    (source through lower commanded : Thing → Prop)
    (author : source god)
    (instrument : through element)
    (distinctRoles : ¬ source element)
    (order : lower element)
    (obedience : commanded element) :
    (lower element ∧ commanded element ∧ through element) ∧ (source god ∧ god ≠ element) ∧ ¬ (∀ x, through x → source x) := by
  exact ⟨⟨order, obedience, instrument⟩, ⟨author, fun same => distinctRoles (same ▸ author)⟩, fun transfer => distinctRoles (transfer element instrument)⟩

/-- IV.1. Usefully occupying oneself is commended because it displaces a harmful occupation, although the Master enumerates harmful as well as helpful exercises. SCTA pl-l4d1c5-d1e128. -/
theorem being_occupied_in_a_helpful_work_can_reduce_an_occasion_of_temptation_without_making_every_occupation_helpful {Exercise : Type}
    (rite destructive : Exercise)
    (occupies wholesome divertsFromEvil subverts : Exercise → Prop)
    (salutary : occupies rite ∧ wholesome rite)
    (occasion : ∀ e, occupies e → wholesome e → divertsFromEvil e)
    (harmful : occupies destructive ∧ subverts destructive)
    (opposed : ∀ e, subverts e → ¬ wholesome e) :
    (divertsFromEvil rite ∧ ¬ wholesome destructive) ∧ ¬ (∀ e, occupies e → wholesome e) := by
  have remedy := occasion rite salutary.1 salutary.2
  have danger := opposed destructive harmful.2
  exact ⟨⟨remedy, danger⟩, fun universal => danger (universal destructive harmful.1)⟩

/-- IV.2. Johns two groups receive different apostolic acts on the Masters account. The first case is accepted by Aquinas, the second explicitly disputed. SCTA pl-l4d2c6-d1e118, pl-l4d2c6-d1e121, pl-l4d2c6-d1e131, pl-l4d2c6-d1e143. -/
theorem lombard_assigns_baptism_to_the_uninstructed_disciples_and_hands_without_a_new_washing_to_the_believing_disciples_of_john {Person : Type}
    (uninstructed believer : Person)
    (johns knowsTrinity reliesOnJohn laterWashed hands receivesSpirit : Person → Prop)
    (first : johns uninstructed ∧ ¬ knowsTrinity uninstructed ∧ reliesOnJohn uninstructed)
    (second : johns believer ∧ knowsTrinity believer ∧ ¬ reliesOnJohn believer)
    (firstTreatment : ∀ p, johns p → ¬ knowsTrinity p → reliesOnJohn p → laterWashed p)
    (secondTreatment : ∀ p, johns p → knowsTrinity p → ¬ reliesOnJohn p → hands p ∧ ¬ laterWashed p)
    (apostolicGift : ∀ p, hands p → receivesSpirit p) :
    laterWashed uninstructed ∧ (hands believer ∧ receivesSpirit believer ∧ ¬ laterWashed believer) ∧ ¬ (∀ p, johns p → laterWashed p) := by
  have initial := firstTreatment uninstructed first.1 first.2.1 first.2.2
  have action := secondTreatment believer second.1 second.2.1 second.2.2
  exact ⟨initial, ⟨action.1, apostolicGift believer action.1, action.2⟩, fun all => action.2 (all believer second.1)⟩

/-- IV.1. Romans 4.9–11 identifies the order of Abrahams faith and its seal. The patristic wording transmitted as Augustine differs between the Master, Gratian and the direct Latin text. SCTA pl-l4d1c7-d1e118, pl-l4d1c9-d1e140. -/
theorem abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had {Stage : Type}
    (earlier later : Stage)
    (justByFaith circumcised sealed : Stage → Prop)
    (abraham : justByFaith earlier ∧ ¬ circumcised earlier)
    (laterRite : circumcised later)
    (sealingRule : ∀ s, circumcised s → justByFaith earlier → sealed s) :
    (justByFaith earlier ∧ ¬ circumcised earlier) ∧ (circumcised later ∧ sealed later) ∧ ¬ (∀ s, justByFaith s → circumcised s) := by
  exact ⟨abraham, ⟨laterRite, sealingRule later laterRite abraham.1⟩, fun necessary => abraham.2 (necessary earlier abraham.1)⟩

/-- IV.1. Bede assigns healing from original fault and expectant rest to those who had received the earlier remedy before the kingdom opened. SCTA pl-l4d1c7-d1e127, pl-l4d1c7-d1e137. -/
theorem bedes_expectant_rest_distinguishes_remission_from_immediate_entrance_into_heaven {Person : Type}
    (earlier : Person)
    (remedy cleansed rested awaiting entered : Person → Prop)
    (caseGiven : remedy earlier ∧ rested earlier)
    (healing : ∀ p, remedy p → cleansed p)
    (bosom : ∀ p, rested p → awaiting p)
    (hope : ∀ p, awaiting p → ¬ entered p) :
    (cleansed earlier ∧ rested earlier ∧ awaiting earlier ∧ ¬ entered earlier) ∧ ¬ (∀ p, cleansed p → entered p) := by
  have healed := healing earlier caseGiven.1
  have waiting := bosom earlier caseGiven.2
  have unopened := hope earlier waiting
  exact ⟨⟨healed, caseGiven.2, waiting, unopened⟩, fun automatic => unopened (automatic earlier healed)⟩

/-- IV.1. The preferred classification of women and of children before the institution supplies distinct subjects for the faith and good work of the remembered remedies. SCTA pl-l4d1c8-d1e118, pl-l4d1c8-d1e124. -/
theorem the_earlier_child_and_the_adult_woman_distinguish_parental_faith_and_ones_own_faith_from_personal_circumcision {Person : Type}
    (child adult : Person)
    (priorInstitution circumcised ownFaithWork parentalFaith remedy : Person → Prop)
    (earlierChild : ¬ priorInstitution child ∧ parentalFaith child)
    (ownCase : ownFaithWork adult ∧ ¬ circumcised adult)
    (ancient : ∀ p, parentalFaith p → remedy p)
    (adultFaith : ∀ p, ownFaithWork p → remedy p)
    (institution : ∀ p, circumcised p → priorInstitution p) :
    (parentalFaith child ∧ remedy child ∧ ¬ circumcised child) ∧ (ownFaithWork adult ∧ remedy adult ∧ ¬ circumcised adult) ∧ (∃ p, remedy p ∧ ¬ circumcised p) := by
  have childRemedy := ancient child earlierChild.2
  have noRite : ¬ circumcised child := fun rite => earlierChild.1 (institution child rite)
  have witness := a_remedy_before_circumcision_exceeds_the_later_rite child remedy circumcised priorInstitution childRemedy earlierChild.1 institution
  exact ⟨⟨earlierChild.2, childRemedy, noRite⟩, ⟨ownCase.1, adultFaith adult ownCase.1, ownCase.2⟩, witness⟩

/-- IV.1. The sign of Abrahams faith is also a test of obedience and a public distinguishing mark. In Abrahams own case the sealing of faith presupposes its prior existence. SCTA pl-l4d1c9-d1e118, pl-l4d1c9-d1e124. -/
theorem the_covenantal_mark_can_identify_a_people_and_manifest_obedience_without_producing_the_faith_it_marks {Stage : Type}
    (before after : Stage)
    (faith circumcised sealed obeys marked commanded : Stage → Prop)
    (prior : faith before ∧ ¬ circumcised before)
    (received : circumcised after)
    (mandate : commanded after)
    (sealingRule : ∀ s, circumcised s → faith before → sealed s)
    (test : ∀ s, commanded s → circumcised s → obeys s)
    (people : ∀ s, circumcised s → marked s) :
    (sealed after ∧ obeys after ∧ marked after) ∧ ¬ (∀ s, faith s → marked s ∧ circumcised s) := by
  have result := abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had before after faith circumcised sealed prior received sealingRule
  exact ⟨⟨result.2.1.2, test after mandate received, people after received⟩, fun all => result.2.2 (fun s believed => (all s believed).2)⟩

/-- IV.1. Lombard gives two reasons of fittingness for the bodily site of the sign, distinguished from his next argument about the stone and the eighth day. SCTA pl-l4d1c9-d1e131. -/
theorem the_site_of_an_earlier_disobedience_can_supply_a_reason_for_the_placement_of_a_later_sign_of_obedience {Part : Type}
    (site : Part)
    (disorderFelt receivedFromParents signifiesObedience remediesOriginal fittingCorrection fittingRemedy : Part → Prop)
    (fall : disorderFelt site)
    (origin : receivedFromParents site)
    (sign : signifiesObedience site ∧ remediesOriginal site)
    (correction : ∀ p, disorderFelt p → signifiesObedience p → fittingCorrection p)
    (remedial : ∀ p, receivedFromParents p → remediesOriginal p → fittingRemedy p) :
    fittingCorrection site ∧ fittingRemedy site := by
  exact ⟨correction site fall sign.1, remedial site origin sign.2⟩

/-- IV.1. The Master distinguishes remission, operative assistance and an increment in virtue. His example of Abraham concerns a recipient already justified, compared with a likewise just person approaching baptism. SCTA pl-l4d1c9-d1e140. -/
theorem lombard_allows_the_already_just_to_receive_increase_at_baptism_while_abraham_receives_a_seal {Rite : Type}
    (circ baptism : Rite)
    (remits assists alreadyJust sealOnly augments : Rite → Prop)
    (remission : remits circ ∧ remits baptism)
    (grace : ¬ assists circ ∧ assists baptism)
    (abraham : alreadyJust circ ∧ sealOnly circ)
    (christian : alreadyJust baptism)
    (sealingRule : ∀ r, sealOnly r → ¬ augments r)
    (fullness : ∀ r, alreadyJust r → assists r → augments r) :
    (remits circ ∧ remits baptism ∧ circ ≠ baptism) ∧ (alreadyJust circ ∧ sealOnly circ ∧ ¬ augments circ) ∧ (alreadyJust baptism ∧ augments baptism) ∧ ¬ (∀ r, remits r → assists r) := by
  have difference := equal_remission_in_two_rites_does_not_imply_equal_help_for_good_works circ baptism remits assists remission.1 remission.2 grace.1 grace.2
  exact ⟨⟨difference.1, difference.2.1, difference.2.2.1⟩, ⟨abraham.1, abraham.2, sealingRule circ abraham.2⟩, ⟨christian, fullness baptism christian grace.2⟩, difference.2.2.2⟩

/-- IV.1. Luke 10.33–34 supplies the bandage image; the Master applies it to sacramental remedies for inherited and actual sins. His Psalter gloss and Augustine distinguish the period of treatment from the time of complete health. SCTA pl-l4d1c1-d1e115. -/
theorem the_samaritans_bandages_can_remedy_present_wounds_without_making_the_bandages_the_state_of_complete_health {Wound Stage : Type}
    (inherited personal : Wound)
    (pilgrimage healed : Stage)
    (treated : Wound → Stage → Prop)
    (perfectHealth needsBandage : Stage → Prop)
    (wounds : treated inherited pilgrimage ∧ treated personal pilgrimage)
    (treatment : ∀ w t, treated w t → needsBandage t)
    (recovery : perfectHealth healed)
    (completion : ∀ t, perfectHealth t → ¬ needsBandage t) :
    ((treated inherited pilgrimage ∧ treated personal pilgrimage) ∧ needsBandage pilgrimage ∧ ¬ perfectHealth pilgrimage) ∧ (perfectHealth healed ∧ ¬ needsBandage healed) ∧ pilgrimage ≠ healed := by
  have care := treatment inherited pilgrimage wounds.1
  have finalHealth := completion healed recovery
  exact ⟨⟨wounds, care, fun done => completion pilgrimage done care⟩, ⟨recovery, finalHealth⟩, fun same => finalHealth (same ▸ care)⟩

/-- IV.1. The term sacrament may designate the sacred secret signified or the sacred thing used as sign. The opening limits the inquiry to the signifying use, which cannot be transferred to its referent simply by sharing the name. SCTA pl-l4d1c2-d1e115. -/
theorem a_sacramental_sign_can_name_a_sacred_reality_without_making_every_sacred_reality_a_sign_in_that_use {Thing : Type}
    (rite mystery : Thing)
    (signifies : Thing → Thing → Prop)
    (sacred : Thing → Prop)
    (visible : signifies rite mystery)
    (holy : sacred mystery)
    (atRest : ¬ (∃ x, signifies mystery x)) :
    (∃ x, signifies rite x ∧ sacred x) ∧ (sacred mystery ∧ ¬ (∃ x, signifies mystery x ∧ sacred x)) ∧ rite ≠ mystery := by
  have ordained : ∃ x, signifies rite x ∧ sacred x := ⟨mystery, visible, holy⟩
  refine ⟨ordained, ⟨holy, ?_⟩, ?_⟩
  · rintro ⟨x, sign, _⟩
    exact atRest ⟨x, sign⟩
  · intro same
    exact atRest ⟨mystery, same ▸ visible⟩

/-- IV.1. A specific legal purification after contact with the dead takes away the ritual impediment to temple entry. Its bodily efficacy is compatible with its lack of justifying efficacy. Numbers 19 and Hebrews 9 supply distinct premises. SCTA pl-l4d1c4-d1e124, pl-l4d1c4-d1e127. -/
theorem ritual_purification_can_restore_temple_access_while_the_purifying_rite_lacks_the_power_to_justify {Rite Stage : Type}
    (ashes : Rite)
    (defiled clean : Stage)
    (barredFromTemple mayEnter : Stage → Prop)
    (removedBy : Rite → Stage → Prop)
    (sacredSign broadSacrament strictSacrament justifies : Rite → Prop)
    (contamination : barredFromTemple defiled)
    (wash : removedBy ashes clean)
    (restores : ∀ r t, removedBy r t → mayEnter t)
    (bar : ∀ t, barredFromTemple t → ¬ mayEnter t)
    (figure : sacredSign ashes)
    (broadName : ∀ r, sacredSign r → broadSacrament r)
    (limited : ¬ justifies ashes)
    (efficacy : ∀ r, strictSacrament r → justifies r) :
    (¬ mayEnter defiled ∧ mayEnter clean) ∧ (broadSacrament ashes ∧ ¬ strictSacrament ashes) ∧ ¬ (∀ r t, removedBy r t → justifies r) := by
  have legal := a_figure_can_bear_the_broad_sacramental_name_without_meeting_the_strict_criterion ashes sacredSign broadSacrament strictSacrament justifies figure broadName limited efficacy
  exact ⟨⟨bar defiled contamination, restores ashes clean wash⟩, legal, fun every => limited (every ashes clean wash)⟩

/-- IV.1. Lombard expressly considers an ancient observance performed in faith and charity. The faith of the offerer does not convert the assigned ceremonial purpose of this sign into the cause of justification. SCTA pl-l4d1c4-d1e137. -/
theorem a_figure_offered_in_faith_need_not_itself_be_the_cause_of_the_offerers_justification {Person Rite : Type}
    (offerer : Person)
    (offering : Rite)
    (performs : Person → Rite → Prop)
    (faith charity : Person → Prop)
    (institutedToJustify causesJustification : Rite → Prop)
    (celebration : performs offerer offering)
    (disposition : faith offerer ∧ charity offerer)
    (purpose : ¬ institutedToJustify offering)
    (cause : ∀ r, causesJustification r → institutedToJustify r) :
    (∃ p r, performs p r ∧ faith p ∧ charity p ∧ ¬ causesJustification r) ∧ ¬ (∀ p r, performs p r → faith p → charity p → causesJustification r) := by
  have noCausation : ¬ causesJustification offering := fun h => purpose (cause offering h)
  exact ⟨⟨offerer, offering, celebration, disposition.1, disposition.2, noCausation⟩, fun rule => noCausation (rule offerer offering celebration disposition.1 disposition.2)⟩

/-- IV.2. Lombard names baptism as remedy and source of assisting grace, marriage as remedy only, and Eucharist and order as strengthening. The contrast distinguishes its two predicates. It makes no negative claim here about every other named sacrament. SCTA pl-l4d2c1-d1e115. -/
theorem marriage_is_a_remedy_in_lombards_classification_while_the_assisting_grace_attributed_to_baptism_has_a_distinct_scope {Rite : Type}
    (baptism marriage eucharist orders : Rite)
    (remedy assists strengthens : Rite → Prop)
    (baptismal : remedy baptism ∧ assists baptism)
    (marital : remedy marriage ∧ ¬ assists marriage)
    (support : strengthens eucharist ∧ strengthens orders) :
    (remedy marriage ∧ ¬ assists marriage) ∧ (remedy baptism ∧ assists baptism) ∧ (strengthens eucharist ∧ strengthens orders) ∧ ¬ (∀ r, remedy r → assists r) ∧ baptism ≠ marriage := by
  exact ⟨marital, baptismal, support, fun all => marital.2 (all marriage marital.1), fun same => marital.2 (same ▸ baptismal.2)⟩

/-- IV.2. The office of marriage precedes the Fall while its remedial use presupposes corruption. The survival of one institution across those stages does not move the remedial purpose back to the state of original integrity. SCTA pl-l4d2c1-d1e121. -/
theorem the_remedial_office_acquired_after_the_fall_does_not_make_the_original_institution_of_marriage_dependent_on_sin {Stage : Type}
    (innocence fallen : Stage)
    (office marriagePresent remedy corruption : Stage → Prop)
    (firstOffice : office innocence)
    (clear : ¬ corruption innocence)
    (need : ∀ t, remedy t → corruption t)
    (later : remedy fallen)
    (initial : ∀ t, office t → marriagePresent t)
    (laterPresence : ∀ t, remedy t → marriagePresent t) :
    (marriagePresent innocence ∧ ¬ remedy innocence) ∧ (marriagePresent fallen ∧ remedy fallen) ∧ ¬ (∀ t, marriagePresent t → remedy t) := by
  have stages := an_institution_can_acquire_a_remedial_end_after_its_original_office innocence fallen office remedy corruption firstOffice clear need later
  exact ⟨⟨initial innocence stages.1, stages.2.1⟩, ⟨laterPresence fallen stages.2.2, stages.2.2⟩, fun every => stages.2.1 (every innocence (initial innocence stages.1))⟩

/-- IV.2. The actual list in the text contains seven positions. After baptism it places confirmation and then the bread of blessing, which it explicitly identifies as Eucharist. SCTA pl-l4d2c1-d1e115. -/
theorem the_masters_list_places_confirmation_second_and_eucharist_third_among_the_seven_rites {Rite : Type}
    (baptism confirmation eucharist penance anointing orders marriage : Rite)
    (rites : List Rite)
    (enumeration : rites = [baptism, confirmation, eucharist, penance, anointing, orders, marriage])
    (distinct : confirmation ≠ eucharist) :
    List.length rites = 7 ∧ List.take 2 (List.drop 1 rites) = [confirmation, eucharist] ∧ List.take 2 (List.drop 1 rites) ≠ [eucharist, confirmation] := by
  subst rites
  simp [distinct]

/-- IV.2. The distinction enumerates the rites and then distributes the examples under different benefits. The occurrence of confirmation before Eucharist specifies list position; it does not erase the distinctions explicitly made among baptism, Eucharist, orders and marriage. SCTA pl-l4d2c1-d1e115. -/
theorem the_order_of_the_seven_rites_preserves_the_distinct_examples_of_remedy_and_strengthening {Rite : Type}
    (baptism confirmation eucharist penance anointing orders marriage : Rite)
    (rites : List Rite)
    (remedy assists strengthens : Rite → Prop)
    (enumeration : rites = [baptism, confirmation, eucharist, penance, anointing, orders, marriage])
    (distinct : confirmation ≠ eucharist)
    (baptismal : remedy baptism ∧ assists baptism)
    (marital : remedy marriage ∧ ¬ assists marriage)
    (support : strengthens eucharist ∧ strengthens orders) :
    (List.take 2 (List.drop 1 rites) = [confirmation, eucharist] ∧ List.take 2 (List.drop 1 rites) ≠ [eucharist, confirmation]) ∧ (remedy marriage ∧ ¬ assists marriage) ∧ (strengthens eucharist ∧ strengthens orders) ∧ ¬ (∀ r, remedy r → assists r) := by
  have sequence := the_masters_list_places_confirmation_second_and_eucharist_third_among_the_seven_rites baptism confirmation eucharist penance anointing orders marriage rites enumeration distinct
  have kinds := marriage_is_a_remedy_in_lombards_classification_while_the_assisting_grace_attributed_to_baptism_has_a_distinct_scope baptism marriage eucharist orders remedy assists strengthens baptismal marital support
  exact ⟨sequence.2,kinds.1,kinds.2.2.1,kinds.2.2.2.1⟩

/-- IV.1. The introductory description names words and things as constituents and lists water and oil as examples. At IV.3 and IV.7 the Master assigns water to washing and chrism to the signing of the baptized forehead. A common requirement of some determinate element and words does not make one material the element of every rite. SCTA pl-l4d1c5-d1e146. -/
theorem requiring_words_and_an_element_in_each_rite_does_not_require_the_same_element_in_baptism_and_confirmation {Rite Element : Type}
    (baptism confirmation : Rite)
    (water chrism : Element)
    (words :  Rite → Prop)
    (matter : Rite → Element)
    (rite : Rite → Prop)
    (baptismal : rite baptism)
    (confirming : rite confirmation)
    (required : ∀ r, rite r → words r)
    (waterAt : matter baptism = water)
    (chrismAt : matter confirmation = chrism)
    (different : water ≠ chrism) :
    (words baptism ∧ words confirmation ∧ matter baptism ≠ matter confirmation) ∧ (∀ r, rite r → (∃ x, matter r = x ∧ words r)) ∧ ¬ (∃ x, ∀ r, rite r → matter r = x) := by
  have differ : matter baptism ≠ matter confirmation := fun h => different (waterAt.symm.trans (h.trans chrismAt))
  refine ⟨⟨required baptism baptismal,required confirmation confirming,differ⟩,fun r use => ⟨matter r,rfl,required r use⟩,?_⟩
  rintro ⟨x,common⟩
  exact differ ((common baptism baptismal).trans (common confirmation confirming).symm)

/-- IV.1. Lombard lists a stone and gives its Christological interpretation. Hugh I.12.2 and Aquinas’s exposition distinguish the two biblical instances from the claim of universal material requirement. Neither the two instances nor their spiritual signification settles the instrument of an unreported occurrence. SCTA pl-l4d1c9-d1e118, pl-l4d1c9-d1e134. -/
theorem the_two_biblical_cases_of_a_stone_and_their_typology_leave_open_an_unreported_performance_with_a_different_instrument {Event Sign Reality : Type}
    (zipporah joshua other : Event)
    (rite : Sign)
    (present future : Reality)
    (signifies : Sign → Reality → Prop)
    (fulfilled : Reality → Prop)
    (first : other ≠ zipporah)
    (second : other ≠ joshua)
    (spiritual : signifies rite present)
    (bodily : signifies rite future)
    (now : fulfilled present)
    (awaited : ¬ fulfilled future) :
    (∃ x y, x ≠ y ∧ signifies rite x ∧ signifies rite y) ∧ (∃ usesStone : Event → Prop, usesStone zipporah ∧ usesStone joshua ∧ ¬ usesStone other) ∧ (∃ usesStone : Event → Prop, usesStone zipporah ∧ usesStone joshua ∧ usesStone other) := by
  have twoSigns := one_circumcision_can_figure_present_spiritual_and_future_bodily_healing rite present future signifies fulfilled spiritual bodily now awaited
  exact ⟨twoSigns,⟨fun e => e = zipporah ∨ e = joshua,Or.inl rfl,Or.inr rfl,fun h => h.elim first second⟩,⟨fun _ => True,True.intro,True.intro,True.intro⟩⟩

/-- IV.1. Lombard offers an analogy with the unbaptized and then conjectures a permission in danger. Hugh offers a different account: the precept binds those who reach the eighth day, while the still available earlier remedy can avail a child dying before it. Aquinas names and prefers this competing account in his exposition. SCTA pl-l4d1c10-d1e115, pl-l4d1c10-d1e118. -/
theorem the_rule_for_one_who_reaches_eight_days_and_the_earlier_remedy_give_different_accounts_of_a_child_who_dies_before_the_precept_falls_due {Child : Type}
    (infant : Child)
    (lastDay : Child → Nat)
    (received parentalFaith offerings : Child → Prop)
    (mastersAnalogy hughsAccount bound : Child → Prop)
    (early : lastDay infant < 8)
    (absence : ¬ received infant)
    (faith : parentalFaith infant)
    (offered : offerings infant)
    (scope : ∀ x, bound x → 8 ≤ lastDay x)
    (analogy : ∀ x, mastersAnalogy x → received x)
    (earlierRemedy : ∀ x, ¬ bound x → parentalFaith x → offerings x → hughsAccount x) :
    (¬ bound infant ∧ ¬ mastersAnalogy infant ∧ hughsAccount infant) ∧ ¬ (∀ x, hughsAccount x → received x) ∧ ¬ (∀ x, mastersAnalogy x ↔ hughsAccount x) := by
  have outside : ¬ bound infant := fun h => (Nat.not_le_of_lt early) (scope infant h)
  have first : ¬ mastersAnalogy infant := fun h => absence (analogy infant h)
  have second := earlierRemedy infant outside faith offered
  exact ⟨⟨outside,first,second⟩,fun all => absence (all infant second),fun same => first ((same infant).2 second)⟩

/-- IV.1. The Master conjectures a permission in a mortal emergency. The opposing account excludes anticipation yet accepts later performance after a missed day. Aquinas expressly distinguishes the force of the precept and validity of a delayed act, and compares the two alternatives in his commentary on the Sentences. SCTA pl-l4d1c10-d1e118. -/
theorem the_validity_of_a_late_observance_does_not_decide_the_masters_conjecture_about_acting_before_the_prescribed_day {Case : Type}
    (urgent late : Case)
    (ordinary early blameworthy received valid : Case → Prop)
    (day : Case → Nat)
    (exception : ¬ ordinary urgent)
    (acted : early urgent)
    (ordinaryRule : ∀ x, ordinary x → early x → blameworthy x)
    (permission : ∀ x, ¬ ordinary x → ¬ blameworthy x)
    (dayRule : ∀ x, early x ↔ day x < 8)
    (delayed : 8 < day late)
    (performed : received late)
    (laterEfficacy : ∀ x, received x → 8 < day x → valid x) :
    (early urgent ∧ ¬ blameworthy urgent ∧ ¬ (∀ x, early x → blameworthy x)) ∧ (8 < day late ∧ valid late ∧ ¬ early late) ∧ (∃ permitted : Case → Prop, permitted late ∧ ¬ permitted urgent ∧ (∀ x, permitted x → ¬ early x)) := by
  have rule := the_eighth_day_rule_leaves_the_hypothesis_of_an_emergency_exception_open urgent ordinary early blameworthy exception acted ordinaryRule permission
  have lateNotEarly : ¬ early late := fun h => (Nat.not_lt_of_ge (Nat.le_of_lt delayed)) ((dayRule late).1 h)
  refine ⟨⟨acted,permission urgent exception,rule.2⟩,⟨delayed,laterEfficacy late performed delayed,lateNotEarly⟩,?_⟩
  exact ⟨fun x => ¬ early x,lateNotEarly,fun h => h acted,fun _ h => h⟩

end Lombard
