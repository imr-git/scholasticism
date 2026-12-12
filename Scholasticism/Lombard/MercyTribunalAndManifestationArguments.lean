import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments
namespace Lombard

/-- IV.46.1. Mitigation of severity and termination in time are distinct. SCTA pl-l4d46c1-d1e164, pl-l4d46c1-d1e198, pl-l4d46c1-d1e201. -/
theorem punishment_less_than_desert_can_continue_without_final_release {Time : Type}
    (penalty : Time → Nat)
    (desert : Nat)
    (enduring : ∀ t, 0 < penalty t)
    (mitigated : ∀ t, penalty t < desert) :
    (∀ t, penalty t < desert) ∧ ¬ (∃ t, penalty t = 0) := by
  refine ⟨mitigated, ?_⟩
  rintro ⟨t, ends⟩
  have hp := enduring t
  omega

/-- IV.46.4. Strict mercy presupposes misery, whereas goodness extends to the beneficiary without misery. SCTA pl-l4d46c4-d1e121, pl-l4d46c4-d1e131, pl-l4d46c4-d1e140, pl-l4d46c4-d1e146. -/
theorem goodness_toward_one_without_misery_distinguishes_beneficence_from_relief {Person : Type}
    (angel : Person)
    (benefits inMisery relieved : Person → Prop)
    (gift : benefits angel)
    (heaven : ¬ inMisery angel)
    (properMercy : ∀ p, relieved p → inMisery p) :
    ∃ p, benefits p ∧ ¬ relieved p := by
  exact ⟨angel, gift, fun h => heaven (properMercy angel h)⟩

/-- IV.47.2. Paul provides the counterexample to a numerically exclusive reading of the seats. SCTA pl-l4d47c2-d1e115, pl-l4d47c2-d1e124, pl-l4d47c2-d1e127. -/
theorem pauls_place_among_the_judges_excludes_restriction_to_the_original_twelve {Person : Type}
    (paul : Person)
    (judges originalTwelve : Person → Prop)
    (promised : judges paul)
    (laterApostle : ¬ originalTwelve paul) :
    ¬ (∀ p, judges p → originalTwelve p) := by
  intro limit
  exact laterApostle (limit paul promised)

/-- IV.47.4. The return to the voice which raises everyone supplies both endpoints before the account of the gathering. SCTA pl-l4d47c4-d1e118, pl-l4d47c4-d1e130, pl-l4d47c4-d1e137, pl-l4d47c4-d1e158, pl-l4d47c4-d1e174. -/
theorem the_resurrection_call_precedes_the_ministerial_gathering_without_erasing_distinct_ends {Person : Type}
    (just unjust : Person)
    (hears rises toLife gathered : Person → Prop)
    (call : ∀ p, hears p)
    (power : ∀ p, hears p → rises p)
    (life : toLife just)
    (judicial : ¬ toLife unjust)
    (ministry : ∀ p, rises p → toLife p → gathered p) :
    (∃ p, rises p ∧ gathered p) ∧ (∃ p, rises p ∧ ¬ toLife p) := by
  have results := the_voice_that_raises_everyone_does_not_assign_everyone_the_same_end just unjust hears rises toLife call power life judicial
  exact ⟨⟨just, results.1 just, ministry just (results.1 just) life⟩, results.2.2⟩

/-- IV.47.5. Ruling out dominion over peers does not settle the proposed office across orders. SCTA pl-l4d47c5-d1e118, pl-l4d47c5-d1e127, pl-l4d47c5-d1e131, pl-l4d47c5-d1e134. -/
theorem ending_government_within_each_order_does_not_decide_cross_order_torment {Agent : Type}
    (demon human : Agent)
    (sameOrder governs : Agent → Agent → Prop)
    (separateOrders : ¬ sameOrder demon human)
    (endOfPeerRule : ∀ x y, sameOrder x y → ¬ governs x y)
    (hypothesis : governs demon human) :
    (∀ x y, sameOrder x y → ¬ governs x y) ∧ (∃ x y, ¬ sameOrder x y ∧ governs x y) := by
  exact ⟨endOfPeerRule, ⟨demon, human, separateOrders, hypothesis⟩⟩

/-- IV.48.2. The person formerly pierced can be seen glorified without appearing passible. SCTA pl-l4d48c2-d1e115, pl-l4d48c2-d1e118, pl-l4d48c2-d1e124, pl-l4d48c2-d1e137. -/
theorem recognition_of_the_crucified_does_not_require_seeing_him_in_his_former_weakness {Person : Type}
    (pierced judge : Person)
    (seen glorified presentlyWeak : Person → Prop)
    (identity : judge = pierced)
    (appearance : seen judge)
    (glory : glorified judge)
    (transformation : ∀ p, glorified p → ¬ presentlyWeak p) :
    seen pierced ∧ ¬ presentlyWeak pierced := by
  subst pierced
  exact ⟨appearance, transformation judge glory⟩

/-- IV.48.5. The blessed can have no need of a luminary that nevertheless continues to shine. SCTA pl-l4d48c5-d1e134, pl-l4d48c5-d1e155, pl-l4d48c5-d1e164, pl-l4d48c5-d1e192. -/
theorem the_absence_of_need_for_created_light_does_not_entail_its_extinction {Light : Type}
    (sun : Light)
    (shines needed : Light → Prop)
    (radiance : shines sun)
    (sufficientLight : ¬ needed sun) :
    ¬ (∀ x, ¬ needed x → ¬ shines x) := by
  intro extinction
  exact extinction sun sufficientLight radiance

/-- IV.46. One essence and different effects of the predicates. SCTA pl-l4d46c3-d1e115, pl-l4d46c3-d1e121, pl-l4d46c3-d1e124, pl-l4d46c3-d1e128, pl-l4d46c3-d1e131. -/
theorem justice_and_mercy_can_signify_one_essence_with_distinct_creaturely_effects {Name Essence Effect : Type}
    (justice mercy : Name)
    (divine : Essence)
    (signifies : Name → Essence)
    (effect : Name → Effect)
    (justEssence : signifies justice = divine)
    (mercifulEssence : signifies mercy = divine)
    (roles : effect justice ≠ effect mercy) :
    signifies justice = signifies mercy ∧ ¬ (∀ x y, signifies x = signifies y → effect x = effect y) := by
  have same := justEssence.trans mercifulEssence.symm
  exact ⟨same, fun identifies => roles (identifies justice mercy same)⟩

/-- IV.47. The instant of resurrection and the mode of the sentence. SCTA pl-l4d47c1-d1e118, pl-l4d47c1-d1e127, pl-l4d47c4-d1e164. -/
theorem instantaneous_resurrection_does_not_by_itself_fix_the_duration_of_judgment {Event : Type}
    (resurrection judgmentEvent : Event)
    (duration : Event → Nat)
    (instant : duration resurrection = 0)
    (alternative : 0 < duration judgmentEvent) :
    resurrection ≠ judgmentEvent ∧ ¬ (∀ e, duration e = duration resurrection) := by
  constructor
  · intro same
    have equalTimes := congrArg duration same
    omega
  · intro all
    have equalTimes := all judgmentEvent
    omega

/-- IV.48. Why the raising of bodies is attributed to the human form. SCTA pl-l4d48c3-d1e115, pl-l4d48c3-d1e118, pl-l4d48c3-d1e127, pl-l4d48c3-d1e137. -/
theorem ascribing_resurrection_to_christs_humanity_does_not_assign_it_the_same_vivifying_power {Nature : Type}
    (human divine : Nature)
    (attributedTo hasVivifyingPower : Nature → Prop)
    (meritAndVoice : attributedTo human)
    (source : hasVivifyingPower divine)
    (humanLimit : ¬ hasVivifyingPower human) :
    (∃ n, attributedTo n ∧ ¬ hasVivifyingPower n) ∧ human ≠ divine := by
  exact ⟨⟨human, meritAndVoice, humanLimit⟩, fun h => humanLimit (h ▸ source)⟩

/-- IV.48. The cited exposition interprets Jehoshaphat as the judgment of the Lord, challenging a localization from the name. SCTA pl-l4d48c4-d1e115. -/
theorem a_judgment_seat_in_the_air_excludes_its_placement_on_the_floor_of_the_valley {Place : Type}
    (seat valleyFloor : Place)
    (aerial : Place → Prop)
    (above : aerial seat)
    (ground : ¬ aerial valleyFloor) :
    seat ≠ valleyFloor := by
  intro same
  exact ground (same ▸ above)

/-- IV.46. Augustine tests a proposed finite interpretation against the parallel clauses of Matthew 25. SCTA pl-l4d46c1-d1e164. -/
theorem consistent_interpretation_of_eternal_in_matthew_links_the_duration_of_punishment_and_beatitude {Reading : Type}
    (punishment beatitude : Reading)
    (endless : Reading → Prop)
    (parallel : endless punishment ↔ endless beatitude)
    (life : endless beatitude) :
    endless punishment ∧ ¬ (¬ endless punishment ∧ endless beatitude) := by
  have penal := parallel.2 life
  exact ⟨penal, fun mixed => mixed.1 (parallel.2 mixed.2)⟩

/-- IV.47. Gregory gives distinct reasons for the two orders of the condemned within his fourfold division. SCTA pl-l4d47c3-d1e115. -/
theorem profession_without_works_and_open_infidelity_can_end_alike_under_different_forms_of_judgment {Person : Type}
    (professing openlyUnbelieving : Person)
    (professes lacksWorks publiclyCondemned reproved perishes : Person → Prop)
    (profession : professes professing)
    (neglect : lacksWorks professing)
    (examination : ∀ p, professes p → lacksWorks p → reproved p ∧ perishes p)
    (manifest : publiclyCondemned openlyUnbelieving)
    (antecedent : ∀ p, publiclyCondemned p → ¬ reproved p ∧ perishes p) :
    (reproved professing ∧ perishes professing) ∧ (¬ reproved openlyUnbelieving ∧ perishes openlyUnbelieving) ∧ ¬ (∀ p, perishes p → reproved p) := by
  have first := examination professing profession neglect
  have second := antecedent openlyUnbelieving manifest
  exact ⟨first, second, fun uniform => second.1 (uniform openlyUnbelieving second.2)⟩

/-- IV.46. Augustine’s discussion distinguishes judgment meaning present correction from the future discerning sentence. SCTA pl-l4d46c2-d1e124. -/
theorem the_final_separation_changes_the_disposition_of_the_two_orders_now_mixed {Time : Type}
    (present future : Time)
    (mixed separated : Time → Prop)
    (current : mixed present)
    (verdict : separated future)
    (opposition : ∀ t, separated t → ¬ mixed t) :
    ¬ mixed future ∧ present ≠ future := by
  have distinction := opposition future verdict
  exact ⟨distinction, fun same => distinction (same ▸ current)⟩

/-- IV.46. Augustine construes the Psalm either for vessels of mercy or as mercy within continuing judgment and invokes the parallel language of Matthew. SCTA pl-l4d46c1-d1e164, pl-l4d46c1-d1e198, pl-l4d46c1-d1e201. -/
theorem a_mitigation_of_enduring_punishment_is_compatible_with_the_parallel_eternity_of_judgment_and_life {Time Reading : Type}
    (punishment beatitude : Reading)
    (endless : Reading → Prop)
    (penalty : Time → Nat)
    (desert : Nat)
    (parallel : endless punishment ↔ endless beatitude)
    (life : endless beatitude)
    (endures : ∀ t, 0 < penalty t)
    (mercy : ∀ t, penalty t < desert) :
    endless punishment ∧ (∀ t, penalty t < desert) ∧ ¬ (∃ t, penalty t = 0) := by
  have duration := consistent_interpretation_of_eternal_in_matthew_links_the_duration_of_punishment_and_beatitude punishment beatitude endless parallel life
  have severity := punishment_less_than_desert_can_continue_without_final_release penalty desert endures mercy
  exact ⟨duration.1, severity⟩

/-- IV.46. The general essential-predication result of Book I supplies the equality within and across divine persons; the account of effects then explains the names. SCTA pl-l4d46c3-d1e115, pl-l4d46c3-d1e121, pl-l4d46c3-d1e124, pl-l4d46c3-d1e128, pl-l4d46c3-d1e131. -/
theorem justice_and_mercy_as_essential_predications_share_the_godhead_in_each_person_while_their_creaturely_descriptions_can_differ {Person Essence Effect : Type}
    (justiceTerm mercyTerm nature : Person → Essence)
    (divine : Essence)
    (judicialEffect mercifulEffect : Effect)
    (justEssential : ∀ p, justiceTerm p = nature p)
    (mercifulEssential : ∀ p, mercyTerm p = nature p)
    (common : ∀ p, nature p = divine)
    (difference : judicialEffect ≠ mercifulEffect) :
    (∀ p, justiceTerm p = mercyTerm p) ∧ (∀ p q, mercyTerm p = mercyTerm q) ∧ judicialEffect ≠ mercifulEffect := by
  have shared := two_singular_predicates_can_designate_one_essence_in_each_person justiceTerm mercyTerm nature divine justEssential mercifulEssential common
  exact ⟨shared.1, shared.2, difference⟩

/-- IV.46. The cited argument differentiates the narrower relief of misery and the wider use of goodness, or of mercy used broadly. SCTA pl-l4d46c4-d1e121, pl-l4d46c4-d1e131, pl-l4d46c4-d1e140, pl-l4d46c4-d1e146. -/
theorem the_heavens_depend_on_divine_governance_in_the_absence_of_misery_in_the_strict_sense_of_mercy {Recipient : Type}
    (heavenly : Recipient)
    (benefits miserable relieved governed : Recipient → Prop)
    (gift : benefits heavenly)
    (blessed : ¬ miserable heavenly)
    (properMercy : ∀ p, relieved p → miserable p)
    (dependence : governed heavenly) :
    (governed heavenly ∧ ¬ relieved heavenly) ∧ (∃ p, benefits p ∧ ¬ relieved p) := by
  have separation := goodness_toward_one_without_misery_distinguishes_beneficence_from_relief heavenly benefits miserable relieved gift blessed properMercy
  exact ⟨⟨dependence, fun help => blessed (properMercy heavenly help)⟩, separation⟩

/-- IV.46. The competing accounts agree about divine essence but distinguish the range of visible and invisible signs. SCTA pl-l4d46c5-d1e143. -/
theorem a_hidden_sign_of_equity_can_satisfy_the_second_schools_universal_claim_without_being_an_open_effect_of_equity {Work : Type}
    (work : Work)
    (openMercy openEquity equitySign : Work → Prop)
    (oneEssence : Prop)
    (unity : oneEssence)
    (clemency : openMercy work)
    (hidden : ¬ openEquity work)
    (signs : ∀ w, equitySign w) :
    (oneEssence ∧ ¬ (∀ w, openMercy w → openEquity w)) ∧ (equitySign work ∧ ¬ openEquity work) := by
  have appearances := hidden_equity_distinguishes_manifestation_from_divine_simplicity work openMercy openEquity oneEssence unity clemency hidden
  exact ⟨appearances, signs work, hidden⟩

/-- Gregory's four orders in IV.47 c.3. Examination is hearing the judge's
personal assessment in Gregory's restricted use of the term. -/
inductive FinalJudgmentOrder where
  | examinedAndReigns
  | examinedAndPerishes
  | unexaminedAndReigns
  | unexaminedAndPerishes

def hearingAndOutcome : FinalJudgmentOrder → Bool × Bool
  | .examinedAndReigns => (true, true)
  | .examinedAndPerishes => (true, false)
  | .unexaminedAndReigns => (false, true)
  | .unexaminedAndPerishes => (false, false)

def orderFromHearingAndOutcome : Bool × Bool → FinalJudgmentOrder
  | (true, true) => .examinedAndReigns
  | (true, false) => .examinedAndPerishes
  | (false, true) => .unexaminedAndReigns
  | (false, false) => .unexaminedAndPerishes

/-- IV.47. Each order is recovered from its two defining respects. SCTA pl-l4d47c3-d1e115, pl-l4d47c3-d1e130. -/
theorem the_four_reported_orders_are_exhausted_by_outcome_and_restricted_examination (order : FinalJudgmentOrder) :
    orderFromHearingAndOutcome (hearingAndOutcome order) = order := by
  cases order <;> rfl

/-- IV.47. Each combination actually occurs among Gregory's four descriptions. SCTA pl-l4d47c3-d1e115, pl-l4d47c3-d1e130. -/
theorem each_combination_of_restricted_examination_and_destiny_has_its_own_order (examined reigns : Bool) :
    ∃! order, hearingAndOutcome order = (examined, reigns) := by
  refine ⟨orderFromHearingAndOutcome (examined, reigns), ?_, ?_⟩
  · cases examined <;> cases reigns <;> rfl
  · intro other representation
    rw [← the_four_reported_orders_are_exhausted_by_outcome_and_restricted_examination other, representation]

/-- IV.47. Two interpretations of limited precedence satisfy the same prohibition on peer rule. SCTA pl-l4d47c5-d1e118, pl-l4d47c5-d1e127, pl-l4d47c5-d1e131, pl-l4d47c5-d1e134. -/
theorem the_end_of_all_peer_rule_has_models_with_and_without_a_cross_order_office :
    (∃ office : Bool → Bool → Prop, (∀ x, ¬ office x x) ∧ office false true) ∧
    (∃ office : Bool → Bool → Prop, (∀ x, ¬ office x x) ∧ ¬ office false true) := by
  constructor
  · refine ⟨fun x y => x = false ∧ y = true, ?_, rfl, rfl⟩
    intro x both
    cases x <;> simp_all
  · exact ⟨fun _ _ => False, fun _ impossible => impossible, fun impossible => impossible⟩

/-- IV.47. Gregory applies Revelation’s throne image in two ways. SCTA pl-l4d47c2-d1e143, pl-l4d47c2-d1e149, pl-l4d47c3-d1e130, pl-l4d47c3-d1e148, pl-l4d47c3-d1e158. -/
theorem the_promised_seat_of_a_saint_exercises_received_authority_while_the_sons_seat_manifests_his_equality {Person : Type}
    (christ saint : Person)
    (enthroned receivesAuthority manifestsEquality : Person → Prop)
    (victory : enthroned christ)
    (equalSon : manifestsEquality christ)
    (promise : enthroned saint)
    (commission : receivesAuthority saint)
    (creature : ¬ manifestsEquality saint) :
    (enthroned christ ∧ manifestsEquality christ) ∧ (enthroned saint ∧ receivesAuthority saint) ∧ ¬ (∀ p, enthroned p → manifestsEquality p) := by
  exact ⟨⟨victory, equalSon⟩, ⟨promise, commission⟩, fun all => creature (all saint promise)⟩

/-- IV.47. Two distinctions govern the reported account of fire at the advent. SCTA pl-l4d47c4-d1e146, pl-l4d47c4-d1e149, pl-l4d47c4-d1e152, pl-l4d47c4-d1e158. -/
theorem the_worlds_changed_appearance_and_the_selective_purification_of_the_saints_do_not_entail_universal_destruction {Stage Substance Form Person : Type}
    (before after : Stage)
    (worldMatter : Stage → Substance)
    (worldForm : Stage → Form)
    (saint : Person)
    (needsPurging disturbed : Person → Prop)
    (persistence : worldMatter before = worldMatter after)
    (change : worldForm before ≠ worldForm after)
    (cleansed : ¬ needsPurging saint)
    (exception : ∀ p, ¬ needsPurging p → ¬ disturbed p) :
    (worldMatter before = worldMatter after ∧ before ≠ after) ∧ (∃ p, ¬ disturbed p) := by
  exact ⟨⟨persistence, fun same => change (congrArg worldForm same)⟩, ⟨saint, exception saint cleansed⟩⟩

/-- IV.48. The theological rule governing special attribution in III.37 is applied to the Son. SCTA pl-l4d48c2-d1e124, pl-l4d48c2-d1e137. -/
theorem the_common_divine_judgment_and_the_unique_visible_humanity_distinguish_who_acts_from_who_appears {Person Work : Type}
    (father son spirit : Person)
    (lastJudgment : Work)
    (acts named : Person → Work → Prop)
    (visible : Person → Prop)
    (distinct : father ≠ son)
    (commonAct : acts father lastJudgment ∧ acts son lastJudgment)
    (third : acts spirit lastJudgment)
    (specialName : named son lastJudgment)
    (appearing : visible son)
    (unique : ∀ p, visible p → p = son) :
    (named son lastJudgment ∧ ¬ (∀ p, acts p lastJudgment → p = son)) ∧ (visible son ∧ ¬ visible father) ∧ acts spirit lastJudgment := by
  have attribution := appropriating_remission_to_the_spirit_does_not_confine_its_operation_to_him father son lastJudgment acts named distinct commonAct specialName
  exact ⟨⟨attribution.1, attribution.2.2⟩, ⟨appearing, fun seen => distinct (unique father seen)⟩, third⟩

/-- IV.48. The sustained distinction in Augustine supplies distinct grounds of attribution and power. SCTA pl-l4d48c3-d1e115, pl-l4d48c3-d1e118, pl-l4d48c3-d1e127, pl-l4d48c3-d1e137. -/
theorem the_passion_and_the_human_voice_ground_two_attributions_without_making_the_human_nature_the_source_of_life {Nature : Type}
    (human divine : Nature)
    (attributed power passion voice : Nature → Prop)
    (passionIn : passion human)
    (utterance : voice human)
    (economic : ∀ n, passion n → voice n → attributed n)
    (divinePower : power divine)
    (limit : ¬ power human) :
    (attributed human ∧ passion human ∧ voice human) ∧ human ≠ divine := by
  have humanReference := economic human passionIn utterance
  have natures := ascribing_resurrection_to_christs_humanity_does_not_assign_it_the_same_vivifying_power human divine attributed power humanReference divinePower limit
  exact ⟨⟨humanReference, passionIn, utterance⟩, natures.2⟩

/-- IV.48. Three temporal descriptions distinguish an eclipse beforehand, a greater light at the advent and restored radiance afterward. SCTA pl-l4d48c5-d1e115, pl-l4d48c5-d1e121, pl-l4d48c5-d1e127, pl-l4d48c5-d1e134, pl-l4d48c5-d1e146. -/
theorem an_eclipse_before_the_advent_and_being_outshone_at_the_advent_differ_in_both_time_and_cause {Stage : Type}
    (before arrival after : Stage)
    (eclipsed outshone shines withoutNight : Stage → Prop)
    (preceding : eclipsed before)
    (greater : outshone arrival)
    (maintained : ¬ eclipsed arrival)
    (restored : shines after)
    (continuous : withoutNight after) :
    before ≠ arrival ∧ (outshone arrival ∧ ¬ eclipsed arrival) ∧ (shines after ∧ withoutNight after) := by
  exact ⟨fun same => maintained (same ▸ preceding), ⟨greater, maintained⟩, restored, continuous⟩

/-- IV.48. The alternative on the cessation of rising and setting is distinct from the question about the use remaining. SCTA pl-l4d48c5-d1e155, pl-l4d48c5-d1e164, pl-l4d48c5-d1e173, pl-l4d48c5-d1e176, pl-l4d48c5-d1e186, pl-l4d48c5-d1e192, pl-l4d48c5-d1e195. -/
theorem the_second_reading_of_isaiah_allows_a_luminary_to_shine_without_setting_or_serving_the_blessed_as_their_light {Light : Type}
    (sun : Light)
    (shines needed sets : Light → Prop)
    (radiance : shines sun)
    (divineLight : ¬ needed sun)
    (station : ¬ sets sun) :
    (shines sun ∧ ¬ sets sun) ∧ ¬ (∀ x, ¬ needed x → ¬ shines x) := by
  have reading := the_absence_of_need_for_created_light_does_not_entail_its_extinction sun shines needed radiance divineLight
  exact ⟨⟨radiance, station⟩, reading⟩

/-- IV.46. Lombard answers the temporal contrast between mercy here and judgment hereafter by distinguishing acts distinctive of each period from acts confined to it. SCTA pl-l4d46c1-d1e124, pl-l4d46c1-d1e201. -/
theorem the_distribution_of_mercy_and_judgment_over_the_two_periods_does_not_exclude_mercy_in_future_judgment {Stage Act : Type}
    (now after : Stage)
    (call openJudgment relief : Act)
    (occursAt : Act → Stage → Prop)
    (merciful judicial : Act → Prop)
    (calling : occursAt call now)
    (callEnds : ¬ occursAt call after)
    (mercy : merciful call)
    (sentence : occursAt openJudgment after)
    (verdict : judicial openJudgment)
    (aid : occursAt relief after)
    (mitigation : merciful relief) :
    (occursAt call now ∧ merciful call ∧ ¬ occursAt call after) ∧ (occursAt openJudgment after ∧ judicial openJudgment) ∧ now ≠ after ∧ ¬ (∀ a, merciful a → ¬ occursAt a after) := by
  refine ⟨⟨calling, mercy, callEnds⟩, ⟨sentence, verdict⟩, ?_, ?_⟩
  · intro same
    exact callEnds (same ▸ calling)
  · exact fun exclusion => exclusion relief mitigation aid

/-- IV.46. The clause in which mercy is absent supports the objection under a single undifferentiated reading. The reply gives distinct conditions for full deliverance and mercy by mitigation. SCTA pl-l4d46c1-d1e134, pl-l4d46c1-d1e201. -/
theorem the_truth_of_the_verdict_and_the_absence_of_release_do_not_exclude_mitigating_mercy {Time : Type}
    (occasion : Time)
    (penalty : Time → Nat)
    (desert : Nat)
    (delivered mercyByRelief trueVerdict : Time → Prop)
    (enduring : ∀ t, 0 < penalty t)
    (mitigated : ∀ t, penalty t < desert)
    (release : ∀ t, delivered t → penalty t = 0)
    (leniency : ∀ t, penalty t < desert → mercyByRelief t)
    (justice : trueVerdict occasion) :
    trueVerdict occasion ∧ ¬ delivered occasion ∧ mercyByRelief occasion ∧ ¬ (∀ t, ¬ delivered t → ¬ mercyByRelief t) := by
  obtain ⟨lighter, noEnd⟩ := punishment_less_than_desert_can_continue_without_final_release penalty desert enduring mitigated
  have unreleased : ¬ delivered occasion := fun h => noEnd ⟨occasion, release occasion h⟩
  have relief := leniency occasion (lighter occasion)
  exact ⟨justice, unreleased, relief, fun exclude => exclude occasion unreleased relief⟩

/-- IV.46. Cassiodorus says that mercy and piety are always attached to divine judgment. Lombard applies the universal to punishment of the wicked as an objection to restricting mercy. SCTA pl-l4d46c1-d1e146. -/
theorem cassiodorus_on_mercy_in_every_divine_judgment_includes_the_punishment_of_the_wicked {Act : Type}
    (sentence : Act)
    (divineJudgment punishesWicked just merciful pious : Act → Prop)
    (caseData : punishesWicked sentence)
    (judicial : ∀ a, punishesWicked a → divineJudgment a)
    (justice : ∀ a, divineJudgment a → just a)
    (cassiodorus : ∀ a, divineJudgment a → merciful a ∧ pious a) :
    (∀ a, punishesWicked a → just a ∧ merciful a ∧ pious a) ∧ ¬ (∀ a, punishesWicked a → ¬ merciful a) := by
  have application : ∀ a, punishesWicked a → just a ∧ merciful a ∧ pious a := fun a penalty => ⟨justice a (judicial a penalty), cassiodorus a (judicial a penalty)⟩
  exact ⟨application, fun excluded => excluded sentence caseData (application sentence caseData).2.1⟩

/-- IV.46. Cassiodorus combines a disjunction about the exercise of divine power with two directions of inseparability. Neither direction alone suffices for an arbitrary work. SCTA pl-l4d46c1-d1e158. -/
theorem the_alternatives_of_mercy_and_judgment_together_with_their_inseparability_apply_both_to_every_divine_work {Work : Type}
    (divineWork mercy equitableJudgment : Work → Prop)
    (alternatives : ∀ w, divineWork w → mercy w ∨ equitableJudgment w)
    (withJustice : ∀ w, divineWork w → mercy w → equitableJudgment w)
    (withMercy : ∀ w, divineWork w → equitableJudgment w → mercy w) :
    ∀ w, divineWork w → mercy w ∧ equitableJudgment w := by
  intro w work
  rcases alternatives w work with m | j
  · exact ⟨m, withJustice w work m⟩
  · exact ⟨withMercy w work j, j⟩

/-- IV.46. Augustine distinguishes the two advents by what each manifests. Lombards Psalm commentary explicitly places both mercy and truth in every work even if their presence is not manifest to us. SCTA pl-l4d46c5-d1e124. -/
theorem the_two_advents_can_display_different_aspects_while_each_work_contains_both_mercy_and_equity {Work : Type}
    (first second : Work)
    (divineWork mercy equity showsMercy showsEquity : Work → Prop)
    (advents : divineWork first ∧ divineWork second)
    (display : showsMercy first ∧ showsEquity second)
    (alternatives : ∀ w, divineWork w → mercy w ∨ equity w)
    (withEquity : ∀ w, divineWork w → mercy w → equity w)
    (withMercy : ∀ w, divineWork w → equity w → mercy w) :
    (showsMercy first ∧ equity first) ∧ (showsEquity second ∧ mercy second) ∧ (∀ w, divineWork w → mercy w ∧ equity w) ∧ (∀ w, divineWork w → ¬ showsEquity w → ¬ (equity w → showsEquity w)) := by
  have both := the_alternatives_of_mercy_and_judgment_together_with_their_inseparability_apply_both_to_every_divine_work divineWork mercy equity alternatives withEquity withMercy
  exact ⟨⟨display.1, (both first advents.1).2⟩, ⟨display.2, (both second advents.2).1⟩, both, fun w work hidden isVisible => hidden (isVisible (both w work).2)⟩

/-- IV.46. In the alternate reading the ways are described from the human side. Avoiding evil and doing good classify the good merits and are referred to justice and mercy respectively. SCTA pl-l4d46c5-d1e124. -/
theorem ways_of_approaching_god_classify_human_merits_under_justice_in_avoiding_evil_or_mercy_in_doing_good {Deed : Type}
    (meritorious avoidsEvil doesGood belongsToJustice belongsToMercy : Deed → Prop)
    (rangeOfMerit : ∀ d, meritorious d → avoidsEvil d ∨ doesGood d)
    (regardingEvil : ∀ d, avoidsEvil d → belongsToJustice d)
    (regardingGood : ∀ d, doesGood d → belongsToMercy d) :
    (∀ d, meritorious d → belongsToJustice d ∨ belongsToMercy d) ∧ (∀ d, meritorious d → ¬ belongsToJustice d → doesGood d ∧ belongsToMercy d) := by
  have coverage : ∀ d, meritorious d → belongsToJustice d ∨ belongsToMercy d := fun d m => (rangeOfMerit d m).elim (fun h => Or.inl (regardingEvil d h)) (fun h => Or.inr (regardingGood d h))
  refine ⟨coverage, ?_⟩
  intro d m noJustice
  rcases rangeOfMerit d m with avoid | act
  · exact False.elim (noJustice (regardingEvil d avoid))
  · exact ⟨act, regardingGood d act⟩

/-- IV.46. From the collective covering of works by the two types of effect the distributive claim about the concurrence of both does not follow. The first schools divided cases supply counterinstances. SCTA pl-l4d46c5-d1e133. -/
theorem covering_all_works_by_just_or_merciful_effects_does_not_yet_give_both_effects_in_each {Work : Type}
    (lenient punitive : Work)
    (divineWork mercifulEffect justEffect : Work → Prop)
    (works : divineWork lenient ∧ divineWork punitive)
    (cover : ∀ w, divineWork w → mercifulEffect w ∨ justEffect w)
    (firstCase : ¬ justEffect lenient)
    (secondCase : ¬ mercifulEffect punitive) :
    (mercifulEffect lenient ∧ justEffect punitive) ∧ lenient ≠ punitive ∧ ¬ (∀ w, divineWork w → mercifulEffect w ∧ justEffect w) := by
  have mercy : mercifulEffect lenient := (cover lenient works.1).elim (fun h => h) (fun h => False.elim (firstCase h))
  have justice : justEffect punitive := (cover punitive works.2).elim (fun h => False.elim (secondCase h)) (fun h => h)
  exact ⟨⟨mercy, justice⟩, (fun same => secondCase (same ▸ mercy)), fun all => firstCase (all lenient works.1).2⟩

/-- IV.46. The first school construes the adverbs justly and mercifully from the acting will, while denying that the two creaturely effects concur in every case. SCTA pl-l4d46c5-d1e140. -/
theorem the_first_schools_universal_adverbs_can_hold_of_every_work_with_differentiated_effects {Work : Type}
    (lenient punitive : Work)
    (divineWork mercifulEffect justEffect fromJustWill fromMercifulWill : Work → Prop)
    (works : divineWork lenient ∧ divineWork punitive)
    (cover : ∀ w, divineWork w → mercifulEffect w ∨ justEffect w)
    (firstCase : ¬ justEffect lenient)
    (secondCase : ¬ mercifulEffect punitive)
    (oneWill : ∀ w, divineWork w → fromJustWill w ∧ fromMercifulWill w) :
    (∀ w, divineWork w → fromJustWill w ∧ fromMercifulWill w) ∧ (mercifulEffect lenient ∧ justEffect punitive) ∧ ¬ (∀ w, divineWork w → mercifulEffect w ∧ justEffect w) := by
  have examples := covering_all_works_by_just_or_merciful_effects_does_not_yet_give_both_effects_in_each lenient punitive divineWork mercifulEffect justEffect works cover firstCase secondCase
  exact ⟨oneWill, examples.1, examples.2.2⟩

/-- IV.46. The second school allows both directions in which one feature is manifest and the other hidden. Having either sign or effect in every work does not imply equal visibility of the two. SCTA pl-l4d46c5-d1e143. -/
theorem justice_sometimes_manifest_with_clemency_hidden_completes_the_second_schools_reciprocal_case {Work : Type}
    (lenient punitive : Work)
    (openMercy openEquity mercySign equitySign : Work → Prop)
    (oneEssence : Prop)
    (unity : oneEssence)
    (firstCase : openMercy lenient ∧ ¬ openEquity lenient)
    (secondCase : openEquity punitive ∧ ¬ openMercy punitive)
    (signs : ∀ w, mercySign w ∧ equitySign w) :
    (equitySign lenient ∧ ¬ openEquity lenient) ∧ (mercySign punitive ∧ ¬ openMercy punitive) ∧ ¬ (∀ w, openMercy w ↔ openEquity w) := by
  have obscureEquity := a_hidden_sign_of_equity_can_satisfy_the_second_schools_universal_claim_without_being_an_open_effect_of_equity lenient openMercy openEquity equitySign oneEssence unity firstCase.1 firstCase.2 (fun w => (signs w).2)
  have obscureMercy := a_hidden_sign_of_equity_can_satisfy_the_second_schools_universal_claim_without_being_an_open_effect_of_equity punitive openEquity openMercy mercySign oneEssence unity secondCase.1 secondCase.2 (fun w => (signs w).1)
  exact ⟨obscureEquity.2, obscureMercy.2, fun agreement => obscureEquity.2.2 ((agreement lenient).1 firstCase.1)⟩

/-- IV.46. Augustine gives purification, admonition to conversion, and the blindness of the contemptuous as purposes of hidden judgment. The distinctions prevent identification of present discipline with the final adverse sentence. SCTA pl-l4d46c2-d1e115. -/
theorem the_punishment_classified_as_hidden_judgment_can_prepare_for_conversion_without_being_a_final_adverse_sentence {Case : Type}
    (corrected hardened : Case)
    (disciplined movedToConversion contempt blinded finallyCondemned : Case → Prop)
    (correction : disciplined corrected ∧ movedToConversion corrected)
    (conversion : ∀ c, movedToConversion c → ¬ finallyCondemned c)
    (discipline : disciplined hardened ∧ contempt hardened)
    (obstinacy : ∀ c, disciplined c → contempt c → blinded c) :
    (disciplined corrected ∧ ¬ finallyCondemned corrected) ∧ (disciplined hardened ∧ blinded hardened) ∧ ¬ (∀ c, disciplined c → finallyCondemned c) := by
  have spared := conversion corrected correction.2
  have blind := obstinacy hardened discipline.1 discipline.2
  exact ⟨⟨correction.1, spared⟩, ⟨discipline.1, blind⟩, fun all => spared (all corrected correction.1)⟩

/-- IV.46. The opponents apply James 2:13 to the very bad. To exclude every relief they use the additional reading of judgment without mercy as ruling out a penalty below desert. The implication can be tested in either direction. SCTA pl-l4d46c1-d1e118. -/
theorem the_objection_from_james_excludes_every_abated_penalty_only_if_judgment_without_mercy_excludes_even_relief {Person : Type}
    (veryBad withheldHumanMercy judgedWithoutMercy experiencesRelief : Person → Prop)
    (caseRestriction : ∀ p, veryBad p → withheldHumanMercy p)
    (james : ∀ p, withheldHumanMercy p → judgedWithoutMercy p) :
    ((∀ p, judgedWithoutMercy p → ¬ experiencesRelief p) → (∀ p, veryBad p → ¬ experiencesRelief p)) ∧ ((∃ p, veryBad p ∧ experiencesRelief p) → ¬ (∀ p, judgedWithoutMercy p → ¬ experiencesRelief p)) := by
  constructor
  · intro excludes p wicked
    exact excludes p (james p (caseRestriction p wicked))
  · rintro ⟨p,wicked,relief⟩ excludes
    exact excludes p (james p (caseRestriction p wicked)) relief

/-- IV.46. In the first response, the unmerciful person’s failure grounds a judgment of condemnation. In the second, the kind of mercy withheld is delivery from that judgment. A diminished penalty can satisfy both limits while saving release is absent. SCTA pl-l4d46c1-d1e118, pl-l4d46c1-d1e201. -/
theorem the_two_answers_to_james_distinguish_the_unmerciful_recipient_from_the_kind_of_mercy_withheld {Time Person : Type}
    (subject : Person)
    (judgmentOf : Person → Time)
    (penalty : Time → Nat)
    (desert : Nat)
    (delivered mercyByRelief trueVerdict : Time → Prop)
    (unmerciful condemnedForLack : Person → Prop)
    (lack : unmerciful subject)
    (firstReading : ∀ p, unmerciful p → condemnedForLack p)
    (sentence : condemnedForLack subject → trueVerdict (judgmentOf subject))
    (enduring : ∀ t, 0 < penalty t)
    (mitigated : ∀ t, penalty t < desert)
    (release : ∀ t, delivered t → penalty t = 0)
    (leniency : ∀ t, penalty t < desert → mercyByRelief t) :
    (unmerciful subject ∧ condemnedForLack subject) ∧ (trueVerdict (judgmentOf subject) ∧ ¬ delivered (judgmentOf subject) ∧ mercyByRelief (judgmentOf subject)) ∧ ¬ (∀ p, unmerciful p → ¬ mercyByRelief (judgmentOf p)) := by
  have adverse := firstReading subject lack
  have effects := the_truth_of_the_verdict_and_the_absence_of_release_do_not_exclude_mitigating_mercy (judgmentOf subject) penalty desert delivered mercyByRelief trueVerdict enduring mitigated release leniency (sentence adverse)
  exact ⟨⟨lack,adverse⟩,⟨effects.1,effects.2.1,effects.2.2.1⟩,fun all => all subject lack effects.2.2.1⟩

/-- IV.46. Augustine’s conditional concession of mitigation at certain intervals is weaker than a penalty reduced at every moment. Continuing condemnation excludes any time after the verdict has ended. The examples quantify over the possible intervals without assuming that mitigation in fact occurs. SCTA pl-l4d46c1-d1e164, pl-l4d46c1-d1e198. -/
theorem an_interval_of_reduced_suffering_while_the_verdict_remains_does_not_require_a_reduction_at_every_time {Time : Type}
    (relieved other : Time)
    (penalty : Time → Nat)
    (desert : Nat)
    (underVerdict : Time → Prop)
    (lessAtInterval : penalty relieved < desert)
    (unabated : penalty other = desert)
    (throughout : ∀ t, underVerdict t)
    (enduring : ∀ t, 0 < penalty t) :
    (∃ t, underVerdict t ∧ penalty t < desert) ∧ (¬ (∀ t, penalty t < desert)) ∧ (¬ (∃ t, ¬ underVerdict t)) ∧ (¬ (∃ t, penalty t = 0)) ∧ relieved ≠ other := by
  refine ⟨⟨relieved,throughout relieved,lessAtInterval⟩,?_,?_,?_,?_⟩
  · intro always
    have here := always other
    omega
  · rintro ⟨t,ended⟩
    exact ended (throughout t)
  · rintro ⟨t,ended⟩
    have remains := enduring t
    omega
  · intro same
    have contradiction := same ▸ lessAtInterval
    omega

/-- IV.47. The editors suggest Matthew 18:34 as an allusion. Its parable names the tormentors. In the Rusch interlinear the recipients can be Romans or infernal ministers. The persistence of the sentence does not identify the recipients. SCTA pl-l4d47c5-d1e115. -/
theorem the_parables_enduring_penalty_leaves_the_identity_of_the_tormentors_open_between_the_two_interlinear_readings {Reading Agent Stage : Type}
    (historical infernal : Reading)
    (roman minister : Agent)
    (owner : Reading → Agent)
    (punished : Reading → Stage → Prop)
    (delivered : Reading → Agent → Prop)
    (distinctAgents : roman ≠ minister)
    (first : owner historical = roman)
    (second : owner infernal = minister)
    (delivery : ∀ r, delivered r (owner r))
    (endures : ∀ r t, punished r t) :
    (delivered historical roman ∧ delivered infernal minister) ∧ (historical ≠ infernal ∧ (∀ t, punished historical t ↔ punished infernal t)) ∧ ¬ (∀ r, (∀ t, punished r t) → owner r = minister) := by
  have h := delivery historical
  have i := delivery infernal
  rw [first] at h
  rw [second] at i
  have different : historical ≠ infernal := fun eq => distinctAgents (first.symm.trans ((congrArg owner eq).trans second))
  exact ⟨⟨h,i⟩,⟨different,fun t => ⟨fun _ => endures infernal t,fun _ => endures historical t⟩⟩,fun all => distinctAgents (first.symm.trans (all historical (endures historical)))⟩

/-- IV.47. Both accounts make the punishment depend on divine power. The first transfers the absence of a created minister from the case of fallen spirits to that of human beings. Retaining divine power for both does not effect that transfer. SCTA pl-l4d47c5-d1e127, pl-l4d47c5-d1e131, pl-l4d47c5-d1e134. -/
theorem the_two_reported_modes_of_punishment_keep_divine_power_in_common_while_differing_about_a_created_minister {Recipient Minister : Type}
    (fallen human : Recipient)
    (agent : Minister)
    (divine : Recipient → Prop)
    (mediates : Minister → Recipient → Prop)
    (immediate : Recipient → Prop)
    (work : divine fallen ∧ divine human)
    (direct : ∀ x, immediate x ↔ (divine x ∧ ¬ (∃ m, mediates m x)))
    (demonCase : ¬ (∃ m, mediates m fallen)) :
    immediate fallen ∧ ((∀ x y, immediate x → divine y → immediate y) → ¬ (∃ m, mediates m human)) ∧ (mediates agent human → (divine human ∧ ¬ immediate human) ∧ ¬ (∀ x y, immediate x → divine y → immediate y)) := by
  have firstCase := (direct fallen).mpr ⟨work.1,demonCase⟩
  refine ⟨firstCase,fun transfer => ((direct human).mp (transfer fallen human firstCase work.2)).2,?_⟩
  intro office
  have notImmediate : ¬ immediate human := fun h => ((direct human).mp h).2 ⟨agent,office⟩
  exact ⟨⟨work.2,notImmediate⟩,fun transfer => notImmediate (transfer fallen human firstCase work.2)⟩

/-- IV.47. IV.47 returns to the former offices in II.6 c.4. There was a superior and a subject in each class while the world lasted. A continuing cross-order office does not entail the survival of even one extinguished peer relation. SCTA pl-l4d47c5-d1e118, pl-l4d47c5-d1e131, pl-l4d47c5-d1e134. -/
theorem the_end_of_the_three_present_peer_offices_excludes_their_persistence_even_on_the_reading_that_retains_a_cross_order_ministry {Person Order Stage : Type}
    (demon human : Person)
    (present final : Stage)
    (kind : Person → Order)
    (governs : Stage → Person → Person → Prop)
    (instances : ∀ k, ∃ x y, kind x = k ∧ kind y = k ∧ governs present x y)
    (strict : ∀ x, ¬ governs present x x)
    (peerEnd : ∀ x y, kind x = kind y → ¬ governs final x y)
    (office : governs final demon human) :
    (∀ k, ∃ x y, kind x = k ∧ kind y = k ∧ x ≠ y ∧ governs present x y ∧ ¬ governs final x y) ∧ kind demon ≠ kind human ∧ (¬ (∀ x y, governs present x y → governs final x y) ∧ ¬ (∀ x y, ¬ governs final x y)) := by
  have before := the_three_present_orders_attest_distinct_superiors_and_subjects_without_perpetuating_any_case_of_peer_rule (kind demon) present final kind governs instances strict peerEnd
  exact ⟨before.1,before.2.2.2 demon human office,before.2.2.1,fun finalVacancy => finalVacancy demon human office⟩

/-- IV.48. The named valley and the place opposite the Ascension can belong to the same district while the proposed earthly seat and the gloss’s aerial seat remain distinct. The judge’s position is distinguished from the place or condition of the judged. SCTA pl-l4d48c4-d1e115. -/
theorem a_seat_facing_the_place_of_ascent_can_be_near_the_named_valley_without_standing_on_its_floor {Place : Type}
    (seat floor summit : Place)
    (aerial : Place → Prop)
    (faces inVicinity : Place → Place → Prop)
    (above : aerial seat)
    (ground : ¬ aerial floor)
    (opposite : faces seat summit)
    (beside : inVicinity floor summit)
    (region : ∀ x y, faces x y → inVicinity x y) :
    (inVicinity seat summit ∧ inVicinity floor summit ∧ seat ≠ floor) ∧ ¬ (∀ x y, inVicinity x summit → inVicinity y summit → x = y) := by
  have separate := a_judgment_seat_in_the_air_excludes_its_placement_on_the_floor_of_the_valley seat floor aerial above ground
  have nearby := region seat summit opposite
  exact ⟨⟨nearby,beside,separate⟩,fun collapse => separate (collapse seat floor nearby beside)⟩

/-- IV.48. The gloss restricts the descent into the valley understood as condemnation to the wicked and assigns the righteous a meeting with Christ in the clouds. These outcomes are compatible with the universal summons in IV.43, taken up again in IV.47. SCTA pl-l4d48c4-d1e115. -/
theorem the_valley_as_condemnation_and_the_meeting_in_the_clouds_distinguish_two_outcomes_of_the_common_summons {Person : Type}
    (just unjust : Person)
    (hears rises toLife descends meets : Person → Prop)
    (call : ∀ p, hears p)
    (power : ∀ p, hears p → rises p)
    (life : toLife just)
    (judicial : ¬ toLife unjust)
    (lower : ∀ p, rises p → ¬ toLife p → descends p)
    (higher : ∀ p, rises p → toLife p → meets p ∧ ¬ descends p) :
    (rises just ∧ meets just ∧ ¬ descends just) ∧ (rises unjust ∧ descends unjust) ∧ ¬ (∀ p, rises p → descends p) := by
  have ends := the_voice_that_raises_everyone_does_not_assign_everyone_the_same_end just unjust hears rises toLife call power life judicial
  have righteous := higher just (ends.1 just) life
  have condemned := lower unjust (ends.1 unjust) judicial
  exact ⟨⟨ends.1 just,righteous⟩,⟨ends.1 unjust,condemned⟩,fun uniform => righteous.2 (uniform just (ends.1 just))⟩

/-- IV.48. Matthew 24:30 foretells the appearance of a sign. The gloss’s identification of this sign as the cross carried ahead of the judge has a separate warrant. Chrysostom compares a royal entry announced by bearers of the standards. SCTA pl-l4d48c4-d1e115. -/
theorem the_sign_announcing_the_judges_arrival_and_its_identification_as_the_cross_rest_on_distinct_testimonies {Reading Sign : Type}
    (bare gloss : Reading)
    (cross other : Sign)
    (token : Reading → Sign)
    (appears heralded : Reading → Prop)
    (announcedBy : Sign → Prop)
    (gospel : appears bare ∧ appears gloss)
    (bareCase : token bare = other)
    (difference : other ≠ cross)
    (identified : token gloss = cross)
    (standard : announcedBy cross)
    (royal : ∀ r, appears r → announcedBy (token r) → heralded r) :
    (appears gloss ∧ token gloss = cross ∧ heralded gloss) ∧ ¬ (∀ r, appears r → token r = cross) := by
  have carried : announcedBy (token gloss) := identified ▸ standard
  have announces := royal gloss gospel.2 carried
  exact ⟨⟨gospel.2,identified,announces⟩,fun inferred => difference (bareCase.symm.trans (inferred bare gospel.1))⟩

end Lombard
