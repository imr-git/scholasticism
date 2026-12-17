import Scholasticism.Lombard.ObjectMotiveAndVoluntarinessArguments
namespace Lombard

/-- II.42.1 §§1–4. SCTA pl-l2d42c1-d1e108, pl-l2d42c1-d1e111, pl-l2d42c1-d1e114, pl-l2d42c1-d1e118, pl-l2d42c1-d1e121, pl-l2d42c1-d1e124, pl-l2d42c1-d1e127. Counting by contempt on the one-transgression account. -/
theorem distinct_stages_and_commands_can_concern_one_transgression {Stage Contempt Fault Command : Type}
    (intent execution : Stage)
    (contempt : Stage → Contempt)
    (offense : Stage → Fault)
    (constitutes : Contempt → Fault)
    (prohibition : Stage → Command)
    (distinctStages : intent ≠ execution)
    (twoPrecepts : prohibition intent ≠ prohibition execution)
    (commonGround : contempt intent = contempt execution)
    (counting : ∀ a, offense a = constitutes (contempt a)) :
    (intent ≠ execution ∧ prohibition intent ≠ prohibition execution) ∧ offense intent = offense execution := by
  exact ⟨⟨distinctStages, twoPrecepts⟩, (counting intent).trans ((congrArg constitutes commonGround).trans (counting execution).symm)⟩

/-- II.42.2–3. SCTA pl-l2d42c2-d1e108, pl-l2d42c2-d1e111, pl-l2d42c2-d1e114, pl-l2d42c3-d1e108. A witness to liability persisting after the act. -/
theorem a_completed_fault_can_persist_as_liability_after_the_act_ceases {Offense : Type}
    (deed : Offense)
    (committed occurring repented liable : Offense → Prop)
    (history : committed deed)
    (ended : ¬ occurring deed)
    (unrepented : ¬ repented deed)
    (retention : ∀ x, committed x → ¬ repented x → liable x) :
    liable deed ∧ ¬ (∀ x, liable x → occurring x) := by
  have obligation := retention deed history unrepented
  exact ⟨obligation, fun together => ended (together deed obligation)⟩

/-- II.42.6–7. SCTA pl-l2d42c6-d1e108, pl-l2d42c7-d1e108. A capital vice can mediate causal ancestry. -/
theorem capital_vices_can_mediate_the_origin_of_particular_faults {Vice : Type}
    (pride fault : Vice)
    (capital : Vice → Prop)
    (origin : Vice → Vice → Prop)
    (mediator : ∃ v, capital v ∧ origin v fault)
    (rooted : ∀ v, capital v → origin pride v)
    (ancestry : ∀ x y z, origin x y → origin y z → origin x z) :
    origin pride fault := by
  obtain ⟨v, cv, vf⟩ := mediator
  exact ancestry pride v fault (rooted v cv) vf

/-- II.42.7–8. SCTA pl-l2d42c7-d1e116, pl-l2d42c8-d1e105. The two Augustinian examples instantiate opposite causal orders in distinct individuals. -/
theorem opposite_motivations_supply_distinct_witnesses_to_each_root_claim {Person Vice : Type}
    (a b : Person)
    (pride greed : Vice)
    (origin : Person → Vice → Vice → Prop)
    (wealthForRank : origin a pride greed)
    (rankForWealth : origin b greed pride)
    (differentMotive : ¬ origin a greed pride) :
    (∃ p, origin p pride greed) ∧ (∃ p, origin p greed pride) ∧ a ≠ b := by
  exact ⟨⟨a, wealthForRank⟩, ⟨b, rankForWealth⟩, fun eq => differentMotive (eq ▸ rankForWealth)⟩

/-- II.43 §§1–5. SCTA pl-l2d43c1-d1e123. A counterexample under the extensive definition. -/
theorem a_converted_obstinate_person_disproves_universal_irremissibility_in_the_broad_sense {Person : Type}
    (convert : Person)
    (obstinate converted remitted broadSense : Person → Prop)
    (past : obstinate convert)
    (turning : converted convert)
    (firstSchool : ∀ p, obstinate p → broadSense p)
    (pardon : ∀ p, converted p → remitted p) :
    ∃ p, broadSense p ∧ remitted p := by
  exact ⟨convert, firstSchool convert past, pardon convert turning⟩

/-- II.43 §§6–9. SCTA pl-l2d43c1-d1e137, pl-l2d43c1-d1e141, pl-l2d43c1-d1e144, pl-l2d43c1-d1e147, pl-l2d43c1-d1e150. Prayer on the ordinary epistemic rule and the exception of extraordinary revelation. -/
theorem a_living_sinner_with_an_open_future_is_an_object_of_prayer {Person : Type}
    (sinner : Person)
    (living disclosed mayTurn judgeFinal prayFor : Person → Prop)
    (alive : living sinner)
    (ordinary : ¬ disclosed sinner)
    (patience : ∀ p, living p → mayTurn p)
    (limit : ∀ p, judgeFinal p → disclosed p ∨ ¬ mayTurn p)
    (prayer : ∀ p, mayTurn p → ¬ judgeFinal p → prayFor p) :
    ¬ judgeFinal sinner ∧ prayFor sinner := by
  have possible := patience sinner alive
  have withhold : ¬ judgeFinal sinner := fun h => (limit sinner h).elim ordinary (fun closed => closed possible)
  exact ⟨withhold, prayer sinner possible withhold⟩

/-- II.43 §11 explicitly recalls I.34.3–4. SCTA pl-l2d43c1-d1e153, pl-l2d43c1-d1e158, pl-l2d43c1-d1e162. Weakness and ignorance concern one divine reality under different appropriations. -/
theorem distinct_appropriations_of_offenses_preserve_the_one_divine_perfection {Name Person Reality : Type}
    (power wisdom : Name)
    (father son : Person)
    (god : Reality)
    (denotes : Name → Reality)
    (toPerson : Name → Person)
    (essential : Name → Prop)
    (injured : Reality → Prop)
    (names : power ≠ wisdom)
    (strongName : essential power)
    (wiseName : essential wisdom)
    (simplicity : ∀ n, essential n → denotes n = god)
    (paternal : toPerson power = father)
    (filial : toPerson wisdom = son)
    (persons : father ≠ son)
    (againstPower : injured (denotes power)) :
    injured (denotes wisdom) ∧ toPerson power ≠ toPerson wisdom := by
  have common := distinct_appropriations_of_power_and_wisdom_signify_one_perfection power wisdom father son god denotes toPerson essential names strongName wiseName simplicity paternal filial persons
  exact ⟨common.1 ▸ againstPower, common.2⟩

/-- II.42 cc.7–8. The four species of pride prompt the question how a universal root claim ranges over kinds of faults. SCTA pl-l2d42c7-d1e113, pl-l2d42c8-d1e105. -/
theorem two_roots_can_reach_every_kind_of_fault_through_different_occurrences {Fault Kind : Type}
    (kind : Fault → Kind)
    (fromPride fromGreed : Fault → Prop)
    (prideRange : ∀ k, ∃ f, kind f = k ∧ fromPride f)
    (greedRange : ∀ k, ∃ f, kind f = k ∧ fromGreed f)
    (different : ∃ f, fromPride f ∧ ¬ fromGreed f) :
    (∀ k, (∃ f, kind f = k ∧ fromPride f) ∧ (∃ f, kind f = k ∧ fromGreed f)) ∧ ¬ (∀ f, fromPride f → fromGreed f) := by
  refine ⟨fun k => ⟨prideRange k, greedRange k⟩, ?_⟩
  obtain ⟨f, proud, other⟩ := different
  exact fun all => other (all f proud)

/-- II.43 c.1 §5. The second school locates the irremissible case in obstinacy accompanied by impenitence. SCTA pl-l2d43c1-d1e126. -/
theorem the_stricter_school_requires_final_impenitence_for_its_inference_about_ineffectual_intercession {Person : Type}
    (subject : Person)
    (obstinate finallyImpenitent pardoned aidedTowardPardon : Person → Prop)
    (hardness : obstinate subject)
    (finality : finallyImpenitent subject)
    (account : ∀ p, obstinate p → finallyImpenitent p → ¬ pardoned p)
    (benefit : ∀ p, aidedTowardPardon p → pardoned p) :
    ¬ pardoned subject ∧ ¬ aidedTowardPardon subject := by
  have excluded := account subject hardness finality
  exact ⟨excluded, fun aided => excluded (benefit subject aided)⟩

/-- II.42. Augustine proposes two senses of delictum and also notes broad interchangeable usage. SCTA pl-l2d42c5-d1e111. -/
theorem the_omission_and_ignorance_readings_of_delict_can_classify_the_same_case_differently {Fault : Type}
    (knowingOmission unknowingCommission : Fault)
    (omission ignorant : Fault → Prop)
    (omitted : omission knowingOmission)
    (deliberate : ¬ ignorant knowingOmission)
    (committed : ¬ omission unknowingCommission)
    (unaware : ignorant unknowingCommission) :
    knowingOmission ≠ unknowingCommission ∧ ¬ (∀ f, omission f → ignorant f) ∧ ¬ (∀ f, ignorant f → omission f) := by
  exact ⟨fun same => committed (same ▸ omitted), fun first => deliberate (first knowingOmission omitted), fun second => committed (second unknowingCommission unaware)⟩

/-- II.42. The Psalm divides mortal wrongdoing according to its disordered motives. Fear directed to the right object need not supply either motive. SCTA pl-l2d42c4-d1e108. -/
theorem the_psalmic_division_of_mortal_faults_leaves_room_for_a_rightly_ordered_fear {Case : Type}
    (reverence : Case)
    (mortal fears wrongfulFear wrongfulDesire : Case → Prop)
    (division : ∀ x, mortal x → wrongfulFear x ∨ wrongfulDesire x)
    (rightFear : fears reverence ∧ ¬ wrongfulFear reverence)
    (rightDesire : ¬ wrongfulDesire reverence) :
    (fears reverence ∧ ¬ mortal reverence) ∧ ¬ (∀ x, fears x → mortal x) := by
  have innocent : ¬ mortal reverence := fun h => (division reverence h).elim rightFear.2 rightDesire
  exact ⟨⟨rightFear.1, innocent⟩, fun rule => innocent (rule reverence rightFear.1)⟩

/-- II.42. Jerome derives word and work from prior thought. If the same intention is carried into both, its motive is common and their expressive modes still differ. This is a conditional comparison of modes. SCTA pl-l2d42c4-d1e111. SCTA pl-l2d42c4-d1e114. -/
theorem speech_and_deed_proceeding_from_one_intention_can_share_a_motive_while_differing_in_mode {Occurrence Motive Mode : Type}
    (thought utterance deed : Occurrence)
    (speechMode deedMode : Mode)
    (motive : Occurrence → Motive)
    (mode : Occurrence → Mode)
    (expresses : Occurrence → Occurrence → Prop)
    (common : expresses utterance thought ∧ expresses deed thought)
    (retained : ∀ x t, expresses x t → motive x = motive t)
    (word : mode utterance = speechMode)
    (act : mode deed = deedMode)
    (distinctModes : speechMode ≠ deedMode) :
    motive utterance = motive deed ∧ mode utterance ≠ mode deed ∧ ¬ (∀ x y, motive x = motive y → mode x = mode y) := by
  have same := (retained utterance thought common.1).trans (retained deed thought common.2).symm
  have different : mode utterance ≠ mode deed := fun eq => distinctModes (word.symm.trans (eq.trans act))
  exact ⟨same, different, fun rule => different (rule utterance deed same)⟩

/-- II.42. Two of Lombard’s own examples distinguish the party offended from the expressive mode of an offense. SCTA pl-l2d42c4-d1e118. -/
theorem perjury_and_unworthy_sacramental_participation_can_offend_against_god_in_different_modes {Offense Party Mode : Type}
    (perjury abuse : Offense)
    (god : Party)
    (speech deed : Mode)
    (party : Offense → Party)
    (mode : Offense → Mode)
    (profanesName usurpsSacred : Offense → Prop)
    (oath : profanesName perjury)
    (participation : usurpsSacred abuse)
    (sacred : ∀ x, profanesName x ∨ usurpsSacred x → party x = god)
    (word : mode perjury = speech)
    (action : mode abuse = deed)
    (distinctModes : speech ≠ deed) :
    (party perjury = god ∧ party abuse = god) ∧ mode perjury ≠ mode abuse ∧ ¬ (∀ x y, party x = party y → mode x = mode y) := by
  have p := sacred perjury (Or.inl oath)
  have q := sacred abuse (Or.inr participation)
  have diff : mode perjury ≠ mode abuse := fun h => distinctModes (word.symm.trans (h.trans action))
  exact ⟨⟨p, q⟩, diff, fun r => diff (r perjury abuse (p.trans q.symm))⟩

/-- II.42. Lazarus on the fourth day figures an established custom. A recurring disposition can span actions, each of which has its own expression. SCTA pl-l2d42c4-d1e118. -/
theorem a_habit_can_persist_across_different_occurrences_each_of_which_has_a_mode_of_expression {Occurrence Habit Mode : Type}
    (first later : Occurrence)
    (custom : Habit)
    (expressiveMode : Mode)
    (mode : Occurrence → Mode)
    (enacts : Occurrence → Habit → Prop)
    (before : Occurrence → Occurrence → Prop)
    (earlier : before first later)
    (strictOrder : ∀ x, ¬ before x x)
    (repeated : enacts first custom ∧ enacts later custom)
    (manifest : mode later = expressiveMode) :
    (∃ x, x ≠ later ∧ enacts x custom) ∧ (enacts later custom ∧ mode later = expressiveMode) ∧ ¬ (∀ x y, enacts x custom → enacts y custom → x = y) := by
  have distinct : first ≠ later := fun h => strictOrder later (h ▸ earlier)
  exact ⟨⟨first, distinct, repeated.1⟩, ⟨repeated.2, manifest⟩, fun h => distinct (h first later repeated.1 repeated.2)⟩

/-- II.42. John 8:34 in Augustine’s tractate leads to a distinction between a crime and every sin. The Master specifies temporary liability and the absence of the debt of perpetual death for a venial fault. SCTA pl-l2d42c3-d1e108. -/
theorem the_temporal_liability_of_a_venial_fault_excludes_both_freedom_from_any_debt_and_liability_to_eternal_death {Fault Debt : Type}
    (light grave : Fault)
    (temporal eternal : Debt)
    (owes : Fault → Debt → Prop)
    (venial mortal : Fault → Prop)
    (lesser : venial light)
    (greater : mortal grave)
    (lesserMeasure : ∀ f, venial f → owes f temporal ∧ ¬ owes f eternal)
    (greaterMeasure : ∀ f, mortal f → owes f eternal) :
    (owes light temporal ∧ ¬ owes light eternal ∧ owes grave eternal) ∧ (light ≠ grave ∧ temporal ≠ eternal) ∧ ¬ (∀ f, (∃ d, owes f d) → owes f eternal) := by
  have limited := lesserMeasure light lesser
  have full := greaterMeasure grave greater
  have faults : light ≠ grave := fun eq => limited.2 (eq.symm ▸ full)
  have debts : temporal ≠ eternal := fun eq => limited.2 (eq ▸ limited.1)
  exact ⟨⟨limited.1,limited.2,full⟩,⟨faults,debts⟩,fun all => limited.2 (all light ⟨temporal,limited.1⟩)⟩

/-- II.42. Gregory distinguishes attributing a gift to oneself in origin from conceding the giver but claiming antecedent deserts. His first two Pauline witnesses are 1 Corinthians 4:7 and Ephesians 2:8–9. SCTA pl-l2d42c7-d1e113. -/
theorem gregorys_two_pauline_witnesses_distinguish_claiming_to_produce_a_gift_from_claiming_to_have_earned_it {Claim : Type}
    (selfOrigin earnedGift : Claim)
    (recognizesGiver assertsOwnDesert reportsSelfOrigin proud : Claim → Prop)
    (firstOrigin : reportsSelfOrigin selfOrigin)
    (exclusion : ∀ c, reportsSelfOrigin c → ¬ recognizesGiver c)
    (acknowledges : recognizesGiver earnedGift)
    (merit : assertsOwnDesert earnedGift)
    (firstMark : ∀ c, reportsSelfOrigin c → proud c)
    (secondMark : ∀ c, recognizesGiver c → assertsOwnDesert c → proud c) :
    (proud selfOrigin ∧ ¬ recognizesGiver selfOrigin ∧ proud earnedGift ∧ recognizesGiver earnedGift ∧ selfOrigin ≠ earnedGift) ∧ ¬ (∀ c, proud c → ¬ recognizesGiver c) := by
  have denial := exclusion selfOrigin firstOrigin
  have second := secondMark earnedGift acknowledges merit
  exact ⟨⟨firstMark selfOrigin firstOrigin,denial,second,acknowledges,fun eq => denial (eq.symm ▸ acknowledges)⟩,fun all => all earnedGift second acknowledges⟩

/-- II.42. Gregory illustrates a boast about an absent gift by Laodicea, and a comparative claim about a present good by the Pharisee despising the publican. The two defects concern possession and exclusivity respectively. SCTA pl-l2d42c7-d1e113. -/
theorem laodiceas_unpossessed_riches_and_the_pharisees_claim_to_singular_excellence_test_different_forms_of_pride {Person Good : Type}
    (speaker pharisee other : Person)
    (riches discipline : Good)
    (has claims : Person → Good → Prop)
    (looksDownOn : Person → Person → Prop)
    (claimsExclusive : Person → Good → Prop)
    (boast : claims speaker riches)
    (poverty : ¬ has speaker riches)
    (own : has pharisee discipline)
    (exclusive : claimsExclusive pharisee discipline)
    (contempt : looksDownOn pharisee other)
    (neighbor : pharisee ≠ other) :
    (claims speaker riches ∧ ¬ has speaker riches) ∧ (has pharisee discipline ∧ claimsExclusive pharisee discipline ∧ (∃ p, p ≠ pharisee ∧ looksDownOn pharisee p)) ∧ ¬ (∀ p g, claimsExclusive p g → ¬ has p g) := by
  have witness : ∃ p, p ≠ pharisee ∧ looksDownOn pharisee p := ⟨other,Ne.symm neighbor,contempt⟩
  exact ⟨⟨boast,poverty⟩,⟨own,exclusive,witness⟩,fun rule => rule pharisee discipline exclusive own⟩

/-- II.43. Matthew 12:32 and 1 John 5:16 are distinct textual data. The author’s later rule for a living person concerns the possibility of repentance and the ordinary absence of knowledge of a final state. SCTA pl-l2d43c1-d1e141 and pl-l2d43c1-d1e147. SCTA pl-l2d43c1-d1e108. -/
theorem the_absence_of_an_instruction_to_pray_in_john_does_not_settle_the_final_condition_of_a_living_person {Person : Type}
    (sinner : Person)
    (living disclosed mayTurn judgeFinal prayFor explicitlyEnjoined : Person → Prop)
    (alive : living sinner)
    (ordinary : ¬ disclosed sinner)
    (patience : ∀ p, living p → mayTurn p)
    (limit : ∀ p, judgeFinal p → disclosed p ∨ ¬ mayTurn p)
    (intercession : ∀ p, mayTurn p → ¬ judgeFinal p → prayFor p)
    (noSpecificInstruction : ¬ explicitlyEnjoined sinner) :
    (¬ explicitlyEnjoined sinner ∧ ¬ judgeFinal sinner ∧ prayFor sinner) ∧ ¬ (∀ p, ¬ explicitlyEnjoined p → ¬ prayFor p) := by
  have livingCase := a_living_sinner_with_an_open_future_is_an_object_of_prayer sinner living disclosed mayTurn judgeFinal prayFor alive ordinary patience limit intercession
  exact ⟨⟨noSpecificInstruction,livingCase.1,livingCase.2⟩,fun rule => rule sinner noSpecificInstruction livingCase.2⟩

/-- II.43. Ambrose I.3.54 contrasts an error prompted by the visible humanity with a denial of the Spirit’s dignity and an attribution to Beelzebub. His own closing argument makes denial of the one Spirit touch Father and Son also. SCTA pl-l2d43c1-d1e153. -/
theorem ambroses_explanation_of_blasphemy_distinguishes_mistaking_christs_visible_humanity_from_ascribing_the_spirits_work_to_beelzebub {Case : Type}
    (mistaken denier : Case)
    (misjudgesHumanity denigratesSpirit creditsBeelzebub fullSacrilege excludedWhilePersisting deniesFatherAndSon : Case → Prop)
    (first : misjudgesHumanity mistaken)
    (openPardon : ∀ p, misjudgesHumanity p → ¬ excludedWhilePersisting p)
    (denial : denigratesSpirit denier)
    (attribution : creditsBeelzebub denier)
    (ambrose : ∀ p, denigratesSpirit p → creditsBeelzebub p → fullSacrilege p)
    (impediment : ∀ p, fullSacrilege p → excludedWhilePersisting p)
    (oneSpirit : ∀ p, denigratesSpirit p → deniesFatherAndSon p) :
    (¬ excludedWhilePersisting mistaken ∧ fullSacrilege denier ∧ excludedWhilePersisting denier ∧ mistaken ≠ denier) ∧ deniesFatherAndSon denier := by
  have openCase := openPardon mistaken first
  have grave := ambrose denier denial attribution
  have exclusion := impediment denier grave
  exact ⟨⟨openCase,grave,exclusion,fun eq => openCase (eq.symm ▸ exclusion)⟩,oneSpirit denier denial⟩

/-- II.43. Lombard compares a knowing attribution to Beelzebub with Augustine’s envy against reconciling grace. Augustine calls his reading tentative and later adds persistence to death. A past stance alone does not settle that condition. SCTA pl-l2d43c1-d1e158. -/
theorem attributing_a_known_work_of_grace_to_beelzebub_can_meet_augustines_description_without_yet_proving_final_impenitence {Person : Type}
    (person : Person)
    (knowsWork misattributes enviesGrace opposesBrotherhood earlierObstinate repentsBeforeDeath finallyImpenitent : Person → Prop)
    (knowledge : knowsWork person)
    (charge : misattributes person)
    (concord : ∀ p, knowsWork p → misattributes p → enviesGrace p ∧ opposesBrotherhood p)
    (classification : ∀ p, enviesGrace p → opposesBrotherhood p → earlierObstinate p)
    (conversion : repentsBeforeDeath person)
    (finality : ∀ p, finallyImpenitent p → ¬ repentsBeforeDeath p) :
    (enviesGrace person ∧ opposesBrotherhood person ∧ earlierObstinate person ∧ ¬ finallyImpenitent person) ∧ ¬ (∀ p, earlierObstinate p → finallyImpenitent p) := by
  have fit := concord person knowledge charge
  have earlier := classification person fit.1 fit.2
  have limit := repentance_excludes_final_impenitence person earlierObstinate repentsBeforeDeath finallyImpenitent earlier conversion finality
  exact ⟨⟨fit.1,fit.2,earlier,fun h => finality person h conversion⟩,limit⟩

/-- II.43. Quaracchi I, p. 537 and both searchable Lombard editions transmit exhortatio. The independent Ambrose I.3.54 reads exoratio. A request for pardon and an exhortation addressed to someone are distinct acts, and an unsuccessful request was still made. SCTA pl-l2d43c1-d1e153. -/
theorem a_failed_petition_for_pardon_and_the_absence_of_an_exhortation_do_not_have_the_same_object {Person Act : Type}
    (penitent minister : Person)
    (petition exhortation : Act)
    (asksForPardon urgesToSeekPardon : Act → Prop)
    (performedBy : Act → Person → Prop)
    (obtainsPardon : Act → Prop)
    (request : asksForPardon petition)
    (prayer : performedBy petition penitent)
    (failed : ¬ obtainsPardon petition)
    (admonition : urgesToSeekPardon exhortation)
    (address : performedBy exhortation minister)
    (distinctSpeech : ¬ urgesToSeekPardon petition) :
    (petition ≠ exhortation ∧ performedBy petition penitent ∧ performedBy exhortation minister) ∧ ¬ (∀ x, asksForPardon x → obtainsPardon x) ∧ ¬ (∀ x, asksForPardon x → urgesToSeekPardon x) := by
  have distinct : petition ≠ exhortation := fun eq => distinctSpeech (eq.symm ▸ admonition)
  exact ⟨⟨distinct,prayer,address⟩,fun rule => failed (rule petition request),fun rule => distinctSpeech (rule petition request)⟩

/-- II.43. The Latin renders Cain’s complaint in terms of his guilt and pardon. A punishment exceeding what someone can bear can be expressed without excluding pardon. The Master adds a theological interpretation concerning the infinite goodness of God. SCTA pl-l2d43c1-d1e114. -/
theorem the_two_readings_of_cains_complaint_identify_different_obstacles_and_only_one_supplies_the_comparison_with_divine_pardon {Reading : Type}
    (pardon burden : Reading)
    (reportsExcess excludesPardon exceedsStrength forbidsHope : Reading → Prop)
    (latin : reportsExcess pardon ∧ excludesPardon pardon)
    (penalty : reportsExcess burden ∧ exceedsStrength burden)
    (openCase : ¬ excludesPardon burden)
    (pardonReading : ∀ r, excludesPardon r → forbidsHope r) :
    (reportsExcess pardon ∧ forbidsHope pardon) ∧ (reportsExcess burden ∧ exceedsStrength burden) ∧ pardon ≠ burden ∧ ¬ (∀ r, reportsExcess r → excludesPardon r) := by
  have noHope := pardonReading pardon latin.2
  exact ⟨⟨latin.1,noHope⟩,penalty,(fun same => openCase (same ▸ latin.2)),fun all => openCase (all burden penalty.1)⟩

/-- II.43. The first reported explanation distinguishes losing hope of mercy from abusing patience and resting in a settled intention to adhere to evil. The Master’s Romans gloss gives both the denial of justice and the injury to hope in mercy. SCTA pl-l2d43c1-d1e114. -/
theorem despair_and_presumptuous_persistence_can_both_block_repentance_for_opposed_reasons {Person : Type}
    (despairing presuming : Person)
    (requestsMercy trustsPardon plansToPersist repents expectsImpunity : Person → Prop)
    (despair : ¬ trustsPardon despairing)
    (turning : ∀ x, repents x → requestsMercy x)
    (expects : ∀ x, requestsMercy x → trustsPardon x)
    (presumption : expectsImpunity presuming ∧ plansToPersist presuming)
    (confidence : ∀ x, expectsImpunity x → trustsPardon x)
    (firm : ∀ x, plansToPersist x → ¬ repents x) :
    (¬ requestsMercy despairing ∧ ¬ repents despairing) ∧ (trustsPardon presuming ∧ ¬ repents presuming) ∧ despairing ≠ presuming ∧ ¬ (∀ x, ¬ repents x → ¬ trustsPardon x) := by
  have closed : ¬ requestsMercy despairing := fun ask => despair (expects despairing ask)
  have first : ¬ repents despairing := fun h => closed (turning despairing h)
  have hopes := confidence presuming presumption.1
  have second := firm presuming presumption.2
  exact ⟨⟨closed,first⟩,⟨hopes,second⟩,(fun same => despair (same ▸ hopes)),fun all => all presuming second hopes⟩

/-- II.43. The Master combines Augustine On the Sermon on the Mount I.22.73,75,74. Judas’s words admit the betrayal of innocent blood. His guilty acknowledgment lacks the further disposition Augustine requires for seeking pardon. Matthew reports his remorse. SCTA pl-l2d43c1-d1e131. -/
theorem judass_acknowledgment_of_innocent_blood_does_not_amount_to_his_humbly_asking_for_pardon {Person : Type}
    (judas : Person)
    (acknowledges utters regrets humblyAsks repentsForPardon : Person → Prop)
    (confession : acknowledges judas ∧ utters judas)
    (remorse : regrets judas)
    (despair : ¬ humblyAsks judas)
    (proper : ∀ p, repentsForPardon p → humblyAsks p) :
    (acknowledges judas ∧ utters judas ∧ regrets judas) ∧ ¬ repentsForPardon judas ∧ ¬ (∀ p, acknowledges p → utters p → regrets p → repentsForPardon p) := by
  have lacks : ¬ repentsForPardon judas := fun h => despair (proper judas h)
  exact ⟨⟨confession.1,confession.2,remorse⟩,lacks,fun sufficient => lacks (sufficient judas confession.1 confession.2 remorse)⟩

/-- II.43. The Master’s conclusion distinguishes lacking present repentance from the settled term impenitent. Augustine’s Reconsiderations add persistence until death to his earlier proposed account of envy of grace. The ordinary rule of prayer is retained. SCTA pl-l2d43c1-d1e150. -/
theorem a_sinner_who_has_not_yet_repented_can_be_an_object_of_prayer_without_being_known_as_finally_impenitent {Person Stage : Type}
    (sinner : Person)
    (now later : Stage)
    (repents : Person → Stage → Prop)
    (living disclosed mayTurn judgeFinal prayFor : Person → Prop)
    (present : ¬ repents sinner now)
    (possibleHistory : repents sinner later)
    (alive : living sinner)
    (ordinary : ¬ disclosed sinner)
    (patience : ∀ p, living p → mayTurn p)
    (limit : ∀ p, judgeFinal p → disclosed p ∨ ¬ mayTurn p)
    (prayer : ∀ p, mayTurn p → ¬ judgeFinal p → prayFor p) :
    (¬ repents sinner now ∧ repents sinner later ∧ now ≠ later) ∧ (¬ judgeFinal sinner ∧ prayFor sinner) ∧ ¬ (∀ p, ¬ repents p now → judgeFinal p) := by
  have care := a_living_sinner_with_an_open_future_is_an_object_of_prayer sinner living disclosed mayTurn judgeFinal prayFor alive ordinary patience limit prayer
  have separate : now ≠ later := fun same => present (same ▸ possibleHistory)
  exact ⟨⟨present,possibleHistory,separate⟩,care,fun condemn => care.1 (condemn sinner present)⟩

/-- II.43. Augustine’s early proposed definition distinguishes a brother’s envious opposition to known grace from failure of duty through fear while fraternal love remains. The Master classes the former as a possible species of obstinacy. SCTA pl-l2d43c1-d1e134. -/
theorem a_failure_of_fraternal_duty_from_fear_does_not_meet_the_proposed_test_of_envious_opposition_to_grace {Person : Type}
    (opponent frightened : Person)
    (reconciled failsDuty enviesGrace attacks fromFear stillLoves proposedObstinacy : Person → Prop)
    (first : reconciled opponent ∧ failsDuty opponent ∧ enviesGrace opponent ∧ attacks opponent)
    (second : reconciled frightened ∧ failsDuty frightened ∧ fromFear frightened ∧ stillLoves frightened)
    (scope : ∀ p, proposedObstinacy p ↔ (reconciled p ∧ enviesGrace p ∧ attacks p))
    (preserved : ∀ p, fromFear p → stillLoves p → ¬ attacks p) :
    (proposedObstinacy opponent ∧ ¬ proposedObstinacy frightened) ∧ (reconciled frightened ∧ failsDuty frightened) ∧ ¬ (∀ p, reconciled p → failsDuty p → proposedObstinacy p) := by
  have hostile := (scope opponent).mpr ⟨first.1,first.2.2⟩
  have noAttack := preserved frightened second.2.2.1 second.2.2.2
  have excluded : ¬ proposedObstinacy frightened := fun h => noAttack ((scope frightened).mp h).2.2
  exact ⟨⟨hostile,excluded⟩,⟨second.1,second.2.1⟩,fun generalize => excluded (generalize frightened second.1 second.2.1)⟩

/-- II.42. James 4:17 describes a person who knows the good and fails to do it, yet calls the omission a sin. Leviticus 4:13–14 calls the assembly’s unknowing forbidden act by both names. The witnesses therefore separate the two proposed criteria and defeat exclusive readings of the scriptural terms. SCTA pl-l2d42c5-d1e111. -/
theorem james_on_the_omitted_good_and_leviticus_on_the_ignorant_assembly_test_both_suggested_divisions_of_fault {Fault : Type}
    (neglect assembly : Fault)
    (omission ignorant calledSin calledDelict : Fault → Prop)
    (failure : omission neglect)
    (knowledge : ¬ ignorant neglect)
    (commission : ¬ omission assembly)
    (unaware : ignorant assembly)
    (james : calledSin neglect)
    (leviticus : calledSin assembly ∧ calledDelict assembly) :
    (neglect ≠ assembly ∧ ¬ (∀ f, omission f → ignorant f) ∧ ¬ (∀ f, ignorant f → omission f)) ∧ ¬ (∀ f, calledSin f → ¬ omission f) ∧ ¬ (∀ f, calledSin f → ¬ ignorant f) ∧ ¬ (∀ f, calledDelict f → ¬ calledSin f) := by
  have cases := the_omission_and_ignorance_readings_of_delict_can_classify_the_same_case_differently neglect assembly omission ignorant failure knowledge commission unaware
  exact ⟨cases,(fun test => test neglect james failure),(fun test => test assembly leviticus.1 unaware),fun test => test assembly leviticus.2 leviticus.1⟩

/-- II.42. In Questions on Leviticus 20.1 and 20.3 Augustine asks why Leviticus 7:7 would specify one law for both offerings were there no reason to distinguish the categories. The liturgical equality is evidence of a common rule; the further conclusion about distinct descriptions depends on his reading of the deliberate comparison. SCTA pl-l2d42c5-d1e111. -/
theorem one_sacrificial_rule_for_two_contrasted_descriptions_does_not_make_the_descriptions_identical {Description Rule : Type}
    (sin delict : Description)
    (rite : Description → Rule)
    (contrasts : Description → Description → Prop)
    (leviticus : rite sin = rite delict)
    (wording : contrasts sin delict)
    (significant : ∀ s, ¬ contrasts s s) :
    (rite sin = rite delict ∧ sin ≠ delict) ∧ ¬ (∀ x y, rite x = rite y → x = y) ∧ ¬ (∀ x y, contrasts x y → rite x ≠ rite y) := by
  have distinct : sin ≠ delict := by
    intro same
    subst delict
    exact significant sin wording
  exact ⟨⟨leviticus,distinct⟩,(fun infer => distinct (infer sin delict leviticus)),fun infer => infer sin delict wording leviticus⟩

/-- II.42. Augustine 20.4 checks interchange in both directions. Remission of sins at baptism and Matthew 26:28 include delicts, while Paul’s account of justification from many delicts in Romans 5:16 also includes sins. This is a change of context and scope, not a claim that the two proposed technical distinctions are synonyms. SCTA pl-l2d42c5-d1e111. -/
theorem the_two_words_can_each_cover_the_other_kind_when_a_text_names_only_one_in_connection_with_remission {Passage Fault : Type}
    (remission justification : Passage)
    (neglect wrongdoing : Fault)
    (strictDelict strictSin : Fault → Prop)
    (callsDelict callsSin addresses : Passage → Fault → Prop)
    (first : strictDelict neglect ∧ ¬ strictSin neglect)
    (second : strictSin wrongdoing ∧ ¬ strictDelict wrongdoing)
    (remits : addresses remission neglect)
    (justifies : addresses justification wrongdoing)
    (baptismalName : ∀ f, addresses remission f → callsSin remission f)
    (paulineName : ∀ f, addresses justification f → callsDelict justification f) :
    (callsSin remission neglect ∧ callsDelict justification wrongdoing ∧ neglect ≠ wrongdoing) ∧ ¬ (∀ p f, callsSin p f → strictSin f) ∧ ¬ (∀ p f, callsDelict p f → strictDelict f) := by
  have broadSin := baptismalName neglect remits
  have broadDelict := paulineName wrongdoing justifies
  exact ⟨⟨broadSin,broadDelict,fun same => first.2 (same ▸ second.1)⟩,(fun narrow => first.2 (narrow remission neglect broadSin)),fun narrow => second.2 (narrow justification wrongdoing broadDelict)⟩

end Lombard
