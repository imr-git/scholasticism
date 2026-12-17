import Scholasticism.Lombard.MixedWorshipAffinityAndSponsorshipArguments
namespace Lombard

/-- IV.43.1–2. The efficacy of the call and the discrimination of ends answer different questions. SCTA pl-l4d43c1-d1e118, pl-l4d43c1-d1e124, pl-l4d43c1-d1e131, pl-l4d43c1-d1e146, pl-l4d43c2-d1e115, pl-l4d43c2-d1e118, pl-l4d43c2-d1e124. -/
theorem the_voice_that_raises_everyone_does_not_assign_everyone_the_same_end {Person : Type}
    (just unjust : Person)
    (hears rises toLife : Person → Prop)
    (call : ∀ p, hears p)
    (power : ∀ p, hears p → rises p)
    (life : toLife just)
    (judicial : ¬ toLife unjust) :
    (∀ p, rises p) ∧ (∃ p, rises p ∧ toLife p) ∧ (∃ p, rises p ∧ ¬ toLife p) := by
  exact ⟨fun p => power p (call p), ⟨just, power just (call just), life⟩, ⟨unjust, power unjust (call unjust), judicial⟩⟩

/-- IV.43.5. Praise of mercy recalls prior misery; complete happiness excludes suffering its injury again. SCTA pl-l4d43c5-d1e115, pl-l4d43c5-d1e118, pl-l4d43c5-d1e121, pl-l4d43c5-d1e128, pl-l4d43c5-d1e140, pl-l4d43c5-d1e143, pl-l4d43c5-d1e155. -/
theorem remembered_misery_can_explain_praise_without_renewing_the_affliction {Person : Type}
    (saint : Person)
    (celebratesMercy recallsMisery blessed afflicted : Person → Prop)
    (praise : celebratesMercy saint)
    (memory : ∀ p, celebratesMercy p → recallsMisery p)
    (glory : blessed saint)
    (peace : ∀ p, blessed p → ¬ afflicted p) :
    recallsMisery saint ∧ ¬ afflicted saint := by
  exact ⟨memory saint praise, peace saint glory⟩

/-- IV.43.7. A suffering risen person distinguishes incorruption from impassibility. SCTA pl-l4d43c7-d1e133. -/
theorem universal_incorruption_does_not_require_universal_impassibility {Person : Type}
    (unjust : Person)
    (incorrupt suffers impassible : Person → Prop)
    (integrity : ∀ p, incorrupt p)
    (punishment : suffers unjust)
    (meaning : ∀ p, impassible p → ¬ suffers p) :
    ∃ p, incorrupt p ∧ ¬ impassible p := by
  exact ⟨unjust, integrity unjust, fun state => meaning unjust state punishment⟩

/-- IV.44.1–3. The common age need not erase an individual’s bodily measure. SCTA pl-l4d44c1-d1e118, pl-l4d44c1-d1e127, pl-l4d44c1-d1e137, pl-l4d44c3-d1e118. -/
theorem a_common_mature_age_is_consistent_with_distinct_bodily_measures {Person : Type}
    (one another : Person)
    (age ownMeasure restoredMeasure : Person → Nat)
    (sameAge : age one = age another)
    (personal : ∀ p, restoredMeasure p = ownMeasure p)
    (difference : ownMeasure one ≠ ownMeasure another) :
    age one = age another ∧ restoredMeasure one ≠ restoredMeasure another := by
  exact ⟨sameAge, fun h => difference ((personal one).symm.trans (h.trans (personal another)))⟩

/-- IV.44.5–7. An enduring subject of pain disproves the proposed necessity of dissolution. SCTA pl-l4d44c5-d1e115, pl-l4d44c5-d1e121. -/
theorem a_subject_that_suffers_and_endures_refutes_the_inference_from_suffering_to_destruction {Subject : Type}
    (soul : Subject)
    (suffers dies : Subject → Prop)
    (pain : suffers soul)
    (endures : ¬ dies soul) :
    ¬ (∀ x, suffers x → dies x) := by
  intro necessity
  exact endures (necessity soul pain)

/-- IV.44.8. Once a human person has died, the place or early time of death supplies no exception within the given universal premise. SCTA pl-l4d44c8-d1e115, pl-l4d44c8-d1e118, pl-l4d44c8-d1e127, pl-l4d44c8-d1e134. -/
theorem the_place_and_time_of_death_do_not_restrict_the_universal_resurrection_premise {Person : Type}
    (child : Person)
    (diedBeforeBirth died rises : Person → Prop)
    (caseGiven : diedBeforeBirth child)
    (inclusion : ∀ p, diedBeforeBirth p → died p)
    (resurrection : ∀ p, died p → rises p) :
    ∃ p, diedBeforeBirth p ∧ rises p := by
  exact ⟨child, caseGiven, resurrection child (inclusion child caseGiven)⟩

/-- IV.45.1. Augustine distinguishes joy in the intermediate state and the additional joy of the risen. SCTA pl-l4d45c1-d1e115, pl-l4d45c1-d1e124, pl-l4d45c1-d1e127. -/
theorem resurrection_brings_a_greater_joy_than_the_already_joyful_intermediate_state {Stage : Type}
    (intermediate risen : Stage)
    (joy : Stage → Nat)
    (alreadyJoyful : 0 < joy intermediate)
    (augmentation : joy intermediate < joy risen) :
    0 < joy risen ∧ joy intermediate ≠ joy risen := by
  constructor
  · omega
  · omega

/-- IV.45.3. Excellence as a work of piety does not entail efficacy as a suffrage for the departed. SCTA pl-l4d45c3-d1e121, pl-l4d45c3-d1e127. -/
theorem honorable_burial_is_a_good_work_without_being_the_cause_of_the_departeds_release {Act : Type}
    (burial : Act)
    (honorsBody goodWork relievesDead : Act → Prop)
    (care : honorsBody burial)
    (piety : ∀ a, honorsBody a → goodWork a)
    (limit : ¬ relievesDead burial) :
    ∃ a, goodWork a ∧ ¬ relievesDead a := by
  exact ⟨burial, piety burial care, limit⟩

/-- IV.45.4. The first proposed solution assigns different helping causes to the same benefit. SCTA pl-l4d45c4-d1e115, pl-l4d45c4-d1e118. -/
theorem two_different_suffrages_can_contribute_to_one_and_the_same_effect {Prayer Benefit : Type}
    (common particular : Prayer)
    (release : Benefit)
    (helps : Prayer → Benefit → Prop)
    (different : common ≠ particular)
    (communal : helps common release)
    (additional : helps particular release) :
    ¬ (∀ p q b, helps p b → helps q b → p = q) := by
  intro uniqueness
  exact different (uniqueness common particular release communal additional)

/-- IV.45.6. An angel can present a petition already known to God. SCTA pl-l4d45c6-d1e118, pl-l4d45c6-d1e127, pl-l4d45c6-d1e140, pl-l4d45c6-d1e152. -/
theorem presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information {Petition : Type}
    (prayer : Petition)
    (presented alreadyKnown firstInforms : Petition → Prop)
    (ministry : presented prayer)
    (knowledge : ∀ p, alreadyKnown p)
    (information : ∀ p, firstInforms p → ¬ alreadyKnown p) :
    presented prayer ∧ ¬ firstInforms prayer := by
  exact ⟨ministry, fun news => information prayer news (knowledge prayer)⟩

/-- IV.43. What the midnight cry determines. SCTA pl-l4d43c2-d1e140, pl-l4d43c3-d1e115, pl-l4d43c3-d1e143. -/
theorem the_figurative_midnight_reading_leaves_the_literal_hour_undetermined {Hour : Type}
    (midnight daytime : Hour)
    (unexpected : Hour → Prop)
    (different : midnight ≠ daytime)
    (dark : unexpected midnight)
    (day : unexpected daytime) :
    ¬ (∀ h, unexpected h → h = midnight) ∧ (∃ h, h = midnight ∧ unexpected h) := by
  exact ⟨fun determines => different (determines daytime day).symm, ⟨midnight, rfl, dark⟩⟩

/-- IV.45. In what sense a petition is heard. SCTA pl-l4d45c6-d1e158, pl-l4d45c6-d1e161. -/
theorem disclosure_of_a_petitions_outcome_does_not_always_make_the_outcome_a_grant {Petition : Type}
    (refused : Petition)
    (outcomeRevealed granted heardBroadly : Petition → Prop)
    (disclosure : outcomeRevealed refused)
    (refusal : ¬ granted refused)
    (usage : ∀ p, outcomeRevealed p → heardBroadly p) :
    (∃ p, heardBroadly p ∧ ¬ granted p) ∧ ¬ (∀ p, heardBroadly p → granted p) := by
  have heard := usage refused disclosure
  exact ⟨⟨refused, heard, refusal⟩, fun all => refusal (all refused heard)⟩

/-- IV.45. Augustine answers the objection from judgment according to deeds in the body. SCTA pl-l4d45c2-d1e115, pl-l4d45c2-d1e130, pl-l4d45c2-d1e139. -/
theorem aid_received_after_death_can_depend_wholly_on_an_eligibility_acquired_during_life {Person Gift : Type}
    (recipient excluded : Person)
    (prayer : Gift)
    (offered benefits : Gift → Person → Prop)
    (qualifiedInLife earnedAfterDeath : Person → Prop)
    (petition : offered prayer recipient)
    (also : offered prayer excluded)
    (result : benefits prayer recipient)
    (limit : ∀ g p, benefits g p → qualifiedInLife p)
    (unqualified : ¬ qualifiedInLife excluded)
    (endOfMerit : ∀ p, ¬ earnedAfterDeath p) :
    qualifiedInLife recipient ∧ ¬ earnedAfterDeath recipient ∧ ¬ benefits prayer excluded ∧ (∃ g p, offered g p ∧ ¬ benefits g p) ∧ (∃ g p, offered g p ∧ benefits g p) := by
  have condition := limit prayer recipient result
  have barred : ¬ benefits prayer excluded := fun h => unqualified (limit prayer excluded h)
  exact ⟨condition, endOfMerit recipient, barred, ⟨prayer, excluded, also, barred⟩, ⟨prayer, recipient, petition, result⟩⟩

/-- IV.43. Augustine tentatively fits an instantaneous death and revival to the universal wording of Paul. SCTA pl-l4d43c6-d1e115, pl-l4d43c6-d1e121, pl-l4d43c6-d1e136, pl-l4d43c6-d1e162. -/
theorem those_alive_at_the_last_summons_can_share_in_a_universal_resurrection_if_they_die_in_the_rapture {Person : Type}
    (living earlierDead dies rises : Person → Prop)
    (cases : ∀ p, living p ∨ earlierDead p)
    (during : ∀ p, living p → dies p)
    (previous : ∀ p, earlierDead p → dies p)
    (revival : ∀ p, dies p → rises p) :
    ∀ p, dies p ∧ rises p := by
  intro p
  have passage : dies p := (cases p).elim (during p) (previous p)
  exact ⟨passage, revival p passage⟩

/-- IV.44. Cassian invokes the rich man’s consciousness of pain as evidence about the intermediate state. SCTA pl-l4d44c7-d1e115, pl-l4d44c7-d1e118, pl-l4d44c7-d1e143. -/
theorem the_rich_mans_report_excludes_universal_insensibility_before_the_last_judgment {Soul : Type}
    (richMan : Soul)
    (departed feelsPain aware : Soul → Prop)
    (death : departed richMan)
    (torment : feelsPain richMan)
    (affect : ∀ p, feelsPain p → aware p) :
    (∃ p, departed p ∧ aware p) ∧ ¬ (∀ p, departed p → ¬ aware p) := by
  have conscious := affect richMan torment
  exact ⟨⟨richMan, death, conscious⟩, fun all => all richMan death conscious⟩

/-- IV.44. The adjective is explained by the condition of the risen saints’ bodies. SCTA pl-l4d44c3-d1e112, pl-l4d44c3-d1e124. -/
theorem calling_a_risen_body_spiritual_does_not_reclassify_it_as_an_incorporeal_spirit {Reality : Type}
    (risen : Reality)
    (body incorporeal freeOfBurdens calledSpiritual : Reality → Prop)
    (corporeal : body risen)
    (glorified : freeOfBurdens risen)
    (description : ∀ x, body x → freeOfBurdens x → calledSpiritual x)
    (exclusion : ∀ x, body x → ¬ incorporeal x) :
    calledSpiritual risen ∧ ¬ incorporeal risen ∧ ¬ (∀ x, calledSpiritual x → incorporeal x) := by
  have spiritual := description risen corporeal glorified
  have bodily := exclusion risen corporeal
  exact ⟨spiritual, bodily, fun all => bodily (all risen spiritual)⟩

/-- IV.45. Lombard tentatively answers the case of the just person dying at the end of the world. SCTA pl-l4d45c5-d1e115, pl-l4d45c5-d1e118. -/
theorem the_end_of_earthly_suffrages_need_not_exclude_the_intercession_of_the_heavenly_church {Prayer : Type}
    (heavenly : Prayer)
    (earthly offered helps : Prayer → Prop)
    (noEarthly : ∀ p, earthly p → ¬ offered p)
    (saints : offered heavenly)
    (aid : helps heavenly) :
    ¬ earthly heavenly ∧ (∃ p, offered p ∧ helps p) ∧ ¬ (∀ p, offered p → earthly p) := by
  have above : ¬ earthly heavenly := fun h => noEarthly heavenly h saints
  exact ⟨above, ⟨heavenly, saints, aid⟩, fun all => above (all heavenly saints)⟩

/-- IV.43. The books opened in judgment are interpreted as individual consciences whose contents are manifested. SCTA pl-l4d43c4-d1e115, pl-l4d43c4-d1e121, pl-l4d43c4-d1e133. -/
theorem recall_of_all_deeds_in_conscience_excludes_an_unseen_deed_at_the_manifestation {Person Deed : Type}
    (own recalled manifested : Person → Deed → Prop)
    (allDeeds : ∀ p a, own p a → recalled p a)
    (opening : ∀ p a, recalled p a → manifested p a) :
    (∀ p a, own p a → manifested p a) ∧ ¬ (∃ p a, own p a ∧ ¬ manifested p a) := by
  have light := fun p a action => opening p a (allDeeds p a action)
  exact ⟨light, fun ⟨p, a, action, hidden⟩ => hidden (light p a action)⟩

/-- IV.45. Augustine assigns differing effects to offerings made universally for the baptized. SCTA pl-l4d45c2-d1e115, pl-l4d45c2-d1e130, pl-l4d45c2-d1e139. -/
theorem a_suffrage_offered_for_all_can_console_the_living_even_where_it_cannot_relieve_the_dead {Person : Type}
    (middle hardened : Person)
    (offeredFor canReceiveAid relieved comfortsLiving : Person → Prop)
    (both : offeredFor middle ∧ offeredFor hardened)
    (eligible : canReceiveAid middle)
    (exclusion : ¬ canReceiveAid hardened)
    (aid : ∀ p, offeredFor p → canReceiveAid p → relieved p)
    (requiresEligibility : ∀ p, relieved p → canReceiveAid p)
    (consolation : ∀ p, offeredFor p → ¬ canReceiveAid p → comfortsLiving p) :
    relieved middle ∧ (¬ relieved hardened ∧ comfortsLiving hardened) ∧ ¬ (∀ p, offeredFor p → relieved p) := by
  have cannot : ¬ relieved hardened := fun relief => exclusion (requiresEligibility hardened relief)
  exact ⟨aid middle both.1 eligible, ⟨cannot, consolation hardened both.2 exclusion⟩, fun uniform => cannot (uniform hardened both.2)⟩

/-- IV.45. The positive explanation distinguishes asking what is to be done for the creature and consulting what the creature should do. SCTA pl-l4d45c6-d1e127, pl-l4d45c6-d1e140, pl-l4d45c6-d1e152. -/
theorem petition_and_consultation_refer_different_temporal_needs_to_god_without_increasing_divine_knowledge {Request : Type}
    (petition consultation : Request)
    (presented alreadyKnown firstInforms asksForBenefit seeksDirection referredToGod : Request → Prop)
    (first : presented petition)
    (second : presented consultation)
    (known : ∀ r, alreadyKnown r)
    (novelty : ∀ r, firstInforms r → ¬ alreadyKnown r)
    (benefit : asksForBenefit petition)
    (direction : seeksDirection consultation)
    (reference : ∀ r, asksForBenefit r ∨ seeksDirection r → referredToGod r) :
    (referredToGod petition ∧ ¬ firstInforms petition) ∧ (referredToGod consultation ∧ ¬ firstInforms consultation) := by
  have requests := presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information petition presented alreadyKnown firstInforms first known novelty
  have inquiry := presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information consultation presented alreadyKnown firstInforms second known novelty
  exact ⟨⟨reference petition (Or.inl benefit), requests.2⟩, reference consultation (Or.inr direction), inquiry.2⟩

/-- IV.43. The voice of the archangel, the trumpet, and the cry are read as descriptions of the effective manifest summons. SCTA pl-l4d43c2-d1e115, pl-l4d43c2-d1e118, pl-l4d43c2-d1e124, pl-l4d43c2-d1e131, pl-l4d43c2-d1e140. -/
theorem the_disputed_created_or_christological_speaker_of_the_last_summons_does_not_alter_the_effect_under_either_reading {Summons : Type}
    (call : Summons)
    (christological angelic effective manifest : Summons → Prop)
    (readings : christological call ∨ angelic call)
    (first : ∀ s, christological s → effective s)
    (second : ∀ s, angelic s → effective s)
    (sign : ∀ s, effective s → manifest s) :
    effective call ∧ manifest call := by
  have power := readings.elim (first call) (second call)
  exact ⟨power, sign call power⟩

/-- IV.43. The readings of day and midnight concern different aspects of what occurs. SCTA pl-l4d43c3-d1e115, pl-l4d43c3-d1e143, pl-l4d43c4-d1e115, pl-l4d43c4-d1e121, pl-l4d43c4-d1e133. -/
theorem the_days_disclosure_of_conscience_and_the_crys_unexpectedness_can_both_belong_to_the_same_advent {Event : Type}
    (advent : Event)
    (unexpected discloses consideredMidnight calledDay : Event → Prop)
    (hour : unexpected advent)
    (exposure : discloses advent)
    (midnightReading : ∀ e, unexpected e → consideredMidnight e)
    (dayReading : ∀ e, discloses e → calledDay e) :
    consideredMidnight advent ∧ calledDay advent := by
  exact ⟨midnightReading advent hour, dayReading advent exposure⟩

/-- IV.43. Lombard separates the judge’s disclosure to conscience from an open question about disclosure to third parties. SCTA pl-l4d43c4-d1e133, pl-l4d43c5-d1e140, pl-l4d43c5-d1e143, pl-l4d43c5-d1e155, pl-l4d43c5-d1e158. -/
theorem recall_of_ones_own_pardoned_deeds_does_not_by_itself_entail_disclosure_of_each_such_deed_to_every_other_person {Person Deed : Type}
    (owner other : Person)
    (deed : Deed)
    (recalls publiclyKnows : Person → Deed → Prop)
    (pardoned : Deed → Prop)
    (conscience : recalls owner deed)
    (remitted : pardoned deed)
    (testCase : ¬ publiclyKnows other deed) :
    (∃ d, pardoned d ∧ recalls owner d) ∧ ¬ (∀ p d, recalls p d → ∀ q, publiclyKnows q d) := by
  exact ⟨⟨deed, remitted, conscience⟩, fun universal => testCase (universal owner deed conscience other)⟩

/-- IV.43. Lombard reports two interpretations and refuses to decide what exceeds human judgment here. SCTA pl-l4d43c6-d1e115, pl-l4d43c6-d1e121, pl-l4d43c6-d1e136, pl-l4d43c6-d1e162, pl-l4d43c6-d1e171, pl-l4d43c6-d1e180. -/
theorem ambroses_momentary_death_and_jeromes_immediate_change_agree_on_immortality_while_disagreeing_about_the_interval {Reading : Type}
    (throughDeath withoutDeath : Reading)
    (immortal diedFirst : Reading → Prop)
    (ambrose : immortal throughDeath ∧ diedFirst throughDeath)
    (jerome : immortal withoutDeath ∧ ¬ diedFirst withoutDeath) :
    (immortal throughDeath ∧ immortal withoutDeath) ∧ ¬ (∀ r, immortal r → diedFirst r) ∧ ¬ (∀ r, immortal r → ¬ diedFirst r) := by
  have limits := immortality_of_survivors_does_not_decide_intervening_death throughDeath withoutDeath immortal diedFirst ambrose jerome
  exact ⟨⟨ambrose.1, jerome.1⟩, limits⟩

/-- IV.44. Augustine reads the measure in Ephesians as a measure of age and argues from the body’s own mature or prospective measure. SCTA pl-l4d44c1-d1e118, pl-l4d44c1-d1e127, pl-l4d44c1-d1e137, pl-l4d44c3-d1e118. -/
theorem restoration_to_the_same_developmental_age_does_not_reduce_every_body_to_christs_individual_stature {Person : Type}
    (taller christ : Person)
    (age individual restored : Person → Nat)
    (commonAge : age taller = age christ)
    (integrity : ∀ p, restored p = individual p)
    (different : individual taller ≠ individual christ) :
    (age taller = age christ ∧ restored taller ≠ restored christ) ∧ ¬ (∀ p, restored p = restored christ) := by
  have personal := a_common_mature_age_is_consistent_with_distinct_bodily_measures taller christ age individual restored commonAge integrity different
  exact ⟨personal, fun universal => personal.2 (universal taller)⟩

/-- IV.44. Augustine’s recast-statue analogy permits redistribution of conserved material while preserving the whole. SCTA pl-l4d44c2-d1e112, pl-l4d44c2-d1e118, pl-l4d44c3-d1e121, pl-l4d44c3-d1e124. -/
theorem permuting_the_material_of_a_recast_statue_preserves_which_parts_are_filled_without_requiring_each_piece_to_return_to_its_old_place {Piece Part : Type}
    (before after : Piece → Part)
    (redistribute : Piece → Piece)
    (placement : ∀ p, after (redistribute p) = before p)
    (onto : ∀ q, ∃ p, redistribute p = q) :
    ∀ site, (∃ p, before p = site) ↔ ∃ q, after q = site := by
  intro site
  constructor
  · rintro ⟨p, placed⟩
    exact ⟨redistribute p, (placement p).trans placed⟩
  · rintro ⟨q, placed⟩
    obtain ⟨p, source⟩ := onto q
    exact ⟨p, (placement p).symm.trans ((congrArg after source).trans placed)⟩

/-- IV.44. Augustine and Julian reason by comparison, while the precise mode of punishment remains undisclosed. SCTA pl-l4d44c6-d1e115, pl-l4d44c6-d1e118, pl-l4d44c7-d1e115, pl-l4d44c7-d1e118. -/
theorem the_incorporeal_souls_present_relation_to_a_body_rules_out_a_blanket_impossibility_of_bodily_affection_of_a_spirit {Soul Body : Type}
    (human : Soul)
    (livingBody : Body)
    (incorporeal : Soul → Prop)
    (corporeal : Body → Prop)
    (boundTo : Soul → Body → Prop)
    (soul : incorporeal human)
    (body : corporeal livingBody)
    (union : boundTo human livingBody) :
    ¬ (∀ s b, incorporeal s → corporeal b → ¬ boundTo s b) ∧ (∃ s b, incorporeal s ∧ corporeal b ∧ boundTo s b) := by
  exact ⟨fun excluded => excluded human livingBody soul body union, ⟨human, livingBody, soul, body, union⟩⟩

/-- IV.44. Augustine argues from the dreamer’s representation of bodily members and actions. SCTA pl-l4d44c7-d1e118, pl-l4d44c7-d1e136. -/
theorem the_bodylike_appearance_in_a_dream_does_not_require_that_the_departed_soul_itself_be_a_body {Subject : Type}
    (dreamingSoul : Subject)
    (seemsToWalk hasBodilyLikeness isBody : Subject → Prop)
    (dream : seemsToWalk dreamingSoul)
    (phenomenon : ∀ s, seemsToWalk s → hasBodilyLikeness s)
    (immaterial : ¬ isBody dreamingSoul) :
    hasBodilyLikeness dreamingSoul ∧ ¬ (∀ s, hasBodilyLikeness s → isBody s) := by
  have likeness := phenomenon dreamingSoul dream
  exact ⟨likeness, fun identity => immaterial (identity dreamingSoul likeness)⟩

/-- IV.44. Augustine treats the disputed beginning of life separately from the resurrection of one who has lived and died. SCTA pl-l4d44c8-d1e115, pl-l4d44c8-d1e118, pl-l4d44c8-d1e127, pl-l4d44c8-d1e134. -/
theorem unsettled_evidence_about_the_beginning_of_life_does_not_defeat_the_conditional_from_personal_death_to_resurrection {Person : Type}
    (person : Person)
    (lived died rises : Person → Prop)
    (deathPresupposesLife : ∀ p, died p → lived p)
    (universality : ∀ p, died p → rises p) :
    died person → lived person ∧ rises person := by
  intro death
  exact ⟨deathPresupposesLife person death, universality person death⟩

/-- IV.43. The final chapter distinguishes being alive at the advent from the figurative spiritual use of living. SCTA pl-l4d43c6-d1e115, pl-l4d43c6-d1e136, pl-l4d43c6-d1e171, pl-l4d43c6-d1e180, pl-l4d43c7-d1e115. -/
theorem the_temporal_and_moral_readings_of_living_and_dead_both_include_the_whole_class_to_be_judged {Person : Type}
    (aliveAtAdvent deadBefore just unjust reachesJudgment : Person → Prop)
    (temporal : ∀ p, aliveAtAdvent p ∨ deadBefore p)
    (moral : ∀ p, just p ∨ unjust p)
    (present : ∀ p, aliveAtAdvent p → reachesJudgment p)
    (departed : ∀ p, deadBefore p → reachesJudgment p) :
    ∀ p, reachesJudgment p ∧ (just p ∨ unjust p) := by
  intro p
  exact ⟨(temporal p).elim (present p) (departed p), moral p⟩

/-- IV.44. Augustine’s reported example is placed under a distinction between the bodily configuration and individual persons. SCTA pl-l4d44c8-d1e134. -/
theorem a_shared_bodily_configuration_does_not_identify_two_living_persons_as_one_subject_of_resurrection {Person Configuration : Type}
    (first second : Person)
    (configuration : Person → Configuration)
    (rises : Person → Prop)
    (distinctPersons : first ≠ second)
    (reported : configuration first = configuration second)
    (firstLife : rises first)
    (secondLife : rises second) :
    (∃ p q, p ≠ q ∧ rises p ∧ rises q) ∧ ¬ (∀ p q, configuration p = configuration q → p = q) := by
  exact ⟨⟨first, second, distinctPersons, firstLife, secondLife⟩, fun identify => distinctPersons (identify first second reported)⟩

/-- IV.45. Churchly offerings can be thanksgiving, requests for full release, requests for mitigation, or consolation for those still living. SCTA pl-l4d45c2-d1e115, pl-l4d45c2-d1e130, pl-l4d45c2-d1e139, pl-l4d45c2-d1e149. -/
theorem augustines_distinction_of_recipients_yields_different_uses_for_one_communitys_prayers_for_the_departed {Person : Type}
    (saint middleGood middleBad excluded : Person)
    (needsRelease fullRelease mitigated helped : Person → Prop)
    (saintly : ¬ needsRelease saint)
    (former : fullRelease middleGood)
    (latter : mitigated middleBad)
    (fullAid : ∀ p, fullRelease p → helped p)
    (lesserAid : ∀ p, mitigated p → helped p)
    (excludedCase : ¬ helped excluded) :
    (helped middleGood ∧ helped middleBad) ∧ ¬ needsRelease saint ∧ ¬ (∀ p, helped p) := by
  exact ⟨⟨fullAid middleGood former, lesserAid middleBad latter⟩, saintly, fun uniform => excludedCase (uniform excluded)⟩

/-- IV.45. Augustine contrasts pomp at a funeral with the distinctly evaluated merit of burial as an act of care. SCTA pl-l4d45c3-d1e121, pl-l4d45c3-d1e127. -/
theorem the_rich_man_and_lazarus_refute_an_inference_from_splendid_obsequies_to_a_better_posthumous_reception {Person : Type}
    (rich poor : Person)
    (honoredFuneral favorableReception : Person → Prop)
    (pomp : honoredFuneral rich)
    (adverse : ¬ favorableReception rich)
    (poverty : ¬ honoredFuneral poor)
    (angels : favorableReception poor) :
    ¬ (∀ p, honoredFuneral p → favorableReception p) ∧ ¬ (∀ p, favorableReception p → honoredFuneral p) := by
  exact ⟨fun sufficient => adverse (sufficient rich pomp), fun necessary => poverty (necessary poor angels)⟩

/-- IV.45. The two answers to the rich-and-poor problem retain equal final benefit under different explanations of the extra suffrages. SCTA pl-l4d45c4-d1e115, pl-l4d45c4-d1e118, pl-l4d45c4-d1e121. -/
theorem several_suffrages_can_share_one_effect_while_an_alternative_account_distinguishes_speed_from_fullness {Prayer Benefit Person : Type}
    (common special : Prayer)
    (release : Benefit)
    (wealthy poor : Person)
    (contributes : Prayer → Benefit → Prop)
    (delay fullness : Person → Nat)
    (distinctPrayers : common ≠ special)
    (community : contributes common release)
    (particular : contributes special release)
    (speed : delay wealthy ≠ delay poor)
    (sameFullness : fullness wealthy = fullness poor) :
    ¬ (∀ p q b, contributes p b → contributes q b → p = q) ∧ ¬ (∀ p q, fullness p = fullness q → delay p = delay q) := by
  have causes := two_different_suffrages_can_contribute_to_one_and_the_same_effect common special release contributes distinctPrayers community particular
  have timing := speed_of_release_can_differ_while_fullness_is_equal wealthy poor delay fullness speed sameFullness
  exact ⟨causes, timing⟩

/-- IV.45. The analogy with angelic consultation and communicated outcomes does not grant the saints every object of a human petitioner’s desire. SCTA pl-l4d45c6-d1e118, pl-l4d45c6-d1e127, pl-l4d45c6-d1e140, pl-l4d45c6-d1e158, pl-l4d45c6-d1e161, pl-l4d45c6-d1e164. -/
theorem the_saints_desire_to_have_a_petition_fulfilled_is_limited_by_the_divine_will_they_come_to_know {Petition : Type}
    (refused : Petition)
    (disclosed willFulfil saintWills heardBroadly : Petition → Prop)
    (news : disclosed refused)
    (negative : ¬ willFulfil refused)
    (usage : ∀ p, disclosed p → heardBroadly p)
    (agreement : ∀ p, saintWills p → willFulfil p) :
    (heardBroadly refused ∧ ¬ saintWills refused) ∧ ¬ (∀ p, heardBroadly p → willFulfil p) := by
  have hearing := disclosure_of_a_petitions_outcome_does_not_always_make_the_outcome_a_grant refused disclosed willFulfil heardBroadly news negative usage
  exact ⟨⟨usage refused news, fun wish => negative (agreement refused wish)⟩, hearing.2⟩

/-- IV.45. The concluding sentence links the moderate case with the question about mercy considered in IV.46. SCTA pl-l4d45c2-d1e115, pl-l4d45c2-d1e130, pl-l4d45c2-d1e139, pl-l4d45c6-d1e167, pl-l4d45c6-d1e171. -/
theorem mitigation_by_suffrage_in_the_moderately_bad_case_is_an_instance_of_mercy_below_desert {Person : Type}
    (recipient : Person)
    (penalty desert : Person → Nat)
    (aided : Person → Prop)
    (benefit : aided recipient)
    (mitigation : ∀ p, aided p → penalty p < desert p) :
    (aided recipient ∧ penalty recipient < desert recipient) ∧ ¬ (∀ p, aided p → penalty p = desert p) := by
  have less := mitigation recipient benefit
  exact ⟨⟨benefit, less⟩, fun equal => (Nat.ne_of_lt less) (equal recipient benefit)⟩

/-- IV.44. Augustine affirms identity of the flesh and certainty of punishment while leaving open whether its former accidental defects will remain. Two completions of the stated data display the open question. SCTA pl-l4d44c4-d1e121, pl-l4d44c4-d1e131. -/
theorem rising_in_ones_own_flesh_and_certainty_of_punishment_leave_a_former_bodily_defect_undetermined {Description : Type}
    (retained repaired : Description)
    (ownFlesh punished oldDefect : Description → Prop)
    (sameFlesh : ownFlesh retained ∧ ownFlesh repaired)
    (sameSentence : punished retained ∧ punished repaired)
    (difference : oldDefect retained ∧ ¬ oldDefect repaired) :
    (∃ d, ownFlesh d ∧ punished d ∧ oldDefect d) ∧ (∃ d, ownFlesh d ∧ punished d ∧ ¬ oldDefect d) ∧ ¬ (∀ d, ownFlesh d → punished d → oldDefect d) ∧ ¬ (∀ d, ownFlesh d → punished d → ¬ oldDefect d) := by
  exact ⟨⟨retained, sameFlesh.1, sameSentence.1, difference.1⟩, ⟨repaired, sameFlesh.2, sameSentence.2, difference.2⟩, (fun all => difference.2 (all repaired sameFlesh.2 sameSentence.2)), fun all => all retained sameFlesh.1 sameSentence.1 difference.1⟩

/-- IV.44. In the continuation of the Enchiridion Augustine distinguishes immunity from death and the intact well-being which pain removes. These meanings prevent an equivocation about corruption. SCTA pl-l4d44c4-d1e121, pl-l4d44c5-d1e115, pl-l4d44c5-d1e121. -/
theorem everlasting_pain_without_bodily_dissolution_distinguishes_two_senses_of_incorruption {Subject : Type}
    (sufferer : Subject)
    (feelsPain dies wholeInHealth : Subject → Prop)
    (pain : feelsPain sufferer)
    (endurance : ¬ dies sufferer)
    (injury : ∀ x, feelsPain x → ¬ wholeInHealth x) :
    (¬ dies sufferer ∧ ¬ wholeInHealth sufferer) ∧ ¬ (∀ x, ¬ dies x → wholeInHealth x) ∧ ¬ (∀ x, feelsPain x → dies x) := by
  have suffering := injury sufferer pain
  have noDestruction := a_subject_that_suffers_and_endures_refutes_the_inference_from_suffering_to_destruction sufferer feelsPain dies pain endurance
  exact ⟨⟨endurance, suffering⟩, (fun all => suffering (all sufferer endurance)), noDestruction⟩

/-- IV.44. Augustine preserves the unity of the fire for humans and demons under both accounts of demonic embodiment. Lombards final abridged sentence gives the aerial-body alternative immediately after an argument for incorporeal spirits. SCTA pl-l4d44c6-d1e118. -/
theorem the_same_fire_can_be_affirmed_on_either_hypothesis_about_demonic_embodiment {Account Fire : Type}
    (embodied bare : Account)
    (fire : Fire)
    (hasDemonicBody : Account → Prop)
    (humanFire demonicFire : Account → Fire)
    (first : hasDemonicBody embodied)
    (second : ¬ hasDemonicBody bare)
    (commonHuman : ∀ a, humanFire a = fire)
    (aerial : ∀ a, hasDemonicBody a → demonicFire a = fire)
    (spiritual : ∀ a, ¬ hasDemonicBody a → demonicFire a = fire) :
    (∀ a, humanFire a = demonicFire a) ∧ ¬ (∀ a, humanFire a = demonicFire a → hasDemonicBody a) ∧ ¬ (∀ a, humanFire a = demonicFire a → ¬ hasDemonicBody a) := by
  have common : ∀ a, humanFire a = demonicFire a := by
    intro a
    by_cases body : hasDemonicBody a
    · exact (commonHuman a).trans (aerial a body).symm
    · exact (commonHuman a).trans (spiritual a body).symm
  exact ⟨common, (fun all => second (all bare (common bare))), fun all => all embodied (common embodied) first⟩

/-- IV.44. The embodied human soul and an unembodied demon adhering to fire instantiate different kinds of union. Augustine explicitly distinguishes receiving punishment from imparting life. SCTA pl-l4d44c6-d1e118. -/
theorem a_spirit_bound_to_corporeal_fire_for_punishment_need_not_give_life_to_the_fire {Spirit Matter : Type}
    (soul demon : Spirit)
    (body fire : Matter)
    (incorporeal : Spirit → Prop)
    (corporeal : Matter → Prop)
    (boundTo animates suffersFrom : Spirit → Matter → Prop)
    (human : incorporeal soul)
    (physical : corporeal body)
    (union : boundTo soul body)
    (living : animates soul body)
    (adheres : boundTo demon fire)
    (penalty : suffersFrom demon fire)
    (inanimate : ¬ animates demon fire) :
    ¬ (∀ x y, incorporeal x → corporeal y → ¬ boundTo x y) ∧ (boundTo soul body ∧ animates soul body) ∧ (suffersFrom demon fire ∧ ¬ animates demon fire) ∧ ¬ (∀ x y, boundTo x y → animates x y) := by
  have possible := the_incorporeal_souls_present_relation_to_a_body_rules_out_a_blanket_impossibility_of_bodily_affection_of_a_spirit soul body incorporeal corporeal boundTo human physical union
  exact ⟨possible.1, ⟨union, living⟩, ⟨penalty, inanimate⟩, fun law => inanimate (law demon fire adheres)⟩

/-- IV.44. Augustine restricts the claim to human knowledge of the fires location and particular kind absent a special disclosure. Knowledge of the revealed existence of the fire does not automatically establish either specification. SCTA pl-l4d44c6-d1e133. -/
theorem certainty_that_eternal_fire_is_revealed_does_not_by_itself_supply_knowledge_of_its_location_or_kind {Person : Type}
    (hearer : Person)
    (knowsFire knowsLocation knowsKind specialDisclosure : Person → Prop)
    (testimony : knowsFire hearer)
    (ordinary : ¬ specialDisclosure hearer)
    (place : ∀ p, knowsLocation p → specialDisclosure p)
    (kind : ∀ p, knowsKind p → specialDisclosure p) :
    (knowsFire hearer ∧ ¬ knowsLocation hearer ∧ ¬ knowsKind hearer) ∧ ¬ (∀ p, knowsFire p → knowsLocation p) ∧ ¬ (∀ p, knowsFire p → knowsKind p) := by
  have noPlace := fun h => ordinary (place hearer h)
  have noKind := fun h => ordinary (kind hearer h)
  exact ⟨⟨testimony, noPlace, noKind⟩, (fun all => noPlace (all hearer testimony)), fun all => noKind (all hearer testimony)⟩

/-- IV.44. Cassian and Julian of Toledo pair the rich man and the promise of paradise to the thief to distinguish the opposed foretastes of the intermediate state. SCTA pl-l4d44c7-d1e143. -/
theorem the_promise_to_the_thief_and_the_rich_mans_report_supply_two_cases_of_awareness_before_resurrection {Soul : Type}
    (richMan thief : Soul)
    (departed feelsPain aware rejoices beforeResurrection : Soul → Prop)
    (death : departed richMan)
    (torment : feelsPain richMan)
    (affect : ∀ p, feelsPain p → aware p)
    (promise : rejoices thief)
    (paradise : ∀ p, rejoices p → aware p)
    (timing : beforeResurrection richMan ∧ beforeResurrection thief) :
    (∃ p, departed p ∧ aware p) ∧ (beforeResurrection richMan ∧ feelsPain richMan ∧ aware richMan) ∧ (beforeResurrection thief ∧ rejoices thief ∧ aware thief) := by
  have prior := the_rich_mans_report_excludes_universal_insensibility_before_the_last_judgment richMan departed feelsPain aware death torment affect
  exact ⟨prior.1, ⟨timing.1, torment, affect richMan torment⟩, ⟨timing.2, promise, paradise thief promise⟩⟩

/-- IV.44. In Cassians underlying passage the punctuation of today may locate the saying or the promised presence in paradise. Only the latter grammatical attachment precludes deferring fulfillment until the resurrection. SCTA pl-l4d44c7-d1e143. -/
theorem placing_today_with_the_promise_to_the_thief_changes_whether_its_fulfillment_is_due_before_resurrection {Reading : Type}
    (immediate deferred : Reading)
    (speaksToday fulfillsToday futureOnly : Reading → Prop)
    (utterance : speaksToday immediate ∧ speaksToday deferred)
    (immediacy : fulfillsToday immediate)
    (delay : futureOnly deferred)
    (exclusive : ∀ r, futureOnly r → ¬ fulfillsToday r) :
    (speaksToday immediate ∧ fulfillsToday immediate) ∧ (speaksToday deferred ∧ ¬ fulfillsToday deferred) ∧ ¬ (∀ r, speaksToday r → fulfillsToday r) ∧ ¬ futureOnly immediate := by
  have later := exclusive deferred delay
  exact ⟨⟨utterance.1, immediacy⟩, ⟨utterance.2, later⟩, (fun all => later (all deferred utterance.2)), fun delayed => exclusive immediate delayed immediacy⟩

/-- IV.43. The first analogy is present in both the Quaracchi/SCTA and Magister Sententiarum texts. It puts the emotion experienced in a past event and the present response to recalling it at different times. SCTA pl-l4d43c5-d1e143. -/
theorem the_present_joy_of_one_who_remembers_sorrow_refutes_the_necessity_of_renewed_pain {Person Occasion : Type}
    (subject : Person)
    (past now : Occasion)
    (sorrow joy : Person → Occasion → Prop)
    (recalls : Person → Occasion → Occasion → Prop)
    (thenSad : sorrow subject past)
    (nowGlad : joy subject now)
    (remembrance : recalls subject now past)
    (presentCase : ¬ sorrow subject now) :
    (past ≠ now ∧ recalls subject now past ∧ joy subject now) ∧ ¬ (∀ p t u, recalls p t u → sorrow p u → sorrow p t) := by
  exact ⟨⟨fun same => presentCase (same ▸ thenSad),remembrance,nowGlad⟩,fun general => presentCase (general subject now past remembrance thenSad)⟩

/-- IV.43. The cited psalm and the response about the blessed add a positive use of memory. Knowledge of the misery escaped and the mercy received provides a further reason for thanksgiving. SCTA pl-l4d43c5-d1e140, pl-l4d43c5-d1e143, pl-l4d43c5-d1e155. -/
theorem recalling_the_misery_from_which_one_was_freed_can_give_the_blessed_a_further_reason_for_gratitude {Person : Type}
    (saint : Person)
    (praises remembers blessed afflicted freed recognizesMercy hasReasonForThanks : Person → Prop)
    (praise : praises saint)
    (object : ∀ p, praises p → remembers p)
    (beatitude : blessed saint)
    (peace : ∀ p, blessed p → ¬ afflicted p)
    (deliverance : freed saint)
    (comparison : ∀ p, remembers p → freed p → recognizesMercy p)
    (gratitude : ∀ p, recognizesMercy p → hasReasonForThanks p) :
    (remembers saint ∧ ¬ afflicted saint) ∧ (recognizesMercy saint ∧ hasReasonForThanks saint) ∧ ¬ (∀ p, remembers p → afflicted p) := by
  have earlier := remembered_misery_can_explain_praise_without_renewing_the_affliction saint praises remembers blessed afflicted praise object beatitude peace
  have owes := comparison saint earlier.1 deliverance
  exact ⟨earlier,⟨owes,gratitude saint owes⟩,fun general => earlier.2 (general saint earlier.1)⟩

/-- IV.43 c.5, Magister Sententiarum on Psalm 88:2 and Gregory Moralia IV.36.72. The patient example appears here in Magister but is omitted in Quaracchi p. 998 and the SCTA paragraph. -/
theorem gregorys_recovered_patient_remembers_pain_without_feeling_it_and_recognizes_a_debt_to_the_healer {Person Occasion : Type}
    (patient doctor : Person)
    (illness recovery : Occasion)
    (pain glad : Person → Occasion → Prop)
    (recalls : Person → Occasion → Occasion → Prop)
    (curedBy knowsDebtTo : Person → Person → Prop)
    (previous : pain patient illness)
    (rejoices : glad patient recovery)
    (memory : recalls patient recovery illness)
    (health : ¬ pain patient recovery)
    (healer : curedBy patient doctor)
    (recognition : ∀ p h t u, curedBy p h → recalls p t u → pain p u → ¬ pain p t → knowsDebtTo p h) :
    (illness ≠ recovery ∧ knowsDebtTo patient doctor) ∧ ¬ (∀ p t u, recalls p t u → pain p u → pain p t) := by
  have time := the_present_joy_of_one_who_remembers_sorrow_refutes_the_necessity_of_renewed_pain patient illness recovery pain glad recalls previous rejoices memory health
  exact ⟨⟨time.1.1,recognition patient doctor recovery illness healer memory previous health⟩,time.2⟩

/-- IV.45. Augustine offers the petitioners’ own recognition through endurance, then tentatively the angels’ knowledge. In the Sentences the latter appears without the alternatives. The Master’s Magna preserves both and gives a further interpretation through fulfilment. SCTA pl-l4d45c6-d1e127. -/
theorem the_petitioner_and_the_angel_are_two_possible_learners_in_augustines_reading_of_being_made_known_before_god {Person Reading Petition : Type}
    (prayer : Petition)
    (petitioner angel : Person)
    (endurance ministry : Reading)
    (beforeGod : Reading → Prop)
    (learns : Reading → Person)
    (presented alreadyKnown firstInforms : Petition → Prop)
    (first : beforeGod endurance ∧ learns endurance = petitioner)
    (second : beforeGod ministry ∧ learns ministry = angel)
    (persons : petitioner ≠ angel)
    (offering : presented prayer)
    (knowledge : ∀ p, alreadyKnown p)
    (newKnowledge : ∀ p, firstInforms p → ¬ alreadyKnown p) :
    (presented prayer ∧ ¬ firstInforms prayer) ∧ endurance ≠ ministry ∧ ¬ (∀ r, beforeGod r → learns r = angel) ∧ ¬ (∀ r, beforeGod r → learns r = petitioner) := by
  have offeringResult := presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information prayer presented alreadyKnown firstInforms offering knowledge newKnowledge
  have different := fun (eq : endurance = ministry) => persons (first.2.symm.trans ((congrArg learns eq).trans second.2))
  exact ⟨offeringResult,different,fun all => persons (first.2.symm.trans (all endurance first.1)),fun all => persons ((all ministry second.1).symm.trans second.2)⟩

/-- IV.45. Lombard proposes recognition in the Word in the measure relevant to the saints’ joy or to human aid. Two interpretations satisfying that restriction disagree outside its stated range. Aquinas develops the further ground in rectitude of the will and the perfection of beatitude. SCTA pl-l4d45c6-d1e118, pl-l4d45c6-d1e158. -/
theorem the_saints_knowledge_of_petitions_relevant_to_their_help_requires_no_decision_about_an_unrelated_event {Event : Type}
    (petition other : Event)
    (servesJoy servesAid : Event → Prop)
    (request : servesAid petition)
    (outside : ¬ servesJoy other ∧ ¬ servesAid other) :
    (∃ narrow broad : Event → Prop, (∀ e, servesJoy e ∨ servesAid e → narrow e ∧ broad e) ∧ narrow petition ∧ broad petition ∧ ¬ narrow other ∧ broad other) ∧ petition ≠ other := by
  let narrow : Event → Prop := fun e => servesJoy e ∨ servesAid e
  let broad : Event → Prop := fun _ => True
  have out : ¬ narrow other := fun h => h.elim outside.1 outside.2
  refine ⟨⟨narrow,broad,fun e h => ⟨h,True.intro⟩,Or.inr request,True.intro,out,True.intro⟩,?_⟩
  exact fun same => outside.2 (same ▸ request)

/-- IV.45. Augustine Letter 140.29.69 gives the direction of instruction and explicitly distinguishes the mutable rational subject from the unchanging good in which it participates. The Master’s Pauline commentary retains the continuation omitted after the two uses of prayer in the Sentences. SCTA pl-l4d45c6-d1e140, pl-l4d45c6-d1e152. -/
theorem referring_a_temporal_need_to_unchanging_truth_can_instruct_the_petitioner_in_the_good_on_which_its_own_beatitude_depends {Being Petition : Type}
    (creature god : Being)
    (prayer : Petition)
    (mutable stable : Being → Prop)
    (findsHappinessIn : Being → Being → Prop)
    (offered known firstInforms : Petition → Prop)
    (changeable : mutable creature)
    (source : stable god)
    (excludes : ∀ x, stable x → ¬ mutable x)
    (participation : findsHappinessIn creature god)
    (petition : offered prayer)
    (wisdom : ∀ p, known p)
    (novelty : ∀ p, firstInforms p → ¬ known p) :
    (offered prayer ∧ ¬ firstInforms prayer) ∧ creature ≠ god ∧ (∃ good, findsHappinessIn creature good ∧ stable good ∧ good ≠ creature) ∧ ¬ (∀ x y, findsHappinessIn x y → x = y) := by
  have reported := presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information prayer offered known firstInforms petition wisdom novelty
  have different : creature ≠ god := fun e => excludes god source (e ▸ changeable)
  exact ⟨reported,different,⟨god,participation,source,Ne.symm different⟩,fun all => different (all creature god participation)⟩

end Lombard
