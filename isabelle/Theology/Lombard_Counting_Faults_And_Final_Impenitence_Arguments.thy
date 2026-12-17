theory Lombard_Counting_Faults_And_Final_Impenitence_Arguments
  imports Lombard_Object_Motive_And_Voluntariness_Arguments
begin

lemma distinct_stages_and_commands_can_concern_one_transgression:
  fixes intent execution :: "'stage"
    and contempt :: "'stage \<Rightarrow> 'contempt"
    and offense :: "'stage \<Rightarrow> 'fault"
    and constitutes :: "'contempt \<Rightarrow> 'fault"
    and prohibition :: "'stage \<Rightarrow> 'command"
  assumes distinctStages: "intent \<noteq> execution"
    and twoPrecepts: "prohibition intent \<noteq> prohibition execution"
    and commonGround: "contempt intent = contempt execution"
    and counting: "\<forall>a. offense a = constitutes (contempt a)"
  shows "(intent \<noteq> execution \<and> prohibition intent \<noteq> prohibition execution) \<and> offense intent = offense execution"
  using assms by metis

lemma a_completed_fault_can_persist_as_liability_after_the_act_ceases:
  fixes deed :: "'offense"
    and committed occurring repented liable :: "'offense \<Rightarrow> bool"
  assumes history: "committed deed"
    and ended: "\<not> occurring deed"
    and unrepented: "\<not> repented deed"
    and retention: "\<forall>x. committed x \<longrightarrow> \<not> repented x \<longrightarrow> liable x"
  shows "liable deed \<and> \<not> (\<forall>x. liable x \<longrightarrow> occurring x)"
  using assms by metis

lemma capital_vices_can_mediate_the_origin_of_particular_faults:
  fixes pride fault :: "'vice"
    and capital :: "'vice \<Rightarrow> bool"
    and origin :: "'vice \<Rightarrow> 'vice \<Rightarrow> bool"
  assumes mediator: "\<exists>v. capital v \<and> origin v fault"
    and rooted: "\<forall>v. capital v \<longrightarrow> origin pride v"
    and ancestry: "\<forall>x y z. origin x y \<longrightarrow> origin y z \<longrightarrow> origin x z"
  shows "origin pride fault"
  using assms by metis

lemma opposite_motivations_supply_distinct_witnesses_to_each_root_claim:
  fixes a b :: "'person"
    and pride greed :: "'vice"
    and origin :: "'person \<Rightarrow> 'vice \<Rightarrow> 'vice \<Rightarrow> bool"
  assumes wealthForRank: "origin a pride greed"
    and rankForWealth: "origin b greed pride"
    and differentMotive: "\<not> origin a greed pride"
  shows "(\<exists>p. origin p pride greed) \<and> (\<exists>p. origin p greed pride) \<and> a \<noteq> b"
  using assms by metis

lemma a_converted_obstinate_person_disproves_universal_irremissibility_in_the_broad_sense:
  fixes convert :: "'person"
    and obstinate converted remitted broadSense :: "'person \<Rightarrow> bool"
  assumes past: "obstinate convert"
    and turning: "converted convert"
    and firstSchool: "\<forall>p. obstinate p \<longrightarrow> broadSense p"
    and pardon: "\<forall>p. converted p \<longrightarrow> remitted p"
  shows "\<exists>p. broadSense p \<and> remitted p"
  using assms by metis

lemma a_living_sinner_with_an_open_future_is_an_object_of_prayer:
  fixes sinner :: "'person"
    and living disclosed mayTurn judgeFinal prayFor :: "'person \<Rightarrow> bool"
  assumes alive: "living sinner"
    and ordinary: "\<not> disclosed sinner"
    and patience: "\<forall>p. living p \<longrightarrow> mayTurn p"
    and limit: "\<forall>p. judgeFinal p \<longrightarrow> disclosed p \<or> \<not> mayTurn p"
    and prayer: "\<forall>p. mayTurn p \<longrightarrow> \<not> judgeFinal p \<longrightarrow> prayFor p"
  shows "\<not> judgeFinal sinner \<and> prayFor sinner"
  using assms by metis

lemma distinct_appropriations_of_offenses_preserve_the_one_divine_perfection:
  fixes power wisdom :: "'name"
    and father son :: "'person"
    and god :: "'reality"
    and denotes :: "'name \<Rightarrow> 'reality"
    and toPerson :: "'name \<Rightarrow> 'person"
    and essential :: "'name \<Rightarrow> bool"
    and injured :: "'reality \<Rightarrow> bool"
  assumes names: "power \<noteq> wisdom"
    and strongName: "essential power"
    and wiseName: "essential wisdom"
    and simplicity: "\<forall>n. essential n \<longrightarrow> denotes n = god"
    and paternal: "toPerson power = father"
    and filial: "toPerson wisdom = son"
    and persons: "father \<noteq> son"
    and againstPower: "injured (denotes power)"
  shows "injured (denotes wisdom) \<and> toPerson power \<noteq> toPerson wisdom"
proof -
  have shared: "denotes power = denotes wisdom \<and> toPerson power \<noteq> toPerson wisdom"
    by (rule distinct_appropriations_of_power_and_wisdom_signify_one_perfection[OF names strongName wiseName simplicity paternal filial persons])
  show ?thesis using shared againstPower by simp
qed

lemma two_roots_can_reach_every_kind_of_fault_through_different_occurrences:
  fixes kind :: "'fault \<Rightarrow> 'kind"
    and fromPride fromGreed :: "'fault \<Rightarrow> bool"
  assumes prideRange: "\<forall>k. \<exists>f. kind f = k \<and> fromPride f"
    and greedRange: "\<forall>k. \<exists>f. kind f = k \<and> fromGreed f"
    and different: "\<exists>f. fromPride f \<and> \<not> fromGreed f"
  shows "(\<forall>k. (\<exists>f. kind f = k \<and> fromPride f) \<and> (\<exists>f. kind f = k \<and> fromGreed f)) \<and> \<not> (\<forall>f. fromPride f \<longrightarrow> fromGreed f)"
  using assms by metis

lemma the_stricter_school_requires_final_impenitence_for_its_inference_about_ineffectual_intercession:
  fixes subject :: "'person"
    and obstinate finallyImpenitent pardoned aidedTowardPardon :: "'person \<Rightarrow> bool"
  assumes hardness: "obstinate subject"
    and finality: "finallyImpenitent subject"
    and account: "\<forall>p. obstinate p \<longrightarrow> finallyImpenitent p \<longrightarrow> \<not> pardoned p"
    and benefit: "\<forall>p. aidedTowardPardon p \<longrightarrow> pardoned p"
  shows "\<not> pardoned subject \<and> \<not> aidedTowardPardon subject"
  using assms by metis

lemma the_omission_and_ignorance_readings_of_delict_can_classify_the_same_case_differently:
  fixes knowingOmission unknowingCommission :: "'fault"
    and omission ignorant :: "'fault \<Rightarrow> bool"
  assumes omitted: "omission knowingOmission"
    and deliberate: "\<not> ignorant knowingOmission"
    and committed: "\<not> omission unknowingCommission"
    and unaware: "ignorant unknowingCommission"
  shows "knowingOmission \<noteq> unknowingCommission \<and> \<not> (\<forall>f. omission f \<longrightarrow> ignorant f) \<and> \<not> (\<forall>f. ignorant f \<longrightarrow> omission f)"
  using assms by metis

lemma the_psalmic_division_of_mortal_faults_leaves_room_for_a_rightly_ordered_fear:
  fixes reverence :: "'case"
    and mortal fears wrongfulFear wrongfulDesire :: "'case \<Rightarrow> bool"
  assumes division: "\<forall>x. mortal x \<longrightarrow> wrongfulFear x \<or> wrongfulDesire x"
    and rightFear: "fears reverence \<and> \<not> wrongfulFear reverence"
    and rightDesire: "\<not> wrongfulDesire reverence"
  shows "(fears reverence \<and> \<not> mortal reverence) \<and> \<not> (\<forall>x. fears x \<longrightarrow> mortal x)"
  using assms by metis

lemma speech_and_deed_proceeding_from_one_intention_can_share_a_motive_while_differing_in_mode:
  fixes thought utterance deed :: "'occurrence"
    and speechMode deedMode :: "'mode"
    and motive :: "'occurrence \<Rightarrow> 'motive"
    and mode :: "'occurrence \<Rightarrow> 'mode"
    and expresses :: "'occurrence \<Rightarrow> 'occurrence \<Rightarrow> bool"
  assumes common: "expresses utterance thought \<and> expresses deed thought"
    and retained: "\<forall>x t. expresses x t \<longrightarrow> motive x = motive t"
    and word: "mode utterance = speechMode"
    and act: "mode deed = deedMode"
    and distinctModes: "speechMode \<noteq> deedMode"
  shows "motive utterance = motive deed \<and> mode utterance \<noteq> mode deed \<and> \<not> (\<forall>x y. motive x = motive y \<longrightarrow> mode x = mode y)"
  using assms by metis

lemma perjury_and_unworthy_sacramental_participation_can_offend_against_god_in_different_modes:
  fixes perjury abuse :: "'offense"
    and god :: "'party"
    and speech deed :: "'mode"
    and party :: "'offense \<Rightarrow> 'party"
    and mode :: "'offense \<Rightarrow> 'mode"
    and profanesName usurpsSacred :: "'offense \<Rightarrow> bool"
  assumes oath: "profanesName perjury"
    and participation: "usurpsSacred abuse"
    and sacred: "\<forall>x. profanesName x \<or> usurpsSacred x \<longrightarrow> party x = god"
    and word: "mode perjury = speech"
    and action: "mode abuse = deed"
    and distinctModes: "speech \<noteq> deed"
  shows "(party perjury = god \<and> party abuse = god) \<and> mode perjury \<noteq> mode abuse \<and> \<not> (\<forall>x y. party x = party y \<longrightarrow> mode x = mode y)"
  using assms by metis

lemma a_habit_can_persist_across_different_occurrences_each_of_which_has_a_mode_of_expression:
  fixes first later :: "'occurrence"
    and custom :: "'habit"
    and expressiveMode :: "'mode"
    and mode :: "'occurrence \<Rightarrow> 'mode"
    and enacts :: "'occurrence \<Rightarrow> 'habit \<Rightarrow> bool"
    and before :: "'occurrence \<Rightarrow> 'occurrence \<Rightarrow> bool"
  assumes earlier: "before first later"
    and strictOrder: "\<forall>x. \<not> before x x"
    and repeated: "enacts first custom \<and> enacts later custom"
    and manifest: "mode later = expressiveMode"
  shows "(\<exists>x. x \<noteq> later \<and> enacts x custom) \<and> (enacts later custom \<and> mode later = expressiveMode) \<and> \<not> (\<forall>x y. enacts x custom \<longrightarrow> enacts y custom \<longrightarrow> x = y)"
  using assms by metis

lemma the_temporal_liability_of_a_venial_fault_excludes_both_freedom_from_any_debt_and_liability_to_eternal_death:
  fixes light grave :: "'fault"
    and temporal eternal :: "'debt"
    and owes :: "'fault \<Rightarrow> 'debt \<Rightarrow> bool"
    and venial mortal :: "'fault \<Rightarrow> bool"
  assumes lesser: "venial light"
    and greater: "mortal grave"
    and lesserMeasure: "\<forall>f. venial f \<longrightarrow> owes f temporal \<and> \<not> owes f eternal"
    and greaterMeasure: "\<forall>f. mortal f \<longrightarrow> owes f eternal"
  shows "(owes light temporal \<and> \<not> owes light eternal \<and> owes grave eternal) \<and> (light \<noteq> grave \<and> temporal \<noteq> eternal) \<and> \<not> (\<forall>f. (\<exists>d. owes f d) \<longrightarrow> owes f eternal)"
  using assms by metis

lemma gregorys_two_pauline_witnesses_distinguish_claiming_to_produce_a_gift_from_claiming_to_have_earned_it:
  fixes selfOrigin earnedGift :: "'claim"
    and recognizesGiver assertsOwnDesert reportsSelfOrigin proud :: "'claim \<Rightarrow> bool"
  assumes firstOrigin: "reportsSelfOrigin selfOrigin"
    and exclusion: "\<forall>c. reportsSelfOrigin c \<longrightarrow> \<not> recognizesGiver c"
    and acknowledges: "recognizesGiver earnedGift"
    and merit: "assertsOwnDesert earnedGift"
    and firstMark: "\<forall>c. reportsSelfOrigin c \<longrightarrow> proud c"
    and secondMark: "\<forall>c. recognizesGiver c \<longrightarrow> assertsOwnDesert c \<longrightarrow> proud c"
  shows "(proud selfOrigin \<and> \<not> recognizesGiver selfOrigin \<and> proud earnedGift \<and> recognizesGiver earnedGift \<and> selfOrigin \<noteq> earnedGift) \<and> \<not> (\<forall>c. proud c \<longrightarrow> \<not> recognizesGiver c)"
  using assms by metis

lemma laodiceas_unpossessed_riches_and_the_pharisees_claim_to_singular_excellence_test_different_forms_of_pride:
  fixes speaker pharisee other :: "'person"
    and riches discipline :: "'good"
    and has claims :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and looksDownOn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and claimsExclusive :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes boast: "claims speaker riches"
    and poverty: "\<not> has speaker riches"
    and own: "has pharisee discipline"
    and exclusive: "claimsExclusive pharisee discipline"
    and contempt: "looksDownOn pharisee other"
    and neighbor: "pharisee \<noteq> other"
  shows "(claims speaker riches \<and> \<not> has speaker riches) \<and> (has pharisee discipline \<and> claimsExclusive pharisee discipline \<and> (\<exists>p. p \<noteq> pharisee \<and> looksDownOn pharisee p)) \<and> \<not> (\<forall>p g. claimsExclusive p g \<longrightarrow> \<not> has p g)"
  using assms by metis

lemma the_absence_of_an_instruction_to_pray_in_john_does_not_settle_the_final_condition_of_a_living_person:
  fixes sinner :: "'person"
    and living disclosed mayTurn judgeFinal prayFor explicitlyEnjoined :: "'person \<Rightarrow> bool"
  assumes alive: "living sinner"
    and ordinary: "\<not> disclosed sinner"
    and patience: "\<forall>p. living p \<longrightarrow> mayTurn p"
    and limit: "\<forall>p. judgeFinal p \<longrightarrow> disclosed p \<or> \<not> mayTurn p"
    and intercession: "\<forall>p. mayTurn p \<longrightarrow> \<not> judgeFinal p \<longrightarrow> prayFor p"
    and noSpecificInstruction: "\<not> explicitlyEnjoined sinner"
  shows "(\<not> explicitlyEnjoined sinner \<and> \<not> judgeFinal sinner \<and> prayFor sinner) \<and> \<not> (\<forall>p. \<not> explicitlyEnjoined p \<longrightarrow> \<not> prayFor p)"
proof -
 note ordinaryCase = a_living_sinner_with_an_open_future_is_an_object_of_prayer[where sinner=sinner and living=living and disclosed=disclosed and mayTurn=mayTurn and judgeFinal=judgeFinal and prayFor=prayFor, OF alive ordinary patience limit intercession]
 show ?thesis using ordinaryCase noSpecificInstruction by blast
qed

lemma ambroses_explanation_of_blasphemy_distinguishes_mistaking_christs_visible_humanity_from_ascribing_the_spirits_work_to_beelzebub:
  fixes mistaken denier :: "'case"
    and misjudgesHumanity denigratesSpirit creditsBeelzebub fullSacrilege excludedWhilePersisting deniesFatherAndSon :: "'case \<Rightarrow> bool"
  assumes first: "misjudgesHumanity mistaken"
    and openPardon: "\<forall>p. misjudgesHumanity p \<longrightarrow> \<not> excludedWhilePersisting p"
    and denial: "denigratesSpirit denier"
    and attribution: "creditsBeelzebub denier"
    and ambrose: "\<forall>p. denigratesSpirit p \<longrightarrow> creditsBeelzebub p \<longrightarrow> fullSacrilege p"
    and impediment: "\<forall>p. fullSacrilege p \<longrightarrow> excludedWhilePersisting p"
    and oneSpirit: "\<forall>p. denigratesSpirit p \<longrightarrow> deniesFatherAndSon p"
  shows "(\<not> excludedWhilePersisting mistaken \<and> fullSacrilege denier \<and> excludedWhilePersisting denier \<and> mistaken \<noteq> denier) \<and> deniesFatherAndSon denier"
  using assms by metis

lemma attributing_a_known_work_of_grace_to_beelzebub_can_meet_augustines_description_without_yet_proving_final_impenitence:
  fixes person :: "'person"
    and knowsWork misattributes enviesGrace opposesBrotherhood earlierObstinate repentsBeforeDeath finallyImpenitent :: "'person \<Rightarrow> bool"
  assumes knowledge: "knowsWork person"
    and charge: "misattributes person"
    and concord: "\<forall>p. knowsWork p \<longrightarrow> misattributes p \<longrightarrow> enviesGrace p \<and> opposesBrotherhood p"
    and classification: "\<forall>p. enviesGrace p \<longrightarrow> opposesBrotherhood p \<longrightarrow> earlierObstinate p"
    and conversion: "repentsBeforeDeath person"
    and finality: "\<forall>p. finallyImpenitent p \<longrightarrow> \<not> repentsBeforeDeath p"
  shows "(enviesGrace person \<and> opposesBrotherhood person \<and> earlierObstinate person \<and> \<not> finallyImpenitent person) \<and> \<not> (\<forall>p. earlierObstinate p \<longrightarrow> finallyImpenitent p)"
proof -
 have fit: "enviesGrace person \<and> opposesBrotherhood person" using concord knowledge charge by blast
 have earlier: "earlierObstinate person" using classification fit by blast
 note limit = repentance_excludes_final_impenitence[where penitent=person and wasObstinate=earlierObstinate and repentsBeforeDeath=repentsBeforeDeath and finallyImpenitent=finallyImpenitent, OF earlier conversion finality]
 show ?thesis using limit fit earlier finality conversion by blast
qed

lemma a_failed_petition_for_pardon_and_the_absence_of_an_exhortation_do_not_have_the_same_object:
  fixes penitent minister :: "'person"
    and petition exhortation :: "'act"
    and asksForPardon urgesToSeekPardon :: "'act \<Rightarrow> bool"
    and performedBy :: "'act \<Rightarrow> 'person \<Rightarrow> bool"
    and obtainsPardon :: "'act \<Rightarrow> bool"
  assumes request: "asksForPardon petition"
    and prayer: "performedBy petition penitent"
    and failed: "\<not> obtainsPardon petition"
    and admonition: "urgesToSeekPardon exhortation"
    and address: "performedBy exhortation minister"
    and distinctSpeech: "\<not> urgesToSeekPardon petition"
  shows "(petition \<noteq> exhortation \<and> performedBy petition penitent \<and> performedBy exhortation minister) \<and> \<not> (\<forall>x. asksForPardon x \<longrightarrow> obtainsPardon x) \<and> \<not> (\<forall>x. asksForPardon x \<longrightarrow> urgesToSeekPardon x)"
  using assms by metis

lemma the_two_readings_of_cains_complaint_identify_different_obstacles_and_only_one_supplies_the_comparison_with_divine_pardon:
  fixes pardon burden :: "'reading"
    and reportsExcess excludesPardon exceedsStrength forbidsHope :: "'reading \<Rightarrow> bool"
  assumes latin: "reportsExcess pardon \<and> excludesPardon pardon"
    and penalty: "reportsExcess burden \<and> exceedsStrength burden"
    and openCase: "\<not> excludesPardon burden"
    and pardonReading: "\<forall>r. excludesPardon r \<longrightarrow> forbidsHope r"
  shows "(reportsExcess pardon \<and> forbidsHope pardon) \<and> (reportsExcess burden \<and> exceedsStrength burden) \<and> pardon \<noteq> burden \<and> \<not> (\<forall>r. reportsExcess r \<longrightarrow> excludesPardon r)"
  using assms by metis

lemma despair_and_presumptuous_persistence_can_both_block_repentance_for_opposed_reasons:
  fixes despairing presuming :: "'person"
    and requestsMercy trustsPardon plansToPersist repents expectsImpunity :: "'person \<Rightarrow> bool"
  assumes despair: "\<not> trustsPardon despairing"
    and turning: "\<forall>x. repents x \<longrightarrow> requestsMercy x"
    and expects: "\<forall>x. requestsMercy x \<longrightarrow> trustsPardon x"
    and presumption: "expectsImpunity presuming \<and> plansToPersist presuming"
    and confidence: "\<forall>x. expectsImpunity x \<longrightarrow> trustsPardon x"
    and firm: "\<forall>x. plansToPersist x \<longrightarrow> \<not> repents x"
  shows "(\<not> requestsMercy despairing \<and> \<not> repents despairing) \<and> (trustsPardon presuming \<and> \<not> repents presuming) \<and> despairing \<noteq> presuming \<and> \<not> (\<forall>x. \<not> repents x \<longrightarrow> \<not> trustsPardon x)"
  using assms by metis

lemma judass_acknowledgment_of_innocent_blood_does_not_amount_to_his_humbly_asking_for_pardon:
  fixes judas :: "'person"
    and acknowledges utters regrets humblyAsks repentsForPardon :: "'person \<Rightarrow> bool"
  assumes confession: "acknowledges judas \<and> utters judas"
    and remorse: "regrets judas"
    and despair: "\<not> humblyAsks judas"
    and proper: "\<forall>p. repentsForPardon p \<longrightarrow> humblyAsks p"
  shows "(acknowledges judas \<and> utters judas \<and> regrets judas) \<and> \<not> repentsForPardon judas \<and> \<not> (\<forall>p. acknowledges p \<longrightarrow> utters p \<longrightarrow> regrets p \<longrightarrow> repentsForPardon p)"
  using assms by metis

lemma a_sinner_who_has_not_yet_repented_can_be_an_object_of_prayer_without_being_known_as_finally_impenitent:
  fixes sinner :: "'person"
    and now later :: "'stage"
    and repents :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
    and living disclosed mayTurn judgeFinal prayFor :: "'person \<Rightarrow> bool"
  assumes present: "\<not> repents sinner now"
    and possibleHistory: "repents sinner later"
    and alive: "living sinner"
    and ordinary: "\<not> disclosed sinner"
    and patience: "\<forall>p. living p \<longrightarrow> mayTurn p"
    and limit: "\<forall>p. judgeFinal p \<longrightarrow> disclosed p \<or> \<not> mayTurn p"
    and prayer: "\<forall>p. mayTurn p \<longrightarrow> \<not> judgeFinal p \<longrightarrow> prayFor p"
  shows "(\<not> repents sinner now \<and> repents sinner later \<and> now \<noteq> later) \<and> (\<not> judgeFinal sinner \<and> prayFor sinner) \<and> \<not> (\<forall>p. \<not> repents p now \<longrightarrow> judgeFinal p)"
proof -
  note care = a_living_sinner_with_an_open_future_is_an_object_of_prayer[where sinner=sinner and living=living and disclosed=disclosed and mayTurn=mayTurn and judgeFinal=judgeFinal and prayFor=prayFor, OF alive ordinary patience limit prayer]
  show ?thesis using care present possibleHistory by blast
qed

lemma a_failure_of_fraternal_duty_from_fear_does_not_meet_the_proposed_test_of_envious_opposition_to_grace:
  fixes opponent frightened :: "'person"
    and reconciled failsDuty enviesGrace attacks fromFear stillLoves proposedObstinacy :: "'person \<Rightarrow> bool"
  assumes first: "reconciled opponent \<and> failsDuty opponent \<and> enviesGrace opponent \<and> attacks opponent"
    and second: "reconciled frightened \<and> failsDuty frightened \<and> fromFear frightened \<and> stillLoves frightened"
    and scope: "\<forall>p. proposedObstinacy p \<longleftrightarrow> (reconciled p \<and> enviesGrace p \<and> attacks p)"
    and preserved: "\<forall>p. fromFear p \<longrightarrow> stillLoves p \<longrightarrow> \<not> attacks p"
  shows "(proposedObstinacy opponent \<and> \<not> proposedObstinacy frightened) \<and> (reconciled frightened \<and> failsDuty frightened) \<and> \<not> (\<forall>p. reconciled p \<longrightarrow> failsDuty p \<longrightarrow> proposedObstinacy p)"
  using assms by metis

lemma james_on_the_omitted_good_and_leviticus_on_the_ignorant_assembly_test_both_suggested_divisions_of_fault:
  fixes neglect assembly :: "'fault"
    and omission ignorant calledSin calledDelict :: "'fault \<Rightarrow> bool"
  assumes failure: "omission neglect"
    and knowledge: "\<not> ignorant neglect"
    and commission: "\<not> omission assembly"
    and unaware: "ignorant assembly"
    and james: "calledSin neglect"
    and leviticus: "calledSin assembly \<and> calledDelict assembly"
  shows "(neglect \<noteq> assembly \<and> \<not> (\<forall>f. omission f \<longrightarrow> ignorant f) \<and> \<not> (\<forall>f. ignorant f \<longrightarrow> omission f)) \<and> \<not> (\<forall>f. calledSin f \<longrightarrow> \<not> omission f) \<and> \<not> (\<forall>f. calledSin f \<longrightarrow> \<not> ignorant f) \<and> \<not> (\<forall>f. calledDelict f \<longrightarrow> \<not> calledSin f)"
proof -
 note cases = the_omission_and_ignorance_readings_of_delict_can_classify_the_same_case_differently[where knowingOmission=neglect and unknowingCommission=assembly and omission=omission and ignorant=ignorant, OF failure knowledge commission unaware]
 show ?thesis using cases failure knowledge commission unaware james leviticus by blast
qed

lemma one_sacrificial_rule_for_two_contrasted_descriptions_does_not_make_the_descriptions_identical:
  fixes sin delict :: "'description"
    and rite :: "'description \<Rightarrow> 'rule"
    and contrasts :: "'description \<Rightarrow> 'description \<Rightarrow> bool"
  assumes leviticus: "rite sin = rite delict"
    and wording: "contrasts sin delict"
    and significant: "\<forall>s. \<not> contrasts s s"
  shows "(rite sin = rite delict \<and> sin \<noteq> delict) \<and> \<not> (\<forall>x y. rite x = rite y \<longrightarrow> x = y) \<and> \<not> (\<forall>x y. contrasts x y \<longrightarrow> rite x \<noteq> rite y)"
  using assms by metis

lemma the_two_words_can_each_cover_the_other_kind_when_a_text_names_only_one_in_connection_with_remission:
  fixes remission justification :: "'passage"
    and neglect wrongdoing :: "'fault"
    and strictDelict strictSin :: "'fault \<Rightarrow> bool"
    and callsDelict callsSin addresses :: "'passage \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes first: "strictDelict neglect \<and> \<not> strictSin neglect"
    and second: "strictSin wrongdoing \<and> \<not> strictDelict wrongdoing"
    and remits: "addresses remission neglect"
    and justifies: "addresses justification wrongdoing"
    and baptismalName: "\<forall>f. addresses remission f \<longrightarrow> callsSin remission f"
    and paulineName: "\<forall>f. addresses justification f \<longrightarrow> callsDelict justification f"
  shows "(callsSin remission neglect \<and> callsDelict justification wrongdoing \<and> neglect \<noteq> wrongdoing) \<and> \<not> (\<forall>p f. callsSin p f \<longrightarrow> strictSin f) \<and> \<not> (\<forall>p f. callsDelict p f \<longrightarrow> strictDelict f)"
  using assms by metis

end
