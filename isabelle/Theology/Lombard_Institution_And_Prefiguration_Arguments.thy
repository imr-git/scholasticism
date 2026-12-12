theory Lombard_Institution_And_Prefiguration_Arguments
  imports Lombard_Oath_Obligation_And_Grace_Arguments
begin

lemma a_figure_can_bear_the_broad_sacramental_name_without_meeting_the_strict_criterion:
  fixes figure :: "'rite"
    and signifies broad proper confers :: "'rite \<Rightarrow> bool"
  assumes figureOfSacred: "signifies figure"
    and usage: "\<forall>x. signifies x \<longrightarrow> broad x"
    and limited: "\<not> confers figure"
    and efficacy: "\<forall>x. proper x \<longrightarrow> confers x"
  shows "broad figure \<and> \<not> proper figure"
  using assms by metis

lemma a_divinely_instituted_means_of_grace_does_not_limit_the_giver_to_that_means:
  fixes extraordinary :: "'case"
    and grace usesMeans :: "'case \<Rightarrow> bool"
    and instituted :: "bool"
  assumes ordinance: "instituted"
    and possibleGift: "grace extraordinary"
    and outsideMeans: "\<not> usesMeans extraordinary"
  shows "instituted \<and> \<not> (\<forall>x. grace x \<longrightarrow> usesMeans x)"
  using assms by metis

lemma equal_remission_in_two_rites_does_not_imply_equal_help_for_good_works:
  fixes earlier later :: "'rite"
    and remits assists :: "'rite \<Rightarrow> bool"
  assumes former: "remits earlier"
    and presentRite: "remits later"
    and limited: "\<not> assists earlier"
    and fuller: "assists later"
  shows "remits earlier \<and> remits later \<and> earlier \<noteq> later \<and> \<not> (\<forall>r. remits r \<longrightarrow> assists r)"
  using assms by metis

lemma the_eighth_day_rule_leaves_the_hypothesis_of_an_emergency_exception_open:
  fixes urgent :: "'case"
    and ordinary early blameworthy :: "'case \<Rightarrow> bool"
  assumes exception: "\<not> ordinary urgent"
    and acted: "early urgent"
    and ordinaryRule: "\<forall>x. ordinary x \<longrightarrow> early x \<longrightarrow> blameworthy x"
    and conjecturedPermission: "\<forall>x. \<not> ordinary x \<longrightarrow> \<not> blameworthy x"
  shows "(\<forall>x. ordinary x \<longrightarrow> early x \<longrightarrow> blameworthy x) \<and> \<not> (\<forall>x. early x \<longrightarrow> blameworthy x)"
  using assms by metis

lemma an_institution_can_acquire_a_remedial_end_after_its_original_office:
  fixes innocence fallen :: "'stage"
    and office remedy corruption :: "'stage \<Rightarrow> bool"
  assumes originalOffice: "office innocence"
    and originalIntegrity: "\<not> corruption innocence"
    and remedialEnd: "\<forall>t. remedy t \<longrightarrow> corruption t"
    and subsequent: "remedy fallen"
  shows "office innocence \<and> \<not> remedy innocence \<and> remedy fallen"
  using assms by metis

lemma johns_preparatory_washing_is_a_sacrament_in_the_figural_sense:
  fixes john :: "'rite"
    and signifies broad proper confers prepares :: "'rite \<Rightarrow> bool"
  assumes figureOfChrist: "signifies john"
    and nameOfFigures: "\<forall>x. signifies x \<longrightarrow> broad x"
    and waterOnly: "\<not> confers john"
    and properEffect: "\<forall>x. proper x \<longrightarrow> confers x"
    and purpose: "prepares john"
  shows "prepares john \<and> broad john \<and> \<not> proper john"
  using purpose a_figure_can_bear_the_broad_sacramental_name_without_meeting_the_strict_criterion[where figure=john and signifies=signifies and broad=broad and proper=proper and confers=confers, OF figureOfChrist nameOfFigures waterOnly properEffect] by blast

lemma a_first_efficacious_baptism_does_not_repeat_the_earlier_sacramental_effect:
  fixes jordan apostolic :: "'stage"
    and outwardWashing effective :: "'stage \<Rightarrow> bool"
    and repeatEffect :: "bool"
  assumes washed: "outwardWashing jordan"
    and priorLack: "\<not> effective jordan"
    and newGift: "effective apostolic"
    and repetition: "repeatEffect \<longrightarrow> effective jordan"
  shows "outwardWashing jordan \<and> effective apostolic \<and> \<not> repeatEffect"
  using assms by metis

lemma one_circumcision_can_figure_present_spiritual_and_future_bodily_healing:
  fixes rite :: "'sign"
    and present future :: "'reality"
    and signifies :: "'sign \<Rightarrow> 'reality \<Rightarrow> bool"
    and accomplishedNow :: "'reality \<Rightarrow> bool"
  assumes spiritual: "signifies rite present"
    and bodily: "signifies rite future"
    and now: "accomplishedNow present"
    and awaited: "\<not> accomplishedNow future"
  shows "\<exists>x y. x \<noteq> y \<and> signifies rite x \<and> signifies rite y"
  using assms by metis

lemma the_advent_condition_places_the_sacraments_of_grace_after_the_earlier_remedies:
  fixes fall :: "'stage"
    and beforeAdvent institutedNewRites :: "'stage \<Rightarrow> bool"
  assumes first: "beforeAdvent fall"
    and institution: "\<forall>t. institutedNewRites t \<longrightarrow> \<not> beforeAdvent t"
  shows "\<not> institutedNewRites fall \<and> \<not> (\<forall>t. beforeAdvent t \<longrightarrow> institutedNewRites t)"
  using assms by metis

lemma sacramental_teaching_by_visible_things_presupposes_a_change_in_human_apprehension_without_equating_adams_sight_with_final_vision:
  fixes present innocence finalState :: "'state"
    and inwardPresent finalExcellence apprehendsBySign outwardlyPrompted :: "'state \<Rightarrow> bool"
  assumes ordinary: "\<not> inwardPresent present"
    and adam: "inwardPresent innocence"
    and limited: "\<not> finalExcellence innocence"
    and saints: "finalExcellence finalState"
    and instruction: "apprehendsBySign present"
    and visible: "\<forall>s. apprehendsBySign s \<longrightarrow> outwardlyPrompted s"
  shows "(apprehendsBySign present \<and> outwardlyPrompted present) \<and> (innocence \<noteq> present \<and> innocence \<noteq> finalState) \<and> \<not> (\<forall>s. inwardPresent s \<longrightarrow> finalExcellence s)"
proof -
 have distinction: "(innocence \<noteq> present \<and> innocence \<noteq> finalState) \<and> \<not> (\<forall>s. inwardPresent s \<longrightarrow> finalExcellence s)"
  by (rule adams_inward_apprehension_of_the_creator_has_a_mode_distinct_from_hearing_alone_and_from_the_saints_final_vision[OF ordinary adam limited saints])
 show ?thesis using instruction visible distinction by blast
qed

lemma seeking_grace_from_god_through_an_inferior_element_is_compatible_with_obedient_submission_to_its_use:
  fixes element god :: "'thing"
    and source through lower commanded :: "'thing \<Rightarrow> bool"
  assumes author: "source god"
    and instrument: "through element"
    and distinctRoles: "\<not> source element"
    and order: "lower element"
    and obedience: "commanded element"
  shows "(lower element \<and> commanded element \<and> through element) \<and> (source god \<and> god \<noteq> element) \<and> \<not> (\<forall>x. through x \<longrightarrow> source x)"
  using assms by blast

lemma being_occupied_in_a_helpful_work_can_reduce_an_occasion_of_temptation_without_making_every_occupation_helpful:
  fixes rite destructive :: "'exercise"
    and occupies wholesome divertsFromEvil subverts :: "'exercise \<Rightarrow> bool"
  assumes salutary: "occupies rite \<and> wholesome rite"
    and occasion: "\<forall>e. occupies e \<longrightarrow> wholesome e \<longrightarrow> divertsFromEvil e"
    and harmful: "occupies destructive \<and> subverts destructive"
    and opposed: "\<forall>e. subverts e \<longrightarrow> \<not> wholesome e"
  shows "(divertsFromEvil rite \<and> \<not> wholesome destructive) \<and> \<not> (\<forall>e. occupies e \<longrightarrow> wholesome e)"
  using assms by blast

lemma lombard_assigns_baptism_to_the_uninstructed_disciples_and_hands_without_a_new_washing_to_the_believing_disciples_of_john:
  fixes uninstructed believer :: "'person"
    and johns knowsTrinity reliesOnJohn laterWashed hands receivesSpirit :: "'person \<Rightarrow> bool"
  assumes first: "johns uninstructed \<and> \<not> knowsTrinity uninstructed \<and> reliesOnJohn uninstructed"
    and second: "johns believer \<and> knowsTrinity believer \<and> \<not> reliesOnJohn believer"
    and firstTreatment: "\<forall>p. johns p \<longrightarrow> \<not> knowsTrinity p \<longrightarrow> reliesOnJohn p \<longrightarrow> laterWashed p"
    and secondTreatment: "\<forall>p. johns p \<longrightarrow> knowsTrinity p \<longrightarrow> \<not> reliesOnJohn p \<longrightarrow> hands p \<and> \<not> laterWashed p"
    and apostolicGift: "\<forall>p. hands p \<longrightarrow> receivesSpirit p"
  shows "laterWashed uninstructed \<and> (hands believer \<and> receivesSpirit believer \<and> \<not> laterWashed believer) \<and> \<not> (\<forall>p. johns p \<longrightarrow> laterWashed p)"
  using assms by blast

lemma abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had:
  fixes earlier later :: "'stage"
    and justByFaith circumcised sealed :: "'stage \<Rightarrow> bool"
  assumes abraham: "justByFaith earlier \<and> \<not> circumcised earlier"
    and laterRite: "circumcised later"
    and sealingRule: "\<forall>s. circumcised s \<longrightarrow> justByFaith earlier \<longrightarrow> sealed s"
  shows "(justByFaith earlier \<and> \<not> circumcised earlier) \<and> (circumcised later \<and> sealed later) \<and> \<not> (\<forall>s. justByFaith s \<longrightarrow> circumcised s)"
  using assms by blast

lemma bedes_expectant_rest_distinguishes_remission_from_immediate_entrance_into_heaven:
  fixes earlier :: "'person"
    and remedy cleansed rested awaiting entered :: "'person \<Rightarrow> bool"
  assumes caseGiven: "remedy earlier \<and> rested earlier"
    and healing: "\<forall>p. remedy p \<longrightarrow> cleansed p"
    and bosom: "\<forall>p. rested p \<longrightarrow> awaiting p"
    and hope: "\<forall>p. awaiting p \<longrightarrow> \<not> entered p"
  shows "(cleansed earlier \<and> rested earlier \<and> awaiting earlier \<and> \<not> entered earlier) \<and> \<not> (\<forall>p. cleansed p \<longrightarrow> entered p)"
  using assms by blast

lemma the_earlier_child_and_the_adult_woman_distinguish_parental_faith_and_ones_own_faith_from_personal_circumcision:
  fixes child adult :: "'person"
    and priorInstitution circumcised ownFaithWork parentalFaith remedy :: "'person \<Rightarrow> bool"
  assumes earlierChild: "\<not> priorInstitution child \<and> parentalFaith child"
    and ownCase: "ownFaithWork adult \<and> \<not> circumcised adult"
    and ancient: "\<forall>p. parentalFaith p \<longrightarrow> remedy p"
    and adultFaith: "\<forall>p. ownFaithWork p \<longrightarrow> remedy p"
    and institution: "\<forall>p. circumcised p \<longrightarrow> priorInstitution p"
  shows "(parentalFaith child \<and> remedy child \<and> \<not> circumcised child) \<and> (ownFaithWork adult \<and> remedy adult \<and> \<not> circumcised adult) \<and> (\<exists>p. remedy p \<and> \<not> circumcised p)"
proof -
 have child_remedy: "remedy child" using ancient earlierChild by blast
 have before: "\<not> priorInstitution child" using earlierChild by blast
 note witness = a_remedy_before_circumcision_exceeds_the_later_rite[where early=child and hasRemedy=remedy and circumcised=circumcised and riteInstituted=priorInstitution, OF child_remedy before institution]
 show ?thesis using witness earlierChild child_remedy ownCase adultFaith institution by blast
qed

lemma the_covenantal_mark_can_identify_a_people_and_manifest_obedience_without_producing_the_faith_it_marks:
  fixes before after :: "'stage"
    and faith circumcised sealed obeys marked commanded :: "'stage \<Rightarrow> bool"
  assumes prior: "faith before \<and> \<not> circumcised before"
    and received: "circumcised after"
    and mandate: "commanded after"
    and sealingRule: "\<forall>s. circumcised s \<longrightarrow> faith before \<longrightarrow> sealed s"
    and test: "\<forall>s. commanded s \<longrightarrow> circumcised s \<longrightarrow> obeys s"
    and people: "\<forall>s. circumcised s \<longrightarrow> marked s"
  shows "(sealed after \<and> obeys after \<and> marked after) \<and> \<not> (\<forall>s. faith s \<longrightarrow> marked s \<and> circumcised s)"
proof -
 note order = abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had[where earlier=before and later=after and justByFaith=faith and circumcised=circumcised and sealed=sealed, OF prior received sealingRule]
 show ?thesis using order mandate received test people by blast
qed

lemma the_site_of_an_earlier_disobedience_can_supply_a_reason_for_the_placement_of_a_later_sign_of_obedience:
  fixes site :: "'part"
    and disorderFelt receivedFromParents signifiesObedience remediesOriginal fittingCorrection fittingRemedy :: "'part \<Rightarrow> bool"
  assumes fall: "disorderFelt site"
    and origin: "receivedFromParents site"
    and sign: "signifiesObedience site \<and> remediesOriginal site"
    and correction: "\<forall>p. disorderFelt p \<longrightarrow> signifiesObedience p \<longrightarrow> fittingCorrection p"
    and remedial: "\<forall>p. receivedFromParents p \<longrightarrow> remediesOriginal p \<longrightarrow> fittingRemedy p"
  shows "fittingCorrection site \<and> fittingRemedy site"
  using assms by blast

lemma lombard_allows_the_already_just_to_receive_increase_at_baptism_while_abraham_receives_a_seal:
  fixes circ baptism :: "'rite"
    and remits assists alreadyJust sealOnly augments :: "'rite \<Rightarrow> bool"
  assumes remission: "remits circ \<and> remits baptism"
    and grace: "\<not> assists circ \<and> assists baptism"
    and abraham: "alreadyJust circ \<and> sealOnly circ"
    and christian: "alreadyJust baptism"
    and sealingRule: "\<forall>r. sealOnly r \<longrightarrow> \<not> augments r"
    and fullness: "\<forall>r. alreadyJust r \<longrightarrow> assists r \<longrightarrow> augments r"
  shows "(remits circ \<and> remits baptism \<and> circ \<noteq> baptism) \<and> (alreadyJust circ \<and> sealOnly circ \<and> \<not> augments circ) \<and> (alreadyJust baptism \<and> augments baptism) \<and> \<not> (\<forall>r. remits r \<longrightarrow> assists r)"
proof -
 have rem1: "remits circ" and rem2: "remits baptism" using remission by blast+
 have limited: "\<not> assists circ" and fuller: "assists baptism" using grace by blast+
 note different = equal_remission_in_two_rites_does_not_imply_equal_help_for_good_works[where earlier=circ and later=baptism and remits=remits and assists=assists, OF rem1 rem2 limited fuller]
 show ?thesis using different abraham christian sealingRule fullness fuller by blast
qed

lemma the_samaritans_bandages_can_remedy_present_wounds_without_making_the_bandages_the_state_of_complete_health:
  fixes inherited personal :: "'wound"
    and pilgrimage healed :: "'stage"
    and treated :: "'wound \<Rightarrow> 'stage \<Rightarrow> bool"
    and perfectHealth needsBandage :: "'stage \<Rightarrow> bool"
  assumes wounds: "treated inherited pilgrimage \<and> treated personal pilgrimage"
    and treatment: "\<forall>w t. treated w t \<longrightarrow> needsBandage t"
    and recovery: "perfectHealth healed"
    and completion: "\<forall>t. perfectHealth t \<longrightarrow> \<not> needsBandage t"
  shows "((treated inherited pilgrimage \<and> treated personal pilgrimage) \<and> needsBandage pilgrimage \<and> \<not> perfectHealth pilgrimage) \<and> (perfectHealth healed \<and> \<not> needsBandage healed) \<and> pilgrimage \<noteq> healed"
  using assms by metis

lemma a_sacramental_sign_can_name_a_sacred_reality_without_making_every_sacred_reality_a_sign_in_that_use:
  fixes rite mystery :: "'thing"
    and signifies :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and sacred :: "'thing \<Rightarrow> bool"
  assumes visible: "signifies rite mystery"
    and holy: "sacred mystery"
    and atRest: "\<not> (\<exists>x. signifies mystery x)"
  shows "(\<exists>x. signifies rite x \<and> sacred x) \<and> (sacred mystery \<and> \<not> (\<exists>x. signifies mystery x \<and> sacred x)) \<and> rite \<noteq> mystery"
  using assms by blast

lemma ritual_purification_can_restore_temple_access_while_the_purifying_rite_lacks_the_power_to_justify:
  fixes ashes :: "'rite"
    and defiled clean :: "'stage"
    and barredFromTemple mayEnter :: "'stage \<Rightarrow> bool"
    and removedBy :: "'rite \<Rightarrow> 'stage \<Rightarrow> bool"
    and sacredSign broadSacrament strictSacrament justifies :: "'rite \<Rightarrow> bool"
  assumes contamination: "barredFromTemple defiled"
    and wash: "removedBy ashes clean"
    and restores: "\<forall>r t. removedBy r t \<longrightarrow> mayEnter t"
    and bar: "\<forall>t. barredFromTemple t \<longrightarrow> \<not> mayEnter t"
    and figure: "sacredSign ashes"
    and broadName: "\<forall>r. sacredSign r \<longrightarrow> broadSacrament r"
    and limited: "\<not> justifies ashes"
    and efficacy: "\<forall>r. strictSacrament r \<longrightarrow> justifies r"
  shows "(\<not> mayEnter defiled \<and> mayEnter clean) \<and> (broadSacrament ashes \<and> \<not> strictSacrament ashes) \<and> \<not> (\<forall>r t. removedBy r t \<longrightarrow> justifies r)"
proof -
 note legal = a_figure_can_bear_the_broad_sacramental_name_without_meeting_the_strict_criterion[where figure=ashes and signifies=sacredSign and broad=broadSacrament and proper=strictSacrament and confers=justifies, OF figure broadName limited efficacy]
 show ?thesis using legal contamination wash restores bar limited by blast
qed

lemma a_figure_offered_in_faith_need_not_itself_be_the_cause_of_the_offerers_justification:
  fixes offerer :: "'person"
    and offering :: "'rite"
    and performs :: "'person \<Rightarrow> 'rite \<Rightarrow> bool"
    and faith charity :: "'person \<Rightarrow> bool"
    and institutedToJustify causesJustification :: "'rite \<Rightarrow> bool"
  assumes celebration: "performs offerer offering"
    and disposition: "faith offerer \<and> charity offerer"
    and purpose: "\<not> institutedToJustify offering"
    and cause: "\<forall>r. causesJustification r \<longrightarrow> institutedToJustify r"
  shows "(\<exists>p r. performs p r \<and> faith p \<and> charity p \<and> \<not> causesJustification r) \<and> \<not> (\<forall>p r. performs p r \<longrightarrow> faith p \<longrightarrow> charity p \<longrightarrow> causesJustification r)"
  using assms by blast

lemma marriage_is_a_remedy_in_lombards_classification_while_the_assisting_grace_attributed_to_baptism_has_a_distinct_scope:
  fixes baptism marriage eucharist orders :: "'rite"
    and remedy assists strengthens :: "'rite \<Rightarrow> bool"
  assumes baptismal: "remedy baptism \<and> assists baptism"
    and marital: "remedy marriage \<and> \<not> assists marriage"
    and support: "strengthens eucharist \<and> strengthens orders"
  shows "(remedy marriage \<and> \<not> assists marriage) \<and> (remedy baptism \<and> assists baptism) \<and> (strengthens eucharist \<and> strengthens orders) \<and> \<not> (\<forall>r. remedy r \<longrightarrow> assists r) \<and> baptism \<noteq> marriage"
  using assms by metis

lemma the_remedial_office_acquired_after_the_fall_does_not_make_the_original_institution_of_marriage_dependent_on_sin:
  fixes innocence fallen :: "'stage"
    and office marriagePresent remedy corruption :: "'stage \<Rightarrow> bool"
  assumes firstOffice: "office innocence"
    and clear: "\<not> corruption innocence"
    and need: "\<forall>t. remedy t \<longrightarrow> corruption t"
    and later: "remedy fallen"
    and initial: "\<forall>t. office t \<longrightarrow> marriagePresent t"
    and laterPresence: "\<forall>t. remedy t \<longrightarrow> marriagePresent t"
  shows "(marriagePresent innocence \<and> \<not> remedy innocence) \<and> (marriagePresent fallen \<and> remedy fallen) \<and> \<not> (\<forall>t. marriagePresent t \<longrightarrow> remedy t)"
proof -
 note stages = an_institution_can_acquire_a_remedial_end_after_its_original_office[where innocence=innocence and fallen=fallen and office=office and remedy=remedy and corruption=corruption, OF firstOffice clear need later]
 show ?thesis using stages initial laterPresence by blast
qed

lemma the_masters_list_places_confirmation_second_and_eucharist_third_among_the_seven_rites:
  fixes baptism confirmation eucharist penance anointing orders marriage :: "'rite"
    and rites :: "'rite list"
  assumes enumeration: "rites = [baptism, confirmation, eucharist, penance, anointing, orders, marriage]"
    and distinct: "confirmation \<noteq> eucharist"
  shows "length rites = 7 \<and> take 2 (drop 1 rites) = [confirmation, eucharist] \<and> take 2 (drop 1 rites) \<noteq> [eucharist, confirmation]"
  using enumeration distinct by simp

lemma the_order_of_the_seven_rites_preserves_the_distinct_examples_of_remedy_and_strengthening:
  fixes baptism confirmation eucharist penance anointing orders marriage :: "'rite"
    and rites :: "'rite list"
    and remedy assists strengthens :: "'rite \<Rightarrow> bool"
  assumes enumeration: "rites = [baptism, confirmation, eucharist, penance, anointing, orders, marriage]"
    and distinct: "confirmation \<noteq> eucharist"
    and baptismal: "remedy baptism \<and> assists baptism"
    and marital: "remedy marriage \<and> \<not> assists marriage"
    and support: "strengthens eucharist \<and> strengthens orders"
  shows "(take 2 (drop 1 rites) = [confirmation, eucharist] \<and> take 2 (drop 1 rites) \<noteq> [eucharist, confirmation]) \<and> (remedy marriage \<and> \<not> assists marriage) \<and> (strengthens eucharist \<and> strengthens orders) \<and> \<not> (\<forall>r. remedy r \<longrightarrow> assists r)"
proof -
 note sequence = the_masters_list_places_confirmation_second_and_eucharist_third_among_the_seven_rites[where baptism=baptism and confirmation=confirmation and eucharist=eucharist and penance=penance and anointing=anointing and orders=orders and marriage=marriage and rites=rites, OF enumeration distinct]
 note kinds = marriage_is_a_remedy_in_lombards_classification_while_the_assisting_grace_attributed_to_baptism_has_a_distinct_scope[where baptism=baptism and marriage=marriage and eucharist=eucharist and orders=orders and remedy=remedy and assists=assists and strengthens=strengthens, OF baptismal marital support]
 show ?thesis using sequence kinds by blast
qed

lemma requiring_words_and_an_element_in_each_rite_does_not_require_the_same_element_in_baptism_and_confirmation:
  fixes baptism confirmation :: "'rite"
    and water chrism :: "'element"
    and words :: "'rite \<Rightarrow> bool"
    and matter :: "'rite \<Rightarrow> 'element"
    and rite :: "'rite \<Rightarrow> bool"
  assumes baptismal: "rite baptism"
    and confirming: "rite confirmation"
    and required: "\<forall>r. rite r \<longrightarrow> words r"
    and waterAt: "matter baptism = water"
    and chrismAt: "matter confirmation = chrism"
    and different: "water \<noteq> chrism"
  shows "(words baptism \<and> words confirmation \<and> matter baptism \<noteq> matter confirmation) \<and> (\<forall>r. rite r \<longrightarrow> (\<exists>x. matter r = x \<and> words r)) \<and> \<not> (\<exists>x. \<forall>r. rite r \<longrightarrow> matter r = x)"
  using assms by metis

lemma the_two_biblical_cases_of_a_stone_and_their_typology_leave_open_an_unreported_performance_with_a_different_instrument:
  fixes zipporah joshua other :: "'event"
    and rite :: "'sign"
    and present future :: "'reality"
    and signifies :: "'sign \<Rightarrow> 'reality \<Rightarrow> bool"
    and fulfilled :: "'reality \<Rightarrow> bool"
  assumes first: "other \<noteq> zipporah"
    and second: "other \<noteq> joshua"
    and spiritual: "signifies rite present"
    and bodily: "signifies rite future"
    and now: "fulfilled present"
    and awaited: "\<not> fulfilled future"
  shows "(\<exists>x y. x \<noteq> y \<and> signifies rite x \<and> signifies rite y) \<and> (\<exists>usesStone::'event \<Rightarrow> bool. usesStone zipporah \<and> usesStone joshua \<and> \<not> usesStone other) \<and> (\<exists>usesStone::'event \<Rightarrow> bool. usesStone zipporah \<and> usesStone joshua \<and> usesStone other)"
proof -
 note two = one_circumcision_can_figure_present_spiritual_and_future_bodily_healing[where rite=rite and present=present and future=future and signifies=signifies and accomplishedNow=fulfilled, OF spiritual bodily now awaited]
 have limited: "\<exists>usesStone. usesStone zipporah \<and> usesStone joshua \<and> \<not> usesStone other"
  by (rule exI[of _ "\<lambda>e. e=zipporah \<or> e=joshua"]; use first second in auto)
 have all: "\<exists>usesStone. usesStone zipporah \<and> usesStone joshua \<and> usesStone other"
  by (rule exI[of _ "\<lambda>e. True"]; simp)
 show ?thesis using two limited all by blast
qed

lemma the_rule_for_one_who_reaches_eight_days_and_the_earlier_remedy_give_different_accounts_of_a_child_who_dies_before_the_precept_falls_due:
  fixes infant :: "'child"
    and lastDay :: "'child \<Rightarrow> nat"
    and received parentalFaith offerings :: "'child \<Rightarrow> bool"
    and mastersAnalogy hughsAccount bound :: "'child \<Rightarrow> bool"
  assumes early: "lastDay infant < 8"
    and absence: "\<not> received infant"
    and faith: "parentalFaith infant"
    and offered: "offerings infant"
    and scope: "\<forall>x. bound x \<longrightarrow> 8 \<le> lastDay x"
    and analogy: "\<forall>x. mastersAnalogy x \<longrightarrow> received x"
    and earlierRemedy: "\<forall>x. \<not> bound x \<longrightarrow> parentalFaith x \<longrightarrow> offerings x \<longrightarrow> hughsAccount x"
  shows "(\<not> bound infant \<and> \<not> mastersAnalogy infant \<and> hughsAccount infant) \<and> \<not> (\<forall>x. hughsAccount x \<longrightarrow> received x) \<and> \<not> (\<forall>x. mastersAnalogy x \<longleftrightarrow> hughsAccount x)"
proof -
 have outside: "\<not> bound infant" using early scope by auto
 have excluded: "\<not> mastersAnalogy infant" using analogy absence by blast
 have supplied: "hughsAccount infant" using earlierRemedy outside faith offered by blast
 show ?thesis using outside excluded supplied absence by blast
qed

lemma the_validity_of_a_late_observance_does_not_decide_the_masters_conjecture_about_acting_before_the_prescribed_day:
  fixes urgent late :: "'case"
    and ordinary early blameworthy received valid :: "'case \<Rightarrow> bool"
    and day :: "'case \<Rightarrow> nat"
  assumes exception: "\<not> ordinary urgent"
    and acted: "early urgent"
    and ordinaryRule: "\<forall>x. ordinary x \<longrightarrow> early x \<longrightarrow> blameworthy x"
    and permission: "\<forall>x. \<not> ordinary x \<longrightarrow> \<not> blameworthy x"
    and dayRule: "\<forall>x. early x \<longleftrightarrow> day x < 8"
    and delayed: "8 < day late"
    and performed: "received late"
    and laterEfficacy: "\<forall>x. received x \<longrightarrow> 8 < day x \<longrightarrow> valid x"
  shows "(early urgent \<and> \<not> blameworthy urgent \<and> \<not> (\<forall>x. early x \<longrightarrow> blameworthy x)) \<and> (8 < day late \<and> valid late \<and> \<not> early late) \<and> (\<exists>permitted::'case \<Rightarrow> bool. permitted late \<and> \<not> permitted urgent \<and> (\<forall>x. permitted x \<longrightarrow> \<not> early x))"
proof -
 note openRule = the_eighth_day_rule_leaves_the_hypothesis_of_an_emergency_exception_open[where urgent=urgent and ordinary=ordinary and early=early and blameworthy=blameworthy, OF exception acted ordinaryRule permission]
 have lateNotEarly: "\<not> early late" using dayRule delayed by auto
 have other: "\<exists>permitted. permitted late \<and> \<not> permitted urgent \<and> (\<forall>x. permitted x \<longrightarrow> \<not> early x)"
  by (rule exI[of _ "\<lambda>x. \<not> early x"]; use lateNotEarly acted in auto)
 show ?thesis using openRule exception permission acted delayed laterEfficacy performed lateNotEarly other by blast
qed

end
