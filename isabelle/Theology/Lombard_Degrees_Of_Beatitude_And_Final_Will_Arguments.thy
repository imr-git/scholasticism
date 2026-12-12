theory Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments
  imports Lombard_Mercy_Tribunal_And_Manifestation_Arguments
begin

lemma fulfillment_of_a_disordered_desire_does_not_suffice_for_happiness:
  fixes satisfied :: "'person"
    and obtainsDesired wantsWrongly happy :: "'person \<Rightarrow> bool"
  assumes fulfillment: "obtainsDesired satisfied"
    and disorder: "wantsWrongly satisfied"
    and rectitude: "\<forall>p. happy p \<longrightarrow> \<not> wantsWrongly p"
  shows "\<not> (\<forall>p. obtainsDesired p \<longrightarrow> happy p)"
  using assms by metis

lemma the_two_cities_lack_distinct_conditions_for_carrying_out_a_new_sin:
  fixes blessed lost :: "'person"
    and willsSin canAct carriesOut :: "'person \<Rightarrow> bool"
  assumes goodWill: "\<not> willsSin blessed"
    and noCapacity: "\<not> canAct lost"
    and intent: "\<forall>p. carriesOut p \<longrightarrow> willsSin p"
    and capacity: "\<forall>p. carriesOut p \<longrightarrow> canAct p"
  shows "\<not> carriesOut blessed \<and> \<not> carriesOut lost"
  using assms by metis

lemma the_joy_of_the_intermediate_state_leaves_room_for_the_glory_of_resurrection:
  fixes intermediate risen :: "'stage"
    and joy knowledge :: "'stage \<Rightarrow> nat"
  assumes alreadyJoyful: "0 < joy intermediate"
    and augmentation: "joy intermediate < joy risen"
    and fuller: "knowledge intermediate < knowledge risen"
  shows "(0 < joy risen \<and> joy intermediate \<noteq> joy risen) \<and> knowledge intermediate < knowledge risen"
proof -
  have joyResult: "0 < joy risen \<and> joy intermediate \<noteq> joy risen"
    by (rule resurrection_brings_a_greater_joy_than_the_already_joyful_intermediate_state[where intermediate=intermediate and risen=risen and joy=joy, OF alreadyJoyful augmentation])
  show ?thesis using joyResult fuller by blast
qed

lemma the_absence_of_power_to_carry_out_a_new_sin_is_compatible_with_continuing_evil_will:
  fixes blessed lost :: "'person"
    and willsSin canAct carriesOut wayfarer newDemerit :: "'person \<Rightarrow> bool"
  assumes goodWill: "\<not> willsSin blessed"
    and noCapacity: "\<not> canAct lost"
    and intent: "\<forall>p. carriesOut p \<longrightarrow> willsSin p"
    and capacity: "\<forall>p. carriesOut p \<longrightarrow> canAct p"
    and persists: "willsSin lost"
    and afterDeath: "\<not> wayfarer lost"
    and timeRule: "\<forall>p. newDemerit p \<longrightarrow> wayfarer p"
  shows "\<not> carriesOut lost \<and> willsSin lost \<and> \<not> newDemerit lost"
proof -
  have cities: "\<not> carriesOut blessed \<and> \<not> carriesOut lost"
    by (rule the_two_cities_lack_distinct_conditions_for_carrying_out_a_new_sin[where blessed=blessed and lost=lost and willsSin=willsSin and canAct=canAct and carriesOut=carriesOut, OF goodWill noCapacity intent capacity])
  show ?thesis using cities persists afterDeath timeRule by blast
qed

lemma absence_of_the_face_to_face_vision_does_not_suffice_for_outer_darkness:
  fixes living :: "'person"
    and seesGod outerDarkness :: "'person \<Rightarrow> bool"
  assumes noVision: "\<not> seesGod living"
    and notFinallyExcluded: "\<not> outerDarkness living"
  shows "\<not> (\<forall>p. \<not> seesGod p \<longrightarrow> outerDarkness p)"
  using assms by metis

lemma knowing_ones_brothers_are_alive_does_not_include_knowing_all_their_present_affairs:
  fixes brothersLive currentEvent :: "'fact"
    and knows concernsBrothers :: "'fact \<Rightarrow> bool"
  assumes life: "knows brothersLive"
    and detail: "concernsBrothers currentEvent"
    and unknown: "\<not> knows currentEvent"
  shows "knows brothersLive \<and> \<not> (\<forall>f. concernsBrothers f \<longrightarrow> knows f)"
  using assms by metis

lemma a_conditional_readiness_to_help_does_not_entail_an_actual_wish_against_justice:
  fixes finalState :: "'case"
    and justiceAdmits favorsRelease :: "'case \<Rightarrow> bool"
  assumes condition: "\<forall>c. justiceAdmits c \<longrightarrow> favorsRelease c"
    and conformity: "\<forall>c. favorsRelease c \<longrightarrow> justiceAdmits c"
    and finalJudgment: "\<not> justiceAdmits finalState"
  shows "(justiceAdmits finalState \<longrightarrow> favorsRelease finalState) \<and> \<not> favorsRelease finalState"
  using assms by metis

lemma equal_range_of_beatific_vision_and_joy_can_leave_unequal_clarity:
  fixes peter linus :: "'knower"
    and trinity :: "'object"
    and knows :: "'knower \<Rightarrow> 'object \<Rightarrow> bool"
    and clarity :: "'knower \<Rightarrow> 'object \<Rightarrow> nat"
    and joy :: "'knower \<Rightarrow> nat"
  assumes scope: "\<forall>x. knows linus x \<longleftrightarrow> knows peter x"
    and degree: "clarity linus trinity < clarity peter trinity"
    and parity: "joy linus = joy peter"
  shows "joy linus = joy peter \<and> (\<forall>x. knows linus x \<longleftrightarrow> knows peter x) \<and> \<not> (\<forall>x. clarity linus x = clarity peter x)"
  using coextensive_knowledge_does_not_require_equal_clarity_of_knowing[where god=peter and soul=linus and object=trinity and knows=knows and clarity=clarity, OF scope degree] parity by blast

lemma the_later_visibility_relation_can_be_asymmetric_although_it_was_reciprocal_before_judgment:
  fixes blessed reproved :: "'person"
    and before after :: "'time"
    and sees :: "'time \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes previous: "sees before blessed reproved \<and> sees before reproved blessed"
    and later: "sees after blessed reproved \<and> \<not> sees after reproved blessed"
  shows "before \<noteq> after \<and> \<not> (\<forall>p q. sees after p q \<longrightarrow> sees after q p)"
  using assms by metis

lemma equal_duration_of_punishment_does_not_fix_its_degree:
  fixes first second :: "'person"
    and eternal :: "'duration"
    and duration :: "'person \<Rightarrow> 'duration"
    and severity :: "'person \<Rightarrow> nat"
  assumes endlessOne: "duration first = eternal"
    and endlessTwo: "duration second = eternal"
    and levels: "severity first < severity second"
  shows "duration first = duration second \<and> severity first \<noteq> severity second \<and> \<not> (\<forall>x y. duration x = duration y \<longrightarrow> severity x = severity y)"
proof -
  have same: "duration first = duration second" using endlessOne endlessTwo by simp
  have apart: "severity first \<noteq> severity second" using levels by simp
  show ?thesis using same apart by blast
qed

lemma one_denarius_and_many_mansions_are_compatible_when_the_common_reward_is_enjoyed_in_unequal_degrees:
  fixes first second :: "'person"
    and god :: "'good"
    and reward :: "'person \<Rightarrow> 'good"
    and clarity :: "'person \<Rightarrow> nat"
  assumes denarius: "\<forall>p. reward p = god"
    and mansions: "clarity first < clarity second"
  shows "reward first = reward second \<and> \<not> (\<forall>p q. reward p = reward q \<longrightarrow> clarity p = clarity q)"
using denarius mansions less_irrefl by metis

lemma universal_love_of_happiness_entails_acquaintance_with_its_description_even_where_its_location_is_disputed:
  fixes first second :: "'person"
    and wants knowsDescription :: "'person \<Rightarrow> bool"
    and identifies :: "'person \<Rightarrow> 'account"
  assumes universal: "\<forall>p. wants p"
    and acquaintance: "\<forall>p. wants p \<longrightarrow> knowsDescription p"
    and disagreement: "identifies first \<noteq> identifies second"
  shows "(\<forall>p. knowsDescription p) \<and> \<not> (\<forall>p q. knowsDescription p \<longrightarrow> knowsDescription q \<longrightarrow> identifies p = identifies q)"
  using assms by metis

lemma the_two_conditions_for_happiness_exclude_both_an_unattained_good_and_a_fulfilled_disordered_desire:
  fixes happy :: "'person \<Rightarrow> bool"
    and wills has :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and good :: "'good \<Rightarrow> bool"
    and lacking disordered :: "'person"
    and desired improper :: "'good"
  assumes complete: "\<forall>p. happy p \<longrightarrow> (\<forall>g. wills p g \<longrightarrow> has p g)"
    and right: "\<forall>p. happy p \<longrightarrow> (\<forall>g. wills p g \<longrightarrow> good g)"
    and desire: "wills lacking desired"
    and missing: "\<not> has lacking desired"
    and wrong: "wills disordered improper"
    and gained: "has disordered improper"
    and bad: "\<not> good improper"
  shows "\<not> happy lacking \<and> (has disordered improper \<and> \<not> happy disordered)"
  using assms by metis

lemma knowing_the_trinity_covers_each_beatific_truth_on_the_reported_schools_assumption_about_their_order:
  fixes trinity :: "'truth"
    and elect :: "'person \<Rightarrow> bool"
    and beatific :: "'truth \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'truth \<Rightarrow> bool"
    and containedIn :: "'truth \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes vision: "\<forall>p. elect p \<longrightarrow> knows p trinity"
    and order: "\<forall>t. beatific t \<longrightarrow> containedIn t trinity"
    and disclosure: "\<forall>p t. elect p \<longrightarrow> knows p trinity \<longrightarrow> containedIn t trinity \<longrightarrow> knows p t"
  shows "\<forall>p t. elect p \<longrightarrow> beatific t \<longrightarrow> knows p t"
  using assms by metis

lemma equal_joy_in_others_goods_and_unequal_knowledge_admit_the_first_answer_about_degrees_of_beatitude:
  fixes first second :: "'person"
    and joy knowledge felicity :: "'person \<Rightarrow> nat"
  assumes shared: "joy first = joy second"
    and unequal: "knowledge first \<noteq> knowledge second"
    and fullEquality: "\<forall>p q. felicity p = felicity q \<longrightarrow> knowledge p = knowledge q"
  shows "joy first = joy second \<and> felicity first \<noteq> felicity second"
  using assms by metis

lemma the_natural_desire_to_animate_ones_body_is_a_proposed_explanation_of_a_limit_on_unembodied_contemplation:
  fixes separated reunited :: "'stage"
    and unsettledAptitude attentionLimited :: "'stage \<Rightarrow> bool"
  assumes desire: "unsettledAptitude separated"
    and explanation: "\<forall>s. unsettledAptitude s \<longrightarrow> attentionLimited s"
    and perfection: "\<not> attentionLimited reunited"
  shows "(attentionLimited separated \<and> \<not> attentionLimited reunited) \<and> separated \<noteq> reunited"
  using assms by metis

lemma the_two_readings_of_the_persistent_will_agree_on_penalty_and_exclude_a_new_merit_of_punishment:
  fixes lost :: "'person"
    and first second :: "'reading"
    and countsAsSin :: "'reading \<Rightarrow> bool"
    and repents corrects willIsPenalty wayfarer earns :: "'person \<Rightarrow> bool"
  assumes alone: "\<not> countsAsSin first"
    and alsoSin: "countsAsSin second"
    and regret: "repents lost"
    and fixed: "\<not> corrects lost"
    and penal: "willIsPenalty lost"
    and afterDeath: "\<not> wayfarer lost"
    and timeOfMerit: "\<forall>p. earns p \<longrightarrow> wayfarer p"
  shows "first \<noteq> second \<and> (repents lost \<and> \<not> corrects lost) \<and> (willIsPenalty lost \<and> \<not> earns lost)"
  using assms by metis

lemma three_features_already_present_in_life_cannot_separately_define_final_outer_darkness:
  fixes living sinner hater :: "'person"
    and seesGod finalDark remote hates :: "'person \<Rightarrow> bool"
  assumes noVision: "\<not> seesGod living"
    and first: "\<not> finalDark living"
    and graveSin: "remote sinner"
    and second: "\<not> finalDark sinner"
    and enmity: "hates hater"
    and third: "\<not> finalDark hater"
  shows "\<not> (\<forall>p. \<not> seesGod p \<longrightarrow> finalDark p) \<and> \<not> (\<forall>p. remote p \<longrightarrow> finalDark p) \<and> \<not> (\<forall>p. hates p \<longrightarrow> finalDark p)"
proof -
 have firstTest: "\<not> (\<forall>p. \<not> seesGod p \<longrightarrow> finalDark p)"
  by (rule absence_of_the_face_to_face_vision_does_not_suffice_for_outer_darkness[where living=living and seesGod=seesGod and outerDarkness=finalDark, OF noVision first])
 show ?thesis using firstTest graveSin second enmity third by blast
qed

lemma absence_from_both_postmortem_receptions_can_ground_the_rich_mans_belief_his_brothers_live:
  fixes brother :: "'person"
    and currentEvents :: "'fact"
    and alive lost atRest :: "'person \<Rightarrow> bool"
    and knowsLiving :: "'person \<Rightarrow> bool"
    and knows pertains :: "'fact \<Rightarrow> bool"
  assumes exhaustive: "\<forall>p. alive p \<or> lost p \<or> atRest p"
    and missingLost: "\<not> lost brother"
    and missingRest: "\<not> atRest brother"
    and recognition: "\<forall>p. alive p \<longrightarrow> \<not> lost p \<longrightarrow> \<not> atRest p \<longrightarrow> knowsLiving p"
    and individual: "pertains currentEvents"
    and unknown: "\<not> knows currentEvents"
  shows "(alive brother \<and> knowsLiving brother) \<and> \<not> (\<forall>e. pertains e \<longrightarrow> knows e)"
  using assms by metis

lemma the_certain_contrast_of_the_rich_man_and_lazarus_does_not_settle_the_corporeal_interpretation_of_the_images:
  fixes dreamingSoul :: "'subject"
    and richMan lazarus :: "'person"
    and appearsToWalk bodyLikeness isBody :: "'subject \<Rightarrow> bool"
    and inPain atRest :: "'person \<Rightarrow> bool"
  assumes dream: "appearsToWalk dreamingSoul"
    and image: "\<forall>s. appearsToWalk s \<longrightarrow> bodyLikeness s"
    and immaterial: "\<not> isBody dreamingSoul"
    and distress: "inPain richMan"
    and repose: "atRest lazarus"
  shows "(inPain richMan \<and> atRest lazarus) \<and> \<not> (\<forall>s. bodyLikeness s \<longrightarrow> isBody s)"
proof -
 have example: "bodyLikeness dreamingSoul \<and> \<not> (\<forall>s. bodyLikeness s \<longrightarrow> isBody s)"
  by (rule the_bodylike_appearance_in_a_dream_does_not_require_that_the_departed_soul_itself_be_a_body[where dreamingSoul=dreamingSoul and seemsToWalk=appearsToWalk and hasBodilyLikeness=bodyLikeness and isBody=isBody, OF dream image immaterial])
 show ?thesis using example distress repose by blast
qed

lemma the_two_readings_of_wishing_to_cross_the_chasm_allow_no_actual_intercession_against_justice:
  fixes verdict :: "'case"
    and permits welcomes canAid :: "'case \<Rightarrow> bool"
  assumes conditionalWelcome: "\<forall>c. permits c \<longrightarrow> welcomes c"
    and conformity: "\<forall>c. welcomes c \<longrightarrow> permits c"
    and requiresPermission: "\<forall>c. canAid c \<longrightarrow> permits c"
    and sentence: "\<not> permits verdict"
  shows "(permits verdict \<longrightarrow> welcomes verdict) \<and> \<not> welcomes verdict \<and> (welcomes verdict \<longrightarrow> \<not> canAid verdict)"
proof -
 have readiness: "(permits verdict \<longrightarrow> welcomes verdict) \<and> \<not> welcomes verdict"
  by (rule a_conditional_readiness_to_help_does_not_entail_an_actual_wish_against_justice[where finalState=verdict and justiceAdmits=permits and favorsRelease=welcomes, OF conditionalWelcome conformity sentence])
 show ?thesis using readiness requiresPermission sentence by blast
qed

lemma gratitude_for_deliverance_can_accompany_knowledge_of_judgment_without_renewing_the_saints_affliction:
  fixes saint :: "'person"
    and recognizes praises recalls blessed afflicted :: "'person \<Rightarrow> bool"
  assumes recognition: "recognizes saint"
    and thanksgiving: "\<forall>p. recognizes p \<longrightarrow> praises p"
    and memory: "\<forall>p. praises p \<longrightarrow> recalls p"
    and glory: "blessed saint"
    and peace: "\<forall>p. blessed p \<longrightarrow> \<not> afflicted p"
  shows "(recognizes saint \<and> praises saint) \<and> (recalls saint \<and> \<not> afflicted saint)"
proof -
 have gratitude: "praises saint" using thanksgiving recognition by blast
 have recollection: "recalls saint \<and> \<not> afflicted saint"
  by (rule remembered_misery_can_explain_praise_without_renewing_the_affliction[where saint=saint and celebratesMercy=praises and recallsMisery=recalls and blessed=blessed and afflicted=afflicted, OF gratitude memory glory peace])
 show ?thesis using recognition gratitude recollection by blast
qed

lemma the_third_day_of_the_hosea_gloss_adds_a_fuller_manifestation_after_judgment_to_the_two_earlier_stages:
  fixes elect outsider :: "'observer"
    and seesPublicGlory seesFurtherGlory numberedWithElect :: "'observer \<Rightarrow> bool"
  assumes public: "\<forall>p. seesPublicGlory p"
    and chosen: "numberedWithElect elect"
    and outside: "\<not> numberedWithElect outsider"
    and further: "\<forall>p. seesFurtherGlory p \<longleftrightarrow> numberedWithElect p"
  shows "(seesPublicGlory elect \<and> seesFurtherGlory elect) \<and> (seesPublicGlory outsider \<and> \<not> seesFurtherGlory outsider) \<and> \<not> (\<forall>p. seesPublicGlory p \<longrightarrow> seesFurtherGlory p)"
  using assms by blast

lemma the_loss_of_sensory_contact_in_rapture_and_departure_from_the_body_do_not_suffice_for_angelic_fullness:
  fixes rapt departed risen :: "'stage"
    and withdrawn separated equalToAngels limitedAttention :: "'stage \<Rightarrow> bool"
  assumes withdrawal: "withdrawn rapt"
    and death: "separated departed"
    and comparison: "\<not> equalToAngels rapt \<and> \<not> equalToAngels departed"
    and restoration: "equalToAngels risen"
    and attention: "\<forall>s. limitedAttention s \<longrightarrow> \<not> equalToAngels s"
  shows "(\<not> (\<forall>s. withdrawn s \<longrightarrow> equalToAngels s) \<and> \<not> (\<forall>s. separated s \<longrightarrow> equalToAngels s)) \<and> (risen \<noteq> rapt \<and> risen \<noteq> departed) \<and> \<not> limitedAttention risen"
  using assms by blast

lemma the_burden_of_governing_corruptible_flesh_supplies_a_reason_for_sensory_withdrawal_that_does_not_apply_to_the_spiritual_body:
  fixes rapt risen :: "'stage"
    and burdensome perceivesThroughSenses seesHighest :: "'stage \<Rightarrow> bool"
  assumes presentBurden: "burdensome rapt"
    and vision: "seesHighest rapt"
    and hindrance: "\<forall>s. burdensome s \<longrightarrow> perceivesThroughSenses s \<longrightarrow> \<not> seesHighest s"
    and futureVision: "seesHighest risen"
    and futurePerception: "perceivesThroughSenses risen"
  shows "(seesHighest rapt \<and> \<not> perceivesThroughSenses rapt) \<and> (seesHighest risen \<and> perceivesThroughSenses risen \<and> \<not> burdensome risen) \<and> \<not> (\<forall>s. seesHighest s \<longrightarrow> \<not> perceivesThroughSenses s)"
  using assms by blast

lemma pauls_uncertainty_about_his_bodily_state_distinguishes_his_vision_from_perfected_knowledge_after_resurrection:
  fixes rapt risen :: "'stage"
    and knowsBodilyState seesDivine perfectKnowledge :: "'stage \<Rightarrow> bool"
  assumes rapture: "seesDivine rapt"
    and ignorance: "\<not> knowsBodilyState rapt"
    and resurrection: "perfectKnowledge risen"
    and complete: "\<forall>s. perfectKnowledge s \<longrightarrow> knowsBodilyState s"
  shows "(seesDivine rapt \<and> \<not> perfectKnowledge rapt) \<and> knowsBodilyState risen \<and> rapt \<noteq> risen \<and> \<not> (\<forall>s. seesDivine s \<longrightarrow> perfectKnowledge s)"
  using assms by blast

lemma present_blindness_of_mind_can_coexist_with_bodily_light_and_does_not_amount_to_the_complete_exclusion_in_the_opening_answer:
  fixes present final :: "'state"
    and blindInMind hasBodilyLight whollyOutsideDivineLight finalDarkness :: "'state \<Rightarrow> bool"
  assumes presentDisorder: "blindInMind present"
    and daylight: "hasBodilyLight present"
    and notWholly: "\<not> whollyOutsideDivineLight present"
    and last: "finalDarkness final"
    and complete: "\<forall>s. finalDarkness s \<longrightarrow> \<not> hasBodilyLight s \<and> whollyOutsideDivineLight s"
  shows "(blindInMind present \<and> hasBodilyLight present \<and> \<not> whollyOutsideDivineLight present) \<and> (\<not> hasBodilyLight final \<and> whollyOutsideDivineLight final) \<and> present \<noteq> final \<and> \<not> (\<forall>s. blindInMind s \<longrightarrow> finalDarkness s)"
  using assms by metis

lemma the_eye_disturbed_by_anger_can_lose_its_view_of_an_interior_light_that_has_not_itself_ceased_to_shine:
  fixes troubled clear :: "'state"
    and lightShines seesWisdom anger :: "'state \<Rightarrow> bool"
  assumes wrath: "anger troubled"
    and disturbance: "\<forall>s. anger s \<longrightarrow> \<not> seesWisdom s"
    and remains: "lightShines troubled"
    and healed: "seesWisdom clear"
    and illumination: "\<forall>s. seesWisdom s \<longrightarrow> lightShines s"
  shows "(lightShines troubled \<and> \<not> seesWisdom troubled) \<and> (seesWisdom clear \<and> lightShines clear) \<and> troubled \<noteq> clear \<and> \<not> (\<forall>s. \<not> seesWisdom s \<longrightarrow> \<not> lightShines s)"
  using assms by metis

lemma seldom_recollecting_and_never_recollecting_are_distinct_readings_within_the_masters_account_of_absorption_in_suffering:
  fixes rare none :: "'state"
    and recollections :: "'state \<Rightarrow> nat"
    and absorbed fitsProposal :: "'state \<Rightarrow> bool"
  assumes limits: "recollections rare = 1 \<and> recollections none = 0"
    and occupied: "absorbed rare \<and> absorbed none"
    and options: "\<forall>s. absorbed s \<longrightarrow> recollections s \<le> 1 \<longrightarrow> fitsProposal s"
  shows "(fitsProposal rare \<and> fitsProposal none) \<and> rare \<noteq> none \<and> \<not> (\<forall>s. fitsProposal s \<longrightarrow> recollections s = 0)"
proof -
 have low: "recollections rare \<le> 1" "recollections none \<le> 1" using limits by auto
 have casesAccepted: "fitsProposal rare" "fitsProposal none" using low occupied options by blast+
 show ?thesis using limits casesAccepted by auto
qed

lemma augustines_comparison_of_mortal_prophets_and_immortal_saints_allows_knowledge_of_the_fulfilled_judgment_without_leaving_beatitude:
  fixes prophet saint :: "'observer"
    and promised accomplished :: "'stage"
    and knows :: "'observer \<Rightarrow> 'stage \<Rightarrow> bool"
    and departs :: "'observer \<Rightarrow> bool"
  assumes prophecy: "knows prophet promised"
    and greaterIndwelling: "\<forall>t. knows prophet t \<longrightarrow> knows saint t"
    and manifest: "\<forall>p. knows p promised \<longrightarrow> knows p accomplished"
    and abode: "\<not> departs saint"
  shows "(knows saint accomplished \<and> \<not> departs saint) \<and> (knows prophet promised \<and> knows saint promised) \<and> \<not> (\<forall>p. knows p accomplished \<longrightarrow> departs p)"
  using assms by metis

lemma the_power_to_see_any_created_event_and_the_actual_sight_of_this_judgment_do_not_require_actual_vision_of_every_event:
  fixes sentence other :: "'event"
    and available :: "'event \<Rightarrow> bool"
  assumes capacity: "\<forall>e. available e"
    and distinct: "sentence \<noteq> other"
  shows "(\<exists>attending::'event \<Rightarrow> bool. (\<forall>e. attending e \<longrightarrow> available e) \<and> attending sentence \<and> \<not> attending other) \<and> (\<exists>attending::'event \<Rightarrow> bool. (\<forall>e. attending e \<longrightarrow> available e) \<and> attending sentence \<and> attending other)"
proof -
 have limited: "\<exists>attending::'event \<Rightarrow> bool. (\<forall>e. attending e \<longrightarrow> available e) \<and> attending sentence \<and> \<not> attending other"
   apply (rule exI[of _ "\<lambda>e. e=sentence"])
   using capacity distinct by auto
 have expanded: "\<exists>attending::'event \<Rightarrow> bool. (\<forall>e. attending e \<longrightarrow> available e) \<and> attending sentence \<and> attending other"
   apply (rule exI[of _ available])
   using capacity by simp
 show ?thesis using limited expanded by blast
qed

lemma the_elects_thanksgiving_for_their_delivery_adds_an_object_of_praise_to_the_spectacle_described_by_isaiah:
  fixes saint :: "'person"
    and recognizes praises recalls blessed afflicted :: "'person \<Rightarrow> bool"
  assumes recognition: "recognizes saint"
    and thanksgiving: "\<forall>p. recognizes p \<longrightarrow> praises p"
    and memory: "\<forall>p. praises p \<longrightarrow> recalls p"
    and glory: "blessed saint"
    and peace: "\<forall>p. blessed p \<longrightarrow> \<not> afflicted p"
  shows "(praises saint \<and> recalls saint \<and> \<not> afflicted saint) \<and> (\<exists>response::'person \<Rightarrow> bool. recognizes saint \<and> \<not> response saint) \<and> (\<exists>response::'person \<Rightarrow> bool. recognizes saint \<and> response saint)"
proof -
 note lived = gratitude_for_deliverance_can_accompany_knowledge_of_judgment_without_renewing_the_saints_affliction[where saint=saint and recognizes=recognizes and praises=praises and recalls=recalls and blessed=blessed and afflicted=afflicted, OF recognition thanksgiving memory glory peace]
 have absent: "\<exists>response::'person \<Rightarrow> bool. recognizes saint \<and> \<not> response saint"
   apply (rule exI[of _ "\<lambda>p. False"])
   using recognition by simp
 have given: "\<exists>response::'person \<Rightarrow> bool. recognizes saint \<and> response saint"
   apply (rule exI[of _ recognizes])
   using recognition by simp
 show ?thesis using lived absent given by blast
qed

lemma the_two_readings_of_the_seraphs_wings_agree_on_the_act_of_veiling_but_assign_face_and_feet_to_different_bearers:
  fixes master rashi :: "'reading"
    and face feet :: "'part"
    and enthroned seraph :: "'bearer"
    and owner :: "'reading \<Rightarrow> 'part \<Rightarrow> 'bearer"
    and veils :: "'reading \<Rightarrow> 'part \<Rightarrow> bool"
  assumes materials: "\<forall>r. veils r face \<and> veils r feet"
    and mastersReading: "owner master face = enthroned \<and> owner master feet = enthroned"
    and otherReading: "owner rashi face = seraph \<and> owner rashi feet = seraph"
    and distinct: "enthroned \<noteq> seraph"
  shows "(veils master face \<and> veils master feet \<and> veils rashi face \<and> veils rashi feet) \<and> (owner master face \<noteq> owner rashi face \<and> owner master feet \<noteq> owner rashi feet) \<and> \<not> (\<forall>r t. (veils r feet \<and> veils t feet) \<longrightarrow> owner r feet = owner t feet)"
  using assms by metis

lemma the_sacramental_and_final_passages_within_book_four_require_distinct_positions_in_aquinass_reading_of_the_masters_route:
  fixes firstPassage sacraments resurrection vision :: "'passage"
    and firstBook fourthBook :: "'book"
    and face middle feet :: "'position"
    and deity :: "'object"
    and volume :: "'passage \<Rightarrow> 'book"
    and role :: "'passage \<Rightarrow> 'position"
    and sourceOrEnd :: "'passage \<Rightarrow> 'object"
  assumes first: "volume firstPassage = firstBook \<and> role firstPassage = face"
    and sacramental: "volume sacraments = fourthBook \<and> role sacraments = middle"
    and lastThings: "volume resurrection = fourthBook \<and> role resurrection = feet"
    and finalVision: "volume vision = fourthBook \<and> role vision = feet"
    and orderRoles: "middle \<noteq> feet"
    and source: "sourceOrEnd firstPassage = deity"
    and endObject: "sourceOrEnd vision = deity"
  shows "(sourceOrEnd firstPassage = sourceOrEnd vision \<and> role firstPassage = face \<and> role vision = feet) \<and> (volume sacraments = volume resurrection \<and> role sacraments \<noteq> role resurrection) \<and> \<not> (\<exists>bookRole::'book \<Rightarrow> 'position. \<forall>p. bookRole (volume p) = role p)"
  using assms by metis

lemma the_partial_revelation_of_the_first_and_last_mysteries_allows_the_writer_to_speak_of_both_without_claiming_full_knowledge:
  fixes eternal final :: "'topic"
    and disclosed allAbout :: "'topic \<Rightarrow> bool"
    and openingTruth finalTruth :: "'truth"
    and states :: "'truth \<Rightarrow> bool"
    and concerns :: "'truth \<Rightarrow> 'topic \<Rightarrow> bool"
  assumes beginning: "states openingTruth \<and> concerns openingTruth eternal"
    and ending: "states finalTruth \<and> concerns finalTruth final"
    and teaching: "\<forall>q t. states q \<longrightarrow> concerns q t \<longrightarrow> disclosed t"
    and veiled: "\<not> allAbout eternal \<and> \<not> allAbout final"
  shows "(disclosed eternal \<and> \<not> allAbout eternal) \<and> (disclosed final \<and> \<not> allAbout final) \<and> \<not> (\<forall>t. disclosed t \<longrightarrow> allAbout t)"
  using assms by metis

lemma the_dispute_about_where_happiness_lies_can_be_a_dispute_concerning_which_life_is_happy:
  fixes first second :: "'person"
    and life :: "'life"
    and identifies :: "'person \<Rightarrow> 'account"
    and wants knows :: "'person \<Rightarrow> bool"
    and qualifies :: "'account \<Rightarrow> 'life \<Rightarrow> bool"
    and happy :: "'life \<Rightarrow> bool"
  assumes universal: "\<forall>p. wants p"
    and acquaintance: "\<forall>p. wants p \<longrightarrow> knows p"
    and opposed: "qualifies (identifies first) life"
    and other: "\<not> qualifies (identifies second) life"
  shows "(\<forall>p. knows p) \<and> identifies first \<noteq> identifies second \<and> \<not> ((\<forall>l. qualifies (identifies first) l \<longleftrightarrow> happy l) \<and> (\<forall>l. qualifies (identifies second) l \<longleftrightarrow> happy l))"
proof -
 have diff: "identifies first \<noteq> identifies second" using opposed other by metis
 note shared = universal_love_of_happiness_entails_acquaintance_with_its_description_even_where_its_location_is_disputed[where first=first and second=second and wants=wants and knowsDescription=knows and identifies=identifies, OF universal acquaintance diff]
 show ?thesis using shared diff opposed other by blast
qed

lemma a_general_desire_for_happiness_can_coexist_with_refusal_of_the_same_end_under_the_description_of_a_virtuous_life:
  fixes refuser :: "'person"
    and happiness virtue :: "'description"
    and realizes :: "'description \<Rightarrow> 'end"
    and wants :: "'person \<Rightarrow> 'description \<Rightarrow> bool"
  assumes allWant: "\<forall>p. wants p happiness"
    and exampleRefusal: "\<not> wants refuser virtue"
    and supposition: "realizes happiness = realizes virtue"
  shows "(wants refuser happiness \<and> \<not> wants refuser virtue \<and> realizes happiness = realizes virtue) \<and> happiness \<noteq> virtue \<and> \<not> (\<forall>p x y. realizes x = realizes y \<longrightarrow> wants p x \<longrightarrow> wants p y)"
  using assms by metis

lemma a_wrongful_desire_can_make_its_agent_miserable_before_it_is_satisfied_and_worse_off_upon_its_fulfillment:
  fixes checkedState fulfilled :: "'state"
    and attainsWish wronglyWills happy :: "'state \<Rightarrow> bool"
    and misery :: "'state \<Rightarrow> nat"
  assumes restraint: "\<not> attainsWish checkedState"
    and success: "attainsWish fulfilled"
    and firstWrong: "wronglyWills checkedState"
    and secondWrong: "wronglyWills fulfilled"
    and rectitude: "\<forall>s. happy s \<longrightarrow> \<not> wronglyWills s"
    and already: "\<forall>s. wronglyWills s \<longrightarrow> 0 < misery s"
    and aggravation: "\<forall>s t. wronglyWills s \<longrightarrow> wronglyWills t \<longrightarrow> \<not> attainsWish s \<longrightarrow> attainsWish t \<longrightarrow> misery s < misery t"
  shows "(0 < misery checkedState \<and> misery checkedState < misery fulfilled \<and> \<not> happy checkedState \<and> \<not> happy fulfilled) \<and> \<not> (\<forall>s. attainsWish s \<longrightarrow> happy s) \<and> checkedState \<noteq> fulfilled"
proof -
 note test = fulfillment_of_a_disordered_desire_does_not_suffice_for_happiness[where satisfied=fulfilled and obtainsDesired=attainsWish and wantsWrongly=wronglyWills and happy=happy, OF success secondWrong rectitude]
 have pos: "0 < misery checkedState" using already firstWrong by blast
 have worse: "misery checkedState < misery fulfilled" using aggravation restraint success firstWrong secondWrong by blast
 show ?thesis using test pos worse firstWrong secondWrong rectitude restraint success by blast
qed

lemma the_certainty_that_the_good_will_remain_adds_something_to_its_present_enjoyment:
  fixes secure passing :: "'state"
    and now later :: "'time"
    and present :: "'state \<Rightarrow> 'time \<Rightarrow> bool"
    and certainForever :: "'state \<Rightarrow> bool"
  assumes current: "present secure now \<and> present passing now"
    and confidence: "certainForever secure"
    and factive: "\<forall>s. certainForever s \<longrightarrow> (\<forall>t. present s t)"
    and loss: "\<not> present passing later"
  shows "(present secure later \<and> \<not> certainForever passing \<and> now \<noteq> later) \<and> \<not> (\<forall>s. present s now \<longrightarrow> certainForever s) \<and> \<not> (\<forall>s r. present s now \<longrightarrow> present r now \<longrightarrow> (certainForever s \<longleftrightarrow> certainForever r))"
  using assms by metis

lemma recognition_of_ones_own_desire_for_happiness_does_not_establish_possession_of_the_faith_by_which_it_is_reached:
  fixes believer other :: "'person"
    and desires recognizes faith reaches :: "'person \<Rightarrow> bool"
  assumes nature: "\<forall>p. desires p"
    and firstPerson: "\<forall>p. desires p \<longrightarrow> recognizes p"
    and faithful: "faith believer"
    and without: "\<not> faith other"
    and path: "\<forall>p. reaches p \<longrightarrow> faith p"
  shows "(desires believer \<and> recognizes believer \<and> desires other \<and> recognizes other) \<and> believer \<noteq> other \<and> \<not> reaches other \<and> \<not> (\<forall>p. recognizes p \<longrightarrow> faith p) \<and> \<not> (\<forall>p. desires p \<longrightarrow> reaches p)"
  using assms by metis

end
