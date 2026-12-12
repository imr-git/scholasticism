theory Lombard_Consent_And_Free_Judgment_Arguments
  imports Lombard_Pride_And_Initial_Knowledge_Arguments
begin

lemma original_aid_allows_resistance_without_meriting_further_grace:
  fixes initial :: "'stage"
    and stands advance further merits resists :: "'stage \<Rightarrow> bool"
  assumes creation: "stands initial"
    and beforeFurther: "\<not> further initial"
    and aid: "\<forall>s. advance s \<longrightarrow> further s"
    and merit: "\<forall>s. merits s \<longrightarrow> advance s"
    and upright: "\<forall>s. stands s \<longrightarrow> resists s"
  shows "resists initial \<and> \<not> merits initial"
proof -
  have comparison: "stands initial \<and> \<not> advance initial \<and> \<not> merits initial"
    by (rule standing_and_meritorious_advance_have_different_conditions[where initial=initial and canStand=stands and canAdvance=advance and hasGrace=further and deservesGrace=merits, OF creation beforeFurther aid merit])
  show ?thesis using comparison upright by blast
qed

lemma avoiding_punishment_by_resistance_does_not_always_merit_a_reward:
  fixes innocent :: "'case"
    and resists inclined rewarded escapesPenalty :: "'case \<Rightarrow> bool"
  assumes absence: "\<not> inclined innocent"
    and resistance: "resists innocent"
    and reward: "\<forall>c. rewarded c \<longrightarrow> inclined c"
    and avoidance: "\<forall>c. resists c \<longrightarrow> escapesPenalty c"
  shows "escapesPenalty innocent \<and> \<not> (\<forall>c. resists c \<longrightarrow> rewarded c)"
  using assms by metis

lemma distinct_offices_of_one_reason_do_not_require_two_rational_souls:
  fixes higher lower :: "'office"
    and bearer :: "'office \<Rightarrow> 'mind"
    and attendsEternal :: "'office \<Rightarrow> bool"
  assumes oneMind: "bearer higher = bearer lower"
    and contemplation: "attendsEternal higher"
    and temporal: "\<not> attendsEternal lower"
  shows "higher \<noteq> lower \<and> bearer higher = bearer lower"
  using assms by metis

lemma prolonged_delight_can_be_grave_without_a_plan_for_external_execution:
  fixes indulgence :: "'act"
    and lingers plan grave :: "'act \<Rightarrow> bool"
  assumes prolonged: "lingers indulgence"
    and noPlan: "\<not> plan indulgence"
    and rule: "\<forall>a. lingers a \<longrightarrow> grave a"
  shows "grave indulgence \<and> \<not> (\<forall>a. grave a \<longrightarrow> plan a)"
  using assms by metis

lemma a_future_event_unaffected_by_choice_is_outside_the_choosers_control:
  fixes event :: "'event"
    and results :: "'choice \<Rightarrow> 'event \<Rightarrow> bool"
    and controls :: "'event \<Rightarrow> bool"
  assumes depends: "\<forall>e. controls e \<longrightarrow> (\<exists>x y. results x e \<and> \<not> results y e)"
    and invariant: "\<forall>x y. results x event \<longrightarrow> results y event"
  shows "\<not> controls event"
  using assms by metis

lemma confirmed_inability_to_sin_does_not_eliminate_spontaneous_rational_choice:
  fixes saint :: "'being"
    and spontaneous rational confirmed free canSin :: "'being \<Rightarrow> bool"
  assumes will: "spontaneous saint"
    and discernment: "rational saint"
    and glory: "confirmed saint"
    and choice: "\<forall>x. spontaneous x \<longrightarrow> rational x \<longrightarrow> free x"
    and secure: "\<forall>x. confirmed x \<longrightarrow> \<not> canSin x"
  shows "free saint \<and> \<not> (\<forall>x. free x \<longrightarrow> canSin x)"
  using assms by metis

lemma restored_choice_can_resist_while_confirmation_excludes_the_victory_of_sin:
  fixes restored confirmed sins :: "'course \<Rightarrow> bool"
  assumes resistance: "\<exists>c. restored c \<and> \<not> sins c"
    and weakness: "\<exists>c. restored c \<and> sins c"
    and victory: "\<forall>c. confirmed c \<longrightarrow> \<not> sins c"
  shows "(\<exists>c. restored c \<and> \<not> sins c) \<and> (\<exists>c. restored c \<and> \<not> confirmed c)"
  using assms by metis

lemma restoration_can_change_the_wills_power_for_good_while_preserving_the_same_faculty:
  fixes bound healed :: "'state"
    and faculty :: "'state \<Rightarrow> 'faculty"
    and effectiveForGood :: "'state \<Rightarrow> bool"
  assumes same: "faculty bound = faculty healed"
    and bondage: "\<not> effectiveForGood bound"
    and repair: "effectiveForGood healed"
  shows "bound \<noteq> healed \<and> \<not> (\<forall>x y. faculty x = faculty y \<longrightarrow> (effectiveForGood x \<longleftrightarrow> effectiveForGood y))"
  using assms by metis

lemma initial_rectitude_of_the_will_does_not_require_perseverance_through_every_stage:
  fixes first fall :: "'time"
    and willsToStand :: "'time \<Rightarrow> bool"
  assumes upright: "willsToStand first"
    and declined: "\<not> willsToStand fall"
  shows "first \<noteq> fall \<and> (\<exists>t. willsToStand t) \<and> \<not> (\<forall>t. willsToStand t)"
  using assms by metis

lemma an_inward_suggestion_can_be_resisted_and_consent_can_be_imputed_before_execution:
  fixes resisted assented :: "'episode"
    and suggested moved reasonAgrees deed imputed :: "'episode \<Rightarrow> bool"
  assumes first: "suggested resisted \<and> moved resisted"
    and restrained: "\<not> reasonAgrees resisted"
    and second: "reasonAgrees assented"
    and noDeed: "\<not> deed assented"
    and charge: "\<forall>x. reasonAgrees x \<longrightarrow> imputed x"
  shows "(\<exists>x. suggested x \<and> moved x \<and> \<not> reasonAgrees x) \<and> (\<exists>x. imputed x \<and> \<not> deed x) \<and> \<not> (\<forall>x. moved x \<longrightarrow> reasonAgrees x)"
  using assms by metis

lemma sensation_and_appetite_are_insufficient_for_the_rational_choice_lombard_defines:
  fixes animal :: "'agent"
    and senses desires discerns freeJudgment :: "'agent \<Rightarrow> bool"
  assumes sensitive: "senses animal"
    and appetite: "desires animal"
    and nonrational: "\<not> discerns animal"
    and discernment: "\<forall>a. freeJudgment a \<longrightarrow> discerns a"
  shows "\<not> freeJudgment animal \<and> \<not> (\<forall>a. senses a \<longrightarrow> desires a \<longrightarrow> freeJudgment a)"
  using assms by metis

lemma the_creaturely_two_way_sense_of_free_choice_cannot_be_attributed_to_an_impeccable_god:
  fixes god :: "'agent"
    and freeInCreaturelySense canSin freelyWillsGood :: "'agent \<Rightarrow> bool"
  assumes creaturely: "\<forall>a. freeInCreaturelySense a \<longrightarrow> canSin a"
    and impeccable: "\<not> canSin god"
    and good: "freelyWillsGood god"
  shows "\<not> freeInCreaturelySense god \<and> (\<exists>a. freelyWillsGood a \<and> \<not> canSin a)"
  using assms by metis

lemma the_power_for_righteous_action_cannot_be_claimed_as_independent_of_the_redeemers_release:
  fixes captive :: "'person"
    and delivered bound ableForGood :: "'person \<Rightarrow> bool"
  assumes prior: "\<not> delivered captive"
    and bondage: "\<forall>p. \<not> delivered p \<longrightarrow> bound p"
    and inability: "\<forall>p. bound p \<longrightarrow> \<not> ableForGood p"
  shows "\<not> ableForGood captive \<and> (\<forall>p. ableForGood p \<longrightarrow> delivered p)"
  using assms by metis

lemma freedom_from_present_misery_and_impossibility_of_future_misery_distinguish_two_innocent_states:
  fixes before present finalState :: "'stage"
    and miserable canBeMiserable :: "'stage \<Rightarrow> bool"
  assumes innocence: "\<not> miserable before"
    and penalty: "miserable present"
    and confirmed: "\<not> canBeMiserable finalState"
    and actuality: "\<forall>s. miserable s \<longrightarrow> canBeMiserable s"
  shows "\<not> miserable before \<and> \<not> miserable finalState \<and> before \<noteq> present \<and> present \<noteq> finalState"
  using assms by metis

lemma judass_inward_suggestion_does_not_require_the_tempters_visible_or_local_approach:
  fixes judas :: "'person"
    and suggested outwardEncounter visibleAssailant :: "'person \<Rightarrow> bool"
  assumes narrative: "suggested judas"
    and inward: "\<not> outwardEncounter judas"
    and unseen: "\<not> visibleAssailant judas"
  shows "suggested judas \<and> \<not> (\<forall>p. suggested p \<longrightarrow> outwardEncounter p \<or> visibleAssailant p)"
  using assms by metis

lemma a_roused_impulse_can_be_restrained_before_consent_and_so_receive_the_outcome_attributed_to_resistance:
  fixes unmoved resisted :: "'episode"
    and suggestion stirred restrained consented crown :: "'episode \<Rightarrow> bool"
  assumes first: "suggestion unmoved \<and> \<not> stirred unmoved"
    and second: "suggestion resisted \<and> stirred resisted"
    and restraint: "restrained resisted"
    and refusal: "\<forall>e. restrained e \<longrightarrow> \<not> consented e"
    and struggle: "\<forall>e. stirred e \<longrightarrow> restrained e \<longrightarrow> crown e"
  shows "(suggestion unmoved \<and> \<not> stirred unmoved) \<and> (stirred resisted \<and> \<not> consented resisted \<and> crown resisted) \<and> unmoved \<noteq> resisted"
  using assms by metis

lemma pauls_service_to_justice_and_service_to_sin_are_opposed_forms_of_voluntary_service:
  fixes captive just :: "'person"
    and delivered bound ableForGood servesJustice delightsInRight :: "'person \<Rightarrow> bool"
  assumes prior: "\<not> delivered captive"
    and bondage: "\<forall>p. \<not> delivered p \<longrightarrow> bound p"
    and inability: "\<forall>p. bound p \<longrightarrow> \<not> ableForGood p"
    and righteous: "ableForGood just"
    and obedience: "\<forall>p. ableForGood p \<longrightarrow> servesJustice p"
    and joy: "delightsInRight just"
  shows "(delivered just \<and> servesJustice just \<and> delightsInRight just) \<and> (bound captive \<and> \<not> ableForGood captive) \<and> just \<noteq> captive"
proof -
 have release: "\<not> ableForGood captive \<and> (\<forall>p. ableForGood p \<longrightarrow> delivered p)"
   by (rule the_power_for_righteous_action_cannot_be_claimed_as_independent_of_the_redeemers_release[where captive=captive and delivered=delivered and bound=bound and ableForGood=ableForGood, OF prior bondage inability])
 show ?thesis using release prior bondage righteous obedience joy by metis
qed

lemma the_willing_service_of_sin_can_include_a_judgment_against_the_act:
  fixes sinner :: "'person"
    and deed :: "'act"
    and desires disapproves :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and voluntary uncoerced bound freeOfSin :: "'person \<Rightarrow> bool"
  assumes attraction: "desires sinner deed"
    and judges: "disapproves sinner deed"
    and wills: "voluntary sinner"
    and freedom: "\<forall>p. voluntary p \<longrightarrow> uncoerced p"
    and servitude: "bound sinner"
    and opposition: "\<forall>p. bound p \<longrightarrow> \<not> freeOfSin p"
  shows "(\<exists>p. uncoerced p \<and> \<not> freeOfSin p) \<and> (\<exists>x. desires sinner x \<and> disapproves sinner x) \<and> \<not> (\<forall>p x. desires p x \<longrightarrow> \<not> disapproves p x)"
proof -
 have persists: "\<exists>p. uncoerced p \<and> \<not> freeOfSin p"
   by (rule freedom_from_coercion_persists_under_bondage[where fallen=sinner and voluntary=voluntary and uncoerced=uncoerced and boundBySin=bound and freeOfSin=freeOfSin, OF wills freedom servitude opposition])
 show ?thesis using persists attraction judges by blast
qed

lemma reading_the_serpent_and_the_couple_as_stages_in_one_mind_does_not_assign_each_rational_office_to_people_of_one_sex:
  fixes woman man :: "'person"
    and higher lower :: "'office"
    and has :: "'person \<Rightarrow> 'office \<Rightarrow> bool"
    and attendsEternal :: "'office \<Rightarrow> bool"
  assumes persons: "woman \<noteq> man"
    and whole: "\<forall>person. has person higher \<and> has person lower"
    and contemplation: "attendsEternal higher"
    and practical: "\<not> attendsEternal lower"
  shows "(higher \<noteq> lower \<and> has woman higher \<and> has man lower) \<and> \<not> (\<forall>person. has person higher \<longrightarrow> person = man) \<and> \<not> (\<forall>person. has person lower \<longrightarrow> person = woman)"
proof -
 note order = distinct_offices_of_one_reason_do_not_require_two_rational_souls[where higher=higher and lower=lower and bearer="\<lambda>_. woman" and attendsEternal=attendsEternal, OF refl contemplation practical]
 show ?thesis using order whole persons by metis
qed

lemma the_two_readings_in_lombards_pauline_gloss_agree_on_one_mind_without_giving_the_same_psychological_referent_to_the_woman:
  fixes woman :: "'role"
    and lower sensitive :: "'power"
    and oneMind :: "'mind"
    and owner :: "'power \<Rightarrow> 'mind"
    and first second :: "'role \<Rightarrow> 'power"
  assumes roles: "first woman = lower \<and> second woman = sensitive"
    and powers: "lower \<noteq> sensitive"
    and subject: "owner lower = oneMind \<and> owner sensitive = oneMind"
  shows "(first woman \<noteq> second woman \<and> owner (first woman) = owner (second woman)) \<and> \<not> (\<forall>r. first r = second r)"
  using assms by metis

lemma the_unaccepted_sensitive_movement_can_be_a_venial_fault_without_the_free_rational_assent_required_for_mortal_fault:
  fixes first resolved :: "'episode"
    and suggested moved agrees deed imputed venial mortal :: "'episode \<Rightarrow> bool"
  assumes firstMotion: "suggested first \<and> moved first"
    and noConsent: "\<not> agrees first"
    and interior: "agrees resolved"
    and noDeed: "\<not> deed resolved"
    and account: "\<forall>x. agrees x \<longrightarrow> imputed x"
    and light: "\<forall>x. suggested x \<longrightarrow> moved x \<longrightarrow> \<not> agrees x \<longrightarrow> venial x"
    and serious: "\<forall>x. mortal x \<longrightarrow> agrees x"
  shows "(venial first \<and> \<not> mortal first) \<and> \<not> (\<forall>x. venial x \<longrightarrow> agrees x) \<and> (\<exists>x. imputed x \<and> \<not> deed x)"
proof -
 note steps = an_inward_suggestion_can_be_resisted_and_consent_can_be_imputed_before_execution[where resisted=first and assented=resolved and suggested=suggested and moved=moved and reasonAgrees=agrees and deed=deed and imputed=imputed, OF firstMotion noConsent interior noDeed account]
 show ?thesis using steps light firstMotion noConsent serious by blast
qed

lemma the_reported_difference_between_once_and_often_cannot_be_replaced_by_a_single_test_counting_occurrences:
  fixes serious idle :: "'kind"
    and grave :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes once: "grave serious 1"
    and repeated: "\<forall>n. grave idle n \<longrightarrow> 1 < n"
  shows "(grave serious 1 \<and> \<not> grave idle 1) \<and> serious \<noteq> idle \<and> \<not> (\<forall>n k j. grave k n \<longleftrightarrow> grave j n)"
  using once repeated by (metis less_irrefl)

lemma broad_scriptural_sensuality_can_include_an_operation_of_lower_reason_that_the_strict_sensitive_power_does_not_exercise:
  fixes sense practical :: "'power"
    and animal temporalReason broad :: "'power \<Rightarrow> bool"
  assumes strictSense: "animal sense"
    and practicalOffice: "temporalReason practical"
    and distinct: "\<not> animal practical"
    and wideUsage: "\<forall>p. broad p \<longleftrightarrow> (animal p \<or> temporalReason p)"
  shows "(broad sense \<and> broad practical \<and> \<not> animal practical) \<and> \<not> (\<forall>p. broad p \<longrightarrow> animal p) \<and> sense \<noteq> practical"
  using assms by metis

lemma failure_to_persevere_and_absence_of_merit_do_not_cancel_the_initial_rectitude_of_the_will:
  fixes initial later :: "'stage"
    and stands advance further merits resists willsEvil willsToStand upright :: "'stage \<Rightarrow> bool"
  assumes creation: "stands initial"
    and beforeFurther: "\<not> further initial"
    and aid: "\<forall>s. advance s \<longrightarrow> further s"
    and merit: "\<forall>s. merits s \<longrightarrow> advance s"
    and resistance: "\<forall>s. stands s \<longrightarrow> resists s"
    and innocence: "\<not> willsEvil initial"
    and rectitude: "\<forall>s. willsToStand s \<longrightarrow> \<not> willsEvil s \<longrightarrow> upright s"
    and purpose: "willsToStand initial"
    and declines: "\<not> willsToStand later"
  shows "(upright initial \<and> resists initial \<and> \<not> merits initial) \<and> (initial \<noteq> later \<and> \<not> (\<forall>s. willsToStand s)) \<and> \<not> (\<forall>s. upright s \<longrightarrow> merits s)"
proof -
 note firstStage = original_aid_allows_resistance_without_meriting_further_grace[where initial=initial and stands=stands and advance=advance and further=further and merits=merits and resists=resists, OF creation beforeFurther aid merit resistance]
 note stages = initial_rectitude_of_the_will_does_not_require_perseverance_through_every_stage[where first=initial and fall=later and willsToStand=willsToStand, OF purpose declines]
 show ?thesis using firstStage stages purpose innocence rectitude by blast
qed

lemma natural_inclination_toward_the_good_can_precede_the_aid_required_for_effectively_choosing_it:
  fixes first later :: "'occasion"
    and inclinesToGood aided effectivelyChoosesGood :: "'occasion \<Rightarrow> bool"
  assumes initial: "inclinesToGood first"
    and without: "\<not> aided first"
    and needed: "\<forall>t. effectivelyChoosesGood t \<longrightarrow> aided t"
    and receives: "aided later \<and> inclinesToGood later"
    and raises: "\<forall>t. aided t \<longrightarrow> inclinesToGood t \<longrightarrow> effectivelyChoosesGood t"
  shows "(inclinesToGood first \<and> \<not> effectivelyChoosesGood first) \<and> (effectivelyChoosesGood later \<and> first \<noteq> later) \<and> \<not> (\<forall>t. inclinesToGood t \<longrightarrow> effectivelyChoosesGood t)"
  using assms by metis

lemma a_good_choice_requiring_the_aid_of_grace_does_not_make_grace_the_active_source_of_an_evil_choice:
  fixes good evil :: "'act"
    and grace will :: "'source"
    and chosenGood chosenEvil assisted :: "'act \<Rightarrow> bool"
    and fromSource :: "'act \<Rightarrow> 'source \<Rightarrow> bool"
  assumes success: "chosenGood good"
    and requiresAid: "\<forall>x. chosenGood x \<longrightarrow> assisted x"
    and bad: "chosenEvil evil"
    and withdrawal: "\<forall>x. chosenEvil x \<longrightarrow> \<not> assisted x"
    and authors: "fromSource evil will \<and> \<not> fromSource evil grace"
  shows "(assisted good \<and> \<not> assisted evil) \<and> (good \<noteq> evil \<and> will \<noteq> grace) \<and> \<not> (\<forall>x. \<not> assisted x \<longrightarrow> fromSource x grace)"
  using assms by metis

lemma sensing_what_is_bodily_and_desiring_what_is_bodily_are_different_acts_of_the_same_sensitive_power:
  fixes animal :: "'agent"
    and perceiving seeking :: "'act"
    and senses desires discerns freeJudgment :: "'agent \<Rightarrow> bool"
    and sensitive appetitive :: "'act \<Rightarrow> bool"
  assumes perception: "senses animal"
    and desire: "desires animal"
    and noReason: "\<not> discerns animal"
    and requiresJudgment: "\<forall>x. freeJudgment x \<longrightarrow> discerns x"
    and acts: "sensitive perceiving \<and> sensitive seeking"
    and difference: "\<not> appetitive perceiving \<and> appetitive seeking"
  shows "(sensitive perceiving \<and> sensitive seeking \<and> perceiving \<noteq> seeking) \<and> (senses animal \<and> desires animal \<and> \<not> freeJudgment animal) \<and> \<not> (\<forall>a. sensitive a \<longrightarrow> appetitive a)"
proof -
 note limit = sensation_and_appetite_are_insufficient_for_the_rational_choice_lombard_defines[where animal=animal and senses=senses and desires=desires and discerns=discerns and freeJudgment=freeJudgment, OF perception desire noReason requiresJudgment]
 show ?thesis using limit acts difference perception desire by metis
qed

lemma the_recollection_of_a_sensible_image_can_remain_exterior_while_deliberate_comparison_of_sensible_images_uses_reason:
  fixes recollect compare :: "'act"
    and usesSensibleImage sharedWithBeasts exterior engagesReason :: "'act \<Rightarrow> bool"
  assumes uses: "usesSensibleImage recollect \<and> usesSensibleImage compare"
    and common: "sharedWithBeasts recollect"
    and outer: "\<forall>x. sharedWithBeasts x \<longrightarrow> exterior x"
    and precise: "\<forall>x. sharedWithBeasts x \<longrightarrow> \<not> engagesReason x"
    and deliberate: "engagesReason compare"
  shows "(exterior recollect \<and> \<not> engagesReason recollect \<and> usesSensibleImage recollect) \<and> (engagesReason compare \<and> usesSensibleImage compare) \<and> \<not> (\<forall>x. usesSensibleImage x \<longrightarrow> \<not> engagesReason x) \<and> \<not> (\<forall>x. usesSensibleImage x \<longrightarrow> engagesReason x)"
  using assms by metis

lemma judging_a_changeable_body_by_an_unchanging_measure_distinguishes_the_measure_from_what_it_measures:
  fixes body standard :: "'object"
    and changes immutable :: "'object \<Rightarrow> bool"
    and judgedBy :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes altered: "changes body"
    and rule: "immutable standard"
    and fixed: "\<forall>x. immutable x \<longrightarrow> \<not> changes x"
    and comparison: "judgedBy body standard"
  shows "(judgedBy body standard \<and> body \<noteq> standard) \<and> \<not> (\<forall>x y. judgedBy x y \<longrightarrow> changes x \<longrightarrow> changes y)"
  using assms by metis

lemma discerning_the_good_and_the_evil_does_not_ensure_choice_of_the_good_that_one_discerns:
  fixes wrong right :: "'occasion"
    and good evil :: "'act"
    and chosen :: "'occasion \<Rightarrow> 'act"
    and judgesGood judgesEvil :: "'occasion \<Rightarrow> 'act \<Rightarrow> bool"
    and aided :: "'occasion \<Rightarrow> bool"
  assumes discerns: "\<forall>c. judgesGood c good \<and> judgesEvil c evil"
    and opposed: "\<forall>c a. judgesEvil c a \<longrightarrow> \<not> judgesGood c a"
    and wrongChoice: "chosen wrong = evil"
    and rightChoice: "chosen right = good"
    and requiresAid: "\<forall>c. chosen c = good \<longrightarrow> aided c"
  shows "(judgesGood wrong good \<and> judgesEvil wrong (chosen wrong) \<and> chosen wrong \<noteq> good) \<and> (chosen right = good \<and> aided right) \<and> \<not> (\<forall>c a. judgesGood c a \<longrightarrow> chosen c = a)"
proof -
 have recognized: "judgesEvil wrong (chosen wrong)" using wrongChoice discerns by simp
 have missed: "chosen wrong \<noteq> good" using recognized opposed discerns by metis
 show ?thesis using recognized missed discerns rightChoice requiresAid by blast
qed

lemma the_absence_of_the_written_law_does_not_excuse_a_recognized_wrong_or_supply_the_grace_and_faith_of_the_salvific_reading:
  fixes wrong right :: "'occasion"
    and good evil :: "'act"
    and chosen :: "'occasion \<Rightarrow> 'act"
    and judgesGood judgesEvil :: "'occasion \<Rightarrow> 'act \<Rightarrow> bool"
    and aided :: "'occasion \<Rightarrow> bool"
    and hasWritten liable saved hasFaith :: "'occasion \<Rightarrow> bool"
  assumes discerns: "\<forall>c. judgesGood c good \<and> judgesEvil c evil"
    and opposed: "\<forall>c a. judgesEvil c a \<longrightarrow> \<not> judgesGood c a"
    and wrongChoice: "chosen wrong = evil"
    and rightChoice: "chosen right = good"
    and requiresAid: "\<forall>c. chosen c = good \<longrightarrow> aided c"
    and noWritten: "\<not> hasWritten wrong"
    and responsible: "\<forall>c. judgesEvil c (chosen c) \<longrightarrow> liable c"
    and salvation: "saved right"
    and renewal: "\<forall>c. saved c \<longrightarrow> aided c \<and> hasFaith c"
  shows "(judgesEvil wrong (chosen wrong) \<and> liable wrong \<and> \<not> hasWritten wrong) \<and> (chosen right = good \<and> aided right \<and> hasFaith right) \<and> \<not> (\<forall>c. liable c \<longrightarrow> hasWritten c) \<and> \<not> (\<forall>c a. judgesGood c a \<longrightarrow> chosen c = a)"
proof -
 note cases = discerning_the_good_and_the_evil_does_not_ensure_choice_of_the_good_that_one_discerns[where wrong=wrong and right=right and good=good and evil=evil and chosen=chosen and judgesGood=judgesGood and judgesEvil=judgesEvil and aided=aided, OF discerns opposed wrongChoice rightChoice requiresAid]
 have liable: "liable wrong" using cases responsible by blast
 have faith: "hasFaith right" using salvation renewal by blast
 show ?thesis using cases liable faith noWritten by blast
qed

lemma the_actual_loss_of_original_immunity_distinguishes_it_from_the_irreversible_freedom_promised_in_glory:
  fixes original present glory :: "'stage"
    and miserable canBeMiserable :: "'stage \<Rightarrow> bool"
    and reaches :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes innocence: "\<not> miserable original"
    and penalty: "miserable present"
    and confirmed: "\<not> canBeMiserable glory"
    and actuality: "\<forall>s. miserable s \<longrightarrow> canBeMiserable s"
    and history: "reaches original present"
    and possibility: "\<forall>x y. reaches x y \<longrightarrow> miserable y \<longrightarrow> canBeMiserable x"
  shows "(\<not> miserable original \<and> canBeMiserable original) \<and> (\<not> miserable glory \<and> \<not> canBeMiserable glory) \<and> (original \<noteq> present \<and> present \<noteq> glory \<and> original \<noteq> glory) \<and> \<not> (\<forall>s. (\<not> miserable s) \<longrightarrow> \<not> canBeMiserable s)"
proof -
 note limits = freedom_from_present_misery_and_impossibility_of_future_misery_distinguish_two_innocent_states[where before=original and present=present and finalState=glory and miserable=miserable and canBeMiserable=canBeMiserable, OF innocence penalty confirmed actuality]
 have lost: "canBeMiserable original" using possibility history penalty by blast
 show ?thesis using lost limits confirmed by blast
qed

lemma being_a_creature_now_and_a_child_by_adoption_before_glory_do_not_name_disjoint_natures:
  fixes believer convert :: "'person"
    and now later :: "'time"
    and creature :: "'person \<Rightarrow> bool"
    and child manifest :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes created: "creature believer \<and> creature convert"
    and adopted: "child believer now"
    and awaited: "\<not> manifest believer now"
    and appears: "manifest believer later"
    and newFaith: "\<not> child convert now \<and> child convert later"
  shows "(\<exists>p. creature p \<and> child p now \<and> \<not> manifest p now) \<and> (\<exists>p. creature p \<and> \<not> child p now \<and> child p later) \<and> (now \<noteq> later \<and> believer \<noteq> convert) \<and> \<not> (\<forall>p. creature p \<longrightarrow> \<not> child p now)"
  using assms by metis

lemma finding_every_kind_of_creaturely_life_in_man_does_not_assign_the_sensation_of_groaning_to_stones_or_corruption_to_holy_angels:
  fixes human stone angel :: "'being"
    and bodily animal spiritual :: "'kind"
    and creature senses groans exposedToDestruction liberatedFromDestruction :: "'being \<Rightarrow> bool"
    and shares :: "'being \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes kinds: "\<forall>k. k = bodily \<or> k = animal \<or> k = spiritual"
    and humanKinds: "shares human bodily \<and> shares human animal \<and> shares human spiritual"
    and created: "creature stone \<and> creature angel"
    and stoneCase: "\<not> senses stone"
    and sensation: "\<forall>x. groans x \<longrightarrow> senses x"
    and angelCase: "\<not> exposedToDestruction angel"
    and relief: "\<forall>x. liberatedFromDestruction x \<longrightarrow> exposedToDestruction x"
  shows "(\<forall>k. shares human k) \<and> (\<not> groans stone \<and> \<not> liberatedFromDestruction angel) \<and> \<not> (\<forall>x. creature x \<longrightarrow> groans x) \<and> \<not> (\<forall>x. creature x \<longrightarrow> liberatedFromDestruction x)"
proof -
 have allKinds: "\<forall>k. shares human k" using kinds humanKinds by metis
 have silent: "\<not> groans stone" using sensation stoneCase by blast
 have exempt: "\<not> liberatedFromDestruction angel" using relief angelCase by blast
 show ?thesis using allKinds silent exempt created by blast
qed

lemma the_spirits_free_distribution_supplies_ambroses_argument_for_the_sons_freedom_only_with_his_further_premise_about_their_rank:
  fixes spirit son :: "'agent"
    and healing works :: "'gift"
    and gives byChoice :: "'agent \<Rightarrow> 'gift \<Rightarrow> bool"
    and freelyActs :: "'agent \<Rightarrow> bool"
    and superior :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes healingGift: "gives spirit healing"
    and worksGift: "gives spirit works"
    and paul: "\<forall>g. gives spirit g \<longrightarrow> byChoice spirit g"
    and exercise: "\<forall>x g. byChoice x g \<longrightarrow> freelyActs x"
    and comparison: "\<forall>x y. freelyActs x \<longrightarrow> \<not> freelyActs y \<longrightarrow> superior x y"
    and equalRank: "\<not> superior spirit son"
  shows "(byChoice spirit healing \<and> byChoice spirit works \<and> freelyActs spirit) \<and> freelyActs son \<and> \<not> (freelyActs spirit \<and> \<not> freelyActs son)"
  using assms by metis

lemma freedom_through_the_son_can_exclude_the_rule_of_a_surviving_desire_while_preserving_obedience_to_justice:
  fixes captive healed :: "'person"
    and delivered bound able serves enjoys stirred consents reigns :: "'person \<Rightarrow> bool"
  assumes prior: "\<not> delivered captive"
    and bondage: "\<forall>p. \<not> delivered p \<longrightarrow> bound p"
    and impeded: "\<forall>p. bound p \<longrightarrow> \<not> able p"
    and healedPower: "able healed"
    and duty: "\<forall>p. able p \<longrightarrow> serves p"
    and joy: "enjoys healed"
    and anger: "stirred healed"
    and restraint: "\<not> consents healed"
    and rule: "\<forall>p. reigns p \<longrightarrow> consents p"
  shows "(delivered healed \<and> serves healed \<and> enjoys healed) \<and> (stirred healed \<and> \<not> reigns healed) \<and> \<not> (\<forall>p. delivered p \<longrightarrow> \<not> stirred p) \<and> \<not> (\<forall>p. delivered p \<longrightarrow> \<not> serves p)"
proof -
 note service = pauls_service_to_justice_and_service_to_sin_are_opposed_forms_of_voluntary_service[where captive=captive and just=healed and delivered=delivered and bound=bound and ableForGood=able and servesJustice=serves and delightsInRight=enjoys, OF prior bondage impeded healedPower duty joy]
 have remaining: "stirred healed \<and> \<not> reigns healed" using anger restraint rule by blast
 show ?thesis using service remaining by blast
qed

lemma the_same_words_about_willing_and_perfecting_can_be_spoken_of_bondage_or_of_the_unfinished_healing_of_a_just_person:
  fixes unredeemed just :: "'person"
    and willsGood completesGood redeemed performsGood :: "'person \<Rightarrow> bool"
  assumes firstVoice: "willsGood unredeemed \<and> \<not> completesGood unredeemed"
    and unfreed: "\<not> redeemed unredeemed"
    and secondVoice: "willsGood just \<and> \<not> completesGood just"
    and delivered: "redeemed just"
    and interior: "performsGood just"
  shows "(\<exists>p. willsGood p \<and> \<not> completesGood p \<and> \<not> redeemed p) \<and> (\<exists>p. willsGood p \<and> \<not> completesGood p \<and> redeemed p \<and> performsGood p) \<and> \<not> (\<forall>p. willsGood p \<longrightarrow> \<not> completesGood p \<longrightarrow> \<not> redeemed p) \<and> \<not> (\<forall>p. \<not> completesGood p \<longrightarrow> \<not> performsGood p)"
  using assms by metis

lemma the_two_historical_persons_in_the_garden_do_not_supply_two_personal_bearers_for_the_two_offices_of_one_reason:
  fixes higher lower :: "'office"
    and adam eve :: "'person"
    and bearer :: "'office \<Rightarrow> 'person"
    and attendsEternal :: "'office \<Rightarrow> bool"
    and underJudgment :: "'person \<Rightarrow> bool"
  assumes historical: "adam \<noteq> eve"
    and oneMind: "bearer higher = bearer lower"
    and contemplation: "attendsEternal higher"
    and temporal: "\<not> attendsEternal lower"
    and personal: "underJudgment (bearer lower)"
  shows "(adam \<noteq> eve \<and> higher \<noteq> lower \<and> bearer higher = bearer lower) \<and> underJudgment (bearer higher) \<and> \<not> (underJudgment (bearer lower) \<and> \<not> underJudgment (bearer higher))"
proof -
  note offices = distinct_offices_of_one_reason_do_not_require_two_rational_souls[where higher=higher and lower=lower and bearer=bearer and attendsEternal=attendsEternal, OF oneMind contemplation temporal]
  have samePerson: "underJudgment (bearer higher)" using offices personal by simp
  show ?thesis using offices historical samePerson by blast
qed

lemma the_duration_of_an_unwanted_motion_and_the_choice_to_dwell_on_it_can_be_separated_while_outward_execution_is_absent:
  fixes retained resisted :: "'episode"
    and duration :: "'episode \<Rightarrow> nat"
    and lingers plan grave deliberatelyEntertains :: "'episode \<Rightarrow> bool"
  assumes inward: "lingers retained"
    and noPlan: "\<not> plan retained"
    and chosen: "\<forall>x. lingers x \<longrightarrow> grave x"
    and resists: "\<not> deliberatelyEntertains resisted"
    and accountability: "\<forall>x. grave x \<longrightarrow> deliberatelyEntertains x"
    and sameTime: "duration retained = duration resisted"
    and noExterior: "\<not> plan resisted"
  shows "(grave retained \<and> \<not> grave resisted) \<and> (\<not> plan retained \<and> \<not> plan resisted) \<and> \<not> (\<forall>x y. duration x = duration y \<longrightarrow> (grave x \<longleftrightarrow> grave y))"
proof -
  note first = prolonged_delight_can_be_grave_without_a_plan_for_external_execution[where indulgence=retained and lingers=lingers and plan=plan and grave=grave, OF inward noPlan chosen]
  have second: "\<not> grave resisted" using resists accountability by blast
  show ?thesis using first second noPlan noExterior sameTime by blast
qed

lemma the_petition_for_forgiveness_of_deliberately_entertained_thoughts_concerns_the_whole_agent_even_without_a_decision_to_act:
  fixes agent :: "'person"
    and thought execution :: "'episode"
    and degree :: "'episode \<Rightarrow> nat"
    and owesPetition pardoned finallyLiable :: "'person \<Rightarrow> bool"
    and retained planned :: "'episode \<Rightarrow> bool"
  assumes indulgence: "retained thought \<and> \<not> planned thought"
    and action: "planned execution"
    and lesser: "0 < degree thought \<and> degree thought < degree execution"
    and ask: "\<forall>e. retained e \<longrightarrow> 0 < degree e \<longrightarrow> owesPetition agent"
    and remedy: "pardoned agent \<longrightarrow> \<not> finallyLiable agent"
  shows "(thought \<noteq> execution \<and> owesPetition agent \<and> degree thought < degree execution) \<and> (pardoned agent \<longrightarrow> \<not> (owesPetition agent \<and> finallyLiable agent))"
  using assms by metis

lemma the_fall_fulfils_the_divine_judgment_concerning_adam_while_his_choice_fails_to_execute_the_divine_command:
  fixes firstFall :: "'choice"
    and obeys rewarded judged fulfilled :: "'choice \<Rightarrow> bool"
  assumes voluntary: "\<not> obeys firstFall"
    and good: "\<forall>x. obeys x \<longrightarrow> rewarded x"
    and evil: "\<forall>x. \<not> obeys x \<longrightarrow> judged x"
    and byGood: "\<forall>x. rewarded x \<longrightarrow> fulfilled x"
    and aboutEvil: "\<forall>x. judged x \<longrightarrow> fulfilled x"
  shows "(\<forall>x. fulfilled x) \<and> (\<not> obeys firstFall \<and> judged firstFall \<and> fulfilled firstFall) \<and> \<not> (\<forall>x. fulfilled x \<longrightarrow> obeys x)"
proof -
 note branches = reward_or_judgment_fulfils_the_order[where obeys=obeys and rewarded=rewarded and judged=judged and orderFulfilled=fulfilled, OF good evil byGood aboutEvil]
 show ?thesis using branches voluntary evil by blast
qed

lemma the_aid_without_which_the_first_human_could_not_stand_does_not_by_itself_supply_the_willing_that_would_have_issued_in_perseverance:
  fixes adam :: "'person"
    and aided canStay wantsToStay continues falls culpable :: "'person \<Rightarrow> bool"
  assumes failed: "falls adam \<and> culpable adam"
    and excludes: "\<forall>p. falls p \<longrightarrow> \<not> continues p"
    and attributable: "\<forall>p. culpable p \<longrightarrow> canStay p"
    and necessary: "\<forall>p. canStay p \<longrightarrow> aided p"
    and original: "\<forall>p. aided p \<longrightarrow> wantsToStay p \<longrightarrow> continues p"
  shows "(aided adam \<and> canStay adam \<and> \<not> wantsToStay adam) \<and> (\<forall>p. \<not> aided p \<longrightarrow> \<not> culpable p) \<and> \<not> (\<forall>p. aided p \<longrightarrow> wantsToStay p)"
  using assms by metis

lemma the_original_resistance_compared_with_the_angels_has_distinct_rewards_under_perseverance_and_under_the_mere_absence_of_a_fall:
  fixes angel struggle :: "'case"
    and bareAvoidance perseveringWill :: "'ground"
    and resists inclined escapes creditedForPersevering :: "'case \<Rightarrow> bool"
    and credited :: "'case \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes innocent: "\<not> inclined angel"
    and angelStands: "resists angel"
    and awardNeedsOccasion: "\<forall>x. credited x bareAvoidance \<longrightarrow> inclined x"
    and escapesPenalty: "\<forall>x. resists x \<longrightarrow> escapes x"
    and augustine: "creditedForPersevering angel"
    and positive: "\<forall>x. creditedForPersevering x \<longrightarrow> credited x perseveringWill"
    and laterCase: "resists struggle \<and> credited struggle bareAvoidance"
  shows "(escapes angel \<and> \<not> credited angel bareAvoidance \<and> credited angel perseveringWill) \<and> bareAvoidance \<noteq> perseveringWill \<and> (inclined struggle \<and> \<not> (\<forall>x. resists x \<longrightarrow> credited x bareAvoidance))"
proof -
 note first = avoiding_punishment_by_resistance_does_not_always_merit_a_reward[where innocent=angel and resists=resists and inclined=inclined and rewarded="\<lambda>x. credited x bareAvoidance" and escapesPenalty=escapes, OF innocent angelStands awardNeedsOccasion escapesPenalty]
 show ?thesis using first innocent awardNeedsOccasion augustine positive laterCase by fastforce
qed

lemma the_integrity_of_the_original_faculties_can_supply_the_ability_to_live_without_sin_without_supplying_meritorious_advance:
  fixes original :: "'stage"
    and freeFromCorruption upright sound vigorous stands resists advances merits further :: "'stage \<Rightarrow> bool"
  assumes gifts: "freeFromCorruption original \<and> upright original \<and> sound original \<and> vigorous original"
    and intact: "\<forall>s. freeFromCorruption s \<longrightarrow> upright s \<longrightarrow> sound s \<longrightarrow> vigorous s \<longrightarrow> stands s"
    and alone: "\<not> further original"
    and addition: "\<forall>s. advances s \<longrightarrow> further s"
    and merit: "\<forall>s. merits s \<longrightarrow> advances s"
    and resistance: "\<forall>s. stands s \<longrightarrow> resists s"
  shows "(stands original \<and> resists original \<and> \<not> advances original \<and> \<not> merits original) \<and> \<not> (\<forall>s. freeFromCorruption s \<longrightarrow> upright s \<longrightarrow> sound s \<longrightarrow> vigorous s \<longrightarrow> merits s)"
proof -
 have stable: "stands original" using gifts intact by blast
 note earlier = original_aid_allows_resistance_without_meriting_further_grace[where initial=original and stands=stands and advance=advances and further=further and merits=merits and resists=resists, OF stable alone addition merit resistance]
 show ?thesis using gifts stable earlier addition alone by blast
qed

lemma the_presence_of_a_living_sensitive_operation_outside_the_inner_man_and_a_practical_rational_operation_inside_mark_two_different_boundaries:
  fixes sensation practical contemplation :: "'operation"
    and sharedWithBeasts bodilyMatter outside rational attendsTemporal attendsEternal :: "'operation \<Rightarrow> bool"
  assumes life: "sharedWithBeasts sensation \<and> \<not> bodilyMatter sensation"
    and action: "rational practical \<and> attendsTemporal practical"
    and vision: "rational contemplation \<and> attendsEternal contemplation"
    and boundary: "\<forall>x. outside x \<longleftrightarrow> sharedWithBeasts x"
    and proper: "\<forall>x. rational x \<longrightarrow> \<not> sharedWithBeasts x"
  shows "(outside sensation \<and> \<not> bodilyMatter sensation) \<and> (attendsTemporal practical \<and> \<not> outside practical) \<and> (attendsEternal contemplation \<and> \<not> outside contemplation) \<and> \<not> (\<forall>x. outside x \<longleftrightarrow> bodilyMatter x)"
  using assms by metis

lemma the_helper_for_temporal_government_shares_the_rational_mind_while_its_office_and_its_sign_of_subjection_differ:
  fixes higher lower :: "'office"
    and bearer :: "'office \<Rightarrow> 'mind"
    and eternal governsTemporals rational sharedWithBeasts suitable oughtGovern oughtObey coveredInImage :: "'office \<Rightarrow> bool"
  assumes one: "bearer higher = bearer lower"
    and view: "eternal higher"
    and practical: "\<not> eternal lower \<and> governsTemporals lower \<and> rational lower"
    and qualification: "\<forall>p. suitable p \<longleftrightarrow> rational p \<and> governsTemporals p"
    and animal: "\<forall>p. sharedWithBeasts p \<longrightarrow> \<not> rational p"
    and ranking: "oughtGovern higher \<and> oughtObey lower"
    and covering: "\<forall>p. (oughtGovern p \<longrightarrow> \<not> coveredInImage p) \<and> (oughtObey p \<longrightarrow> coveredInImage p)"
  shows "(higher \<noteq> lower \<and> bearer higher = bearer lower) \<and> (suitable lower \<and> \<not> sharedWithBeasts lower) \<and> (\<forall>p. sharedWithBeasts p \<longrightarrow> \<not> suitable p) \<and> (\<not> coveredInImage higher \<and> coveredInImage lower)"
proof -
 note unity = distinct_offices_of_one_reason_do_not_require_two_rational_souls[where higher=higher and lower=lower and bearer=bearer and attendsEternal=eternal, OF one view _]
 show ?thesis using unity practical qualification animal ranking covering by blast
qed

lemma preventing_execution_and_failing_to_restrain_voluntary_delight_are_different_exercises_of_the_higher_offices_authority:
  fixes prompt lingering :: "'episode"
    and blocksExecution rejectsAtOnce voluntaryDelight owesRestraint defectiveRestraint plansDeed grave venial :: "'episode \<Rightarrow> bool"
  assumes first: "blocksExecution prompt \<and> rejectsAtOnce prompt"
    and second: "blocksExecution lingering \<and> voluntaryDelight lingering \<and> owesRestraint lingering"
    and restriction: "\<forall>e. blocksExecution e \<longrightarrow> \<not> plansDeed e"
    and immediate: "\<forall>e. rejectsAtOnce e \<longrightarrow> venial e"
    and shortfall: "\<forall>e. owesRestraint e \<longrightarrow> voluntaryDelight e \<longrightarrow> defectiveRestraint e"
    and culpability: "\<forall>e. defectiveRestraint e \<longrightarrow> grave e"
  shows "(venial prompt \<and> \<not> plansDeed prompt) \<and> (defectiveRestraint lingering \<and> grave lingering \<and> \<not> plansDeed lingering) \<and> \<not> (\<forall>e. blocksExecution e \<longrightarrow> \<not> defectiveRestraint e)"
  using assms by metis

lemma the_closed_garden_and_the_moved_appetite_exclude_an_inference_from_inward_suggestion_to_an_already_accepted_temptation:
  fixes guarded assented :: "'episode"
    and suggested stirred guards admits rationallyAssents expelled remainsBlessed :: "'episode \<Rightarrow> bool"
  assumes first: "guards guarded \<and> suggested guarded"
    and defense: "\<forall>e. guards e \<longrightarrow> \<not> admits e"
    and second: "rationallyAssents assented"
    and acceptance: "\<forall>e. rationallyAssents e \<longrightarrow> admits e"
    and necessary: "\<forall>e. rationallyAssents e \<longrightarrow> stirred e"
    and loss: "\<forall>e. rationallyAssents e \<longrightarrow> expelled e"
    and paradise: "\<forall>e. expelled e \<longrightarrow> \<not> remainsBlessed e"
  shows "(suggested guarded \<and> \<not> admits guarded \<and> \<not> rationallyAssents guarded) \<and> (stirred assented \<and> admits assented \<and> \<not> guards assented \<and> \<not> remainsBlessed assented) \<and> \<not> (\<forall>e. suggested e \<longrightarrow> rationallyAssents e)"
  using assms by metis

lemma readiness_to_act_as_soon_as_the_opportunity_is_present_can_be_imputable_before_the_essential_outward_condition_is_met:
  fixes resolved :: "'act"
    and ready higherAssents grave imputed opportunity performs :: "'act \<Rightarrow> bool"
  assumes intention: "ready resolved"
    and decision: "\<forall>a. ready a \<longrightarrow> higherAssents a"
    and weight: "\<forall>a. higherAssents a \<longrightarrow> grave a"
    and account: "\<forall>a. higherAssents a \<longrightarrow> imputed a"
    and obstacle: "\<not> opportunity resolved"
    and requiresOpening: "\<forall>a. performs a \<longrightarrow> opportunity a"
  shows "(higherAssents resolved \<and> grave resolved \<and> imputed resolved \<and> \<not> performs resolved) \<and> (\<exists>a. ready a \<and> \<not> performs a) \<and> \<not> (\<forall>a. imputed a \<longrightarrow> performs a)"
proof -
 note separated = full_consent_can_precede_external_execution[where act=resolved and consents=ready and opportunity=opportunity and performs=performs, OF intention obstacle requiresOpening]
 show ?thesis using separated intention decision weight account obstacle requiresOpening by blast
qed

lemma the_first_operation_in_the_ascent_that_is_not_shared_with_animals_is_also_the_first_properly_rational_operation:
  fixes firstDistinct :: "'step"
    and earlier :: "'step \<Rightarrow> 'step \<Rightarrow> bool"
    and common rational sensitive :: "'step \<Rightarrow> bool"
  assumes first: "\<not> common firstDistinct"
    and before: "\<forall>s. earlier s firstDistinct \<longrightarrow> common s"
    and classification: "\<forall>s. rational s \<longleftrightarrow> \<not> common s"
    and outerRule: "\<forall>s. common s \<longrightarrow> sensitive s"
  shows "rational firstDistinct \<and> (\<forall>s. earlier s firstDistinct \<longrightarrow> sensitive s \<and> \<not> rational s) \<and> \<not> (\<exists>s. earlier s firstDistinct \<and> rational s)"
  using assms by metis

lemma the_objection_from_resistance_to_meritorious_progress_fails_at_the_claim_that_every_resistance_is_a_merit:
  fixes initial :: "'stage"
    and stands advances further merits resists :: "'stage \<Rightarrow> bool"
  assumes initialStanding: "stands initial"
    and alone: "\<not> further initial"
    and added: "\<forall>s. advances s \<longrightarrow> further s"
    and merit: "\<forall>s. merits s \<longrightarrow> advances s"
    and resistance: "\<forall>s. stands s \<longrightarrow> resists s"
  shows "((\<forall>s. resists s \<longrightarrow> merits s) \<longrightarrow> advances initial) \<and> resists initial \<and> \<not> advances initial \<and> \<not> (\<forall>s. resists s \<longrightarrow> merits s)"
proof -
 note prior = original_aid_allows_resistance_without_meriting_further_grace[where initial=initial and stands=stands and advance=advances and further=further and merits=merits and resists=resists, OF initialStanding alone added merit resistance]
 show ?thesis using prior added alone merit by blast
qed

lemma the_two_exchanges_in_the_garden_can_be_read_as_two_offers_of_temptation_without_making_the_second_consent_inevitable:
  fixes serpent woman man :: "'role"
    and sense lower higher :: "'office"
    and episode :: "'episode"
    and signifies :: "'role \<Rightarrow> 'office"
    and offers :: "'role \<Rightarrow> 'role \<Rightarrow> bool"
    and inwardOffer :: "'office \<Rightarrow> 'office \<Rightarrow> bool"
    and accepts :: "'office \<Rightarrow> 'episode \<Rightarrow> bool"
  assumes figures: "signifies serpent = sense \<and> signifies woman = lower \<and> signifies man = higher"
    and history: "offers serpent woman \<and> offers woman man"
    and analogy: "\<forall>p q. offers p q \<longrightarrow> inwardOffer (signifies p) (signifies q)"
    and oneAlone: "accepts lower episode \<and> \<not> accepts higher episode"
  shows "(inwardOffer sense lower \<and> inwardOffer lower higher) \<and> (accepts lower episode \<and> \<not> accepts higher episode) \<and> \<not> (\<forall>x y e. inwardOffer x y \<longrightarrow> accepts x e \<longrightarrow> accepts y e)"
  using assms by metis

lemma unless_the_mediators_grace_remits_the_chosen_inward_fault_the_consequence_attaches_to_the_whole_unpardoned_person:
  fixes agent :: "'person"
    and thought :: "'episode"
    and chosen makesPlan :: "'episode \<Rightarrow> bool"
    and belongsTo :: "'episode \<Rightarrow> 'person"
    and pardoned liable :: "'person \<Rightarrow> bool"
  assumes fault: "chosen thought \<and> \<not> makesPlan thought"
    and subject: "belongsTo thought = agent"
    and unlessRemitted: "\<forall>e. chosen e \<longrightarrow> \<not> pardoned (belongsTo e) \<longrightarrow> liable (belongsTo e)"
    and release: "\<forall>p. pardoned p \<longrightarrow> \<not> liable p"
  shows "(\<not> pardoned agent \<longrightarrow> liable agent) \<and> (pardoned agent \<longrightarrow> \<not> liable agent) \<and> (\<not> liable agent \<longleftrightarrow> pardoned agent) \<and> \<not> (\<forall>e. chosen e \<longrightarrow> makesPlan e)"
  using assms by metis

lemma two_open_alternatives_in_the_original_will_do_not_make_either_exercise_its_own_opposite_or_leave_their_outcomes_indifferent:
  fixes goodPath evilPath :: "'choice"
    and openToAdam goodVolition evilVolition fruitful punished :: "'choice \<Rightarrow> bool"
  assumes alternatives: "openToAdam goodPath \<and> goodVolition goodPath \<and> openToAdam evilPath \<and> evilVolition evilPath"
    and opposed: "\<forall>x. goodVolition x \<longrightarrow> \<not> evilVolition x"
    and consequences: "\<forall>x. (goodVolition x \<longrightarrow> fruitful x) \<and> (evilVolition x \<longrightarrow> punished x)"
  shows "(goodPath \<noteq> evilPath \<and> (openToAdam goodPath \<and> fruitful goodPath) \<and> (openToAdam evilPath \<and> punished evilPath)) \<and> \<not> (\<forall>x. openToAdam x \<longrightarrow> goodVolition x)"
  using assms by metis

end
