theory Lombard_First_Evil_And_Privation_Arguments
  imports Lombard_Remission_And_Visitation_Arguments
begin

lemma the_first_fault_cannot_presuppose_a_prior_evil_cause:
  fixes first :: "'reality"
    and causes prior :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and evil :: "'reality \<Rightarrow> bool"
  assumes priority: "\<forall>x. causes x first \<longrightarrow> prior x first"
    and firstness: "\<forall>x. prior x first \<longrightarrow> \<not> evil x"
  shows "\<not> (\<exists>x. causes x first \<and> evil x)"
  using assms by metis

lemma a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked:
  fixes human :: "'being"
    and goodNature defective wicked :: "'being \<Rightarrow> bool"
  assumes vice: "wicked human"
    and corrupt: "\<forall>x. wicked x \<longrightarrow> defective x"
    and subject: "\<forall>x. defective x \<longrightarrow> goodNature x"
  shows "(goodNature human \<and> wicked human) \<and> \<not> (\<forall>x. wicked x \<longrightarrow> \<not> goodNature x)"
proof -
  have defect: "defective human" using corrupt vice by blast
  have natural: "goodNature human" by (rule conjunct1[OF a_defect_in_the_soul_presupposes_an_existing_good_subject[where soul=human and good=goodNature and defective=defective, OF defect subject]])
  show ?thesis using natural vice by blast
qed

lemma the_reality_of_a_disordered_act_does_not_make_its_disorder_good:
  fixes transgression :: "'act"
    and existsAsAct goodAsBeing orderly culpable :: "'act \<Rightarrow> bool"
  assumes occurs: "existsAsAct transgression"
    and being: "\<forall>a. existsAsAct a \<longrightarrow> goodAsBeing a"
    and sin: "culpable transgression"
    and fault: "\<forall>a. culpable a \<longrightarrow> \<not> orderly a"
  shows "(goodAsBeing transgression \<and> \<not> orderly transgression) \<and> \<not> (\<forall>a. goodAsBeing a \<longrightarrow> orderly a)"
  using assms by metis

lemma a_negative_description_of_omission_can_signify_a_real_culpable_choice:
  fixes refusing hindered :: "'person"
    and doesDuty contempt :: "'person \<Rightarrow> bool"
  assumes omits: "\<not> doesDuty refusing"
    and intent: "contempt refusing"
    and hinderedOmission: "\<not> doesDuty hindered"
    and innocent: "\<not> contempt hindered"
  shows "(\<exists>p. \<not> doesDuty p \<and> contempt p) \<and> \<not> (\<forall>p. \<not> doesDuty p \<longrightarrow> contempt p)"
  using assms by metis

lemma withdrawal_from_an_omnipresent_creator_cannot_require_a_place_of_divine_absence:
  fixes sinner :: "'person"
    and place :: "'person \<Rightarrow> 'place"
    and present :: "'place \<Rightarrow> bool"
    and withdrawn :: "'person \<Rightarrow> bool"
  assumes omnipresent: "\<forall>l. present l"
    and fault: "withdrawn sinner"
  shows "present (place sinner) \<and> \<not> (\<forall>p. withdrawn p \<longrightarrow> \<not> present (place p))"
  using assms by metis

lemma universal_providence_excludes_chance_in_the_sense_of_an_ungoverned_event:
  fixes chance temerary governed :: "'event \<Rightarrow> bool"
  assumes accident: "\<forall>e. chance e \<longrightarrow> temerary e"
    and ungoverned: "\<forall>e. temerary e \<longrightarrow> \<not> governed e"
    and providence: "\<forall>e. governed e"
  shows "\<not> (\<exists>e. chance e)"
  using assms by metis

lemma a_prohibition_necessary_for_transgression_does_not_make_the_lawgiver_the_transgressor:
  fixes lawgiver offender :: "'person"
    and act :: "'act"
    and forbids violates :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and prohibited breach :: "'act \<Rightarrow> bool"
  assumes legislation: "forbids lawgiver act"
    and obedience: "\<not> violates lawgiver act"
    and offense: "violates offender act"
    and transgressed: "breach act"
    and condition: "\<forall>a. breach a \<longrightarrow> prohibited a"
  shows "prohibited act \<and> lawgiver \<noteq> offender \<and> \<not> (\<forall>p a. forbids p a \<longrightarrow> violates p a)"
  using assms by metis

lemma every_actual_cause_of_the_first_fault_is_good_under_the_stated_division:
  fixes first :: "'reality"
    and causes prior :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and good evil :: "'reality \<Rightarrow> bool"
  assumes source: "\<exists>x. causes x first"
    and priority: "\<forall>x. causes x first \<longrightarrow> prior x first"
    and firstness: "\<forall>x. prior x first \<longrightarrow> \<not> evil x"
    and division: "\<forall>x. causes x first \<longrightarrow> good x \<or> evil x"
  shows "(\<forall>x. causes x first \<longrightarrow> good x) \<and> (\<exists>x. causes x first \<and> good x)"
proof -
  have none: "\<not> (\<exists>x. causes x first \<and> evil x)"
    by (rule the_first_fault_cannot_presuppose_a_prior_evil_cause[where first=first and causes=causes and prior=prior and evil=evil, OF priority firstness])
  show ?thesis using none source division by blast
qed

lemma the_first_fault_can_be_an_evil_cause_of_later_faults_without_having_an_evil_cause_itself:
  fixes first later :: "'reality"
    and causes prior :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and good evil :: "'reality \<Rightarrow> bool"
  assumes source: "\<exists>x. causes x first"
    and priority: "\<forall>x. causes x first \<longrightarrow> prior x first"
    and firstness: "\<forall>x. prior x first \<longrightarrow> \<not> evil x"
    and division: "\<forall>x. causes x first \<longrightarrow> good x \<or> evil x"
    and defect: "evil first"
    and fruit: "causes first later"
  shows "(\<exists>x. causes x first \<and> good x) \<and> (\<exists>w. evil w \<and> causes w later) \<and> first \<noteq> later"
proof -
  have initial: "(\<forall>x. causes x first \<longrightarrow> good x) \<and> (\<exists>x. causes x first \<and> good x)"
    by (rule every_actual_cause_of_the_first_fault_is_good_under_the_stated_division[where first=first and causes=causes and prior=prior and good=good and evil=evil, OF source priority firstness division])
  show ?thesis using initial defect fruit priority firstness by metis
qed

lemma corruption_that_harms_a_surviving_nature_distinguishes_a_lost_good_from_a_remaining_good:
  fixes heldBefore heldAfter :: "'good \<Rightarrow> bool"
    and harm :: "bool"
  assumes wound: "harm"
    and harmless: "(\<forall>g. heldBefore g \<longrightarrow> heldAfter g) \<longrightarrow> \<not> harm"
    and survival: "\<exists>g. heldAfter g"
  shows "\<exists>lost remaining. heldBefore lost \<and> \<not> heldAfter lost \<and> heldAfter remaining \<and> lost \<noteq> remaining"
  using wound harmless survival by blast

lemma violation_of_natural_law_suffices_for_the_lawlessness_in_john_without_contempt_for_a_written_precept:
  fixes deed :: "'act"
    and natural written :: "'law"
    and divineLaw :: "'law \<Rightarrow> bool"
    and violates :: "'act \<Rightarrow> 'law \<Rightarrow> bool"
    and lawless :: "'act \<Rightarrow> bool"
  assumes naturalRule: "divineLaw natural"
    and breach: "violates deed natural"
    and noWrittenBreach: "\<not> violates deed written"
    and criterion: "\<forall>a l. divineLaw l \<longrightarrow> violates a l \<longrightarrow> lawless a"
  shows "(\<forall>a. violates a natural \<longrightarrow> lawless a) \<and> (lawless deed \<and> \<not> violates deed written) \<and> \<not> (\<forall>a. lawless a \<longrightarrow> violates a written)"
  using assms by metis

lemma a_supposed_highest_evil_cannot_be_a_bodily_or_an_incorporeal_positive_nature:
  fixes actual bodily incorporeal whollyEvil :: "'being \<Rightarrow> bool"
    and sensibleForm intelligibleForm :: "'being \<Rightarrow> 'form \<Rightarrow> bool"
    and measure :: "'being \<Rightarrow> 'mode \<Rightarrow> bool"
    and goodIn :: "'being \<Rightarrow> 'mode \<Rightarrow> bool"
  assumes division: "\<forall>b. actual b \<longrightarrow> bodily b \<or> incorporeal b"
    and sensible: "\<forall>b. bodily b \<longrightarrow> (\<exists>f. sensibleForm b f)"
    and intelligible: "\<forall>b. incorporeal b \<longrightarrow> (\<exists>f. intelligibleForm b f)"
    and measured: "\<forall>b f. sensibleForm b f \<or> intelligibleForm b f \<longrightarrow> (\<exists>m. measure b m)"
    and goodness: "\<forall>b m. measure b m \<longrightarrow> goodIn b m"
    and privation: "\<forall>b. whollyEvil b \<longrightarrow> (\<forall>m. \<not> goodIn b m)"
  shows "(\<forall>b. actual b \<longrightarrow> (\<exists>m. goodIn b m) \<and> \<not> (\<exists>b. actual b \<and> whollyEvil b))"
proof -
 have positive: "\<forall>b. actual b \<longrightarrow> (\<exists>m. goodIn b m)"
 proof (intro allI impI)
   fix b assume real: "actual b"
   have "\<exists>f. sensibleForm b f \<or> intelligibleForm b f" using division sensible intelligible real by blast
   then obtain m where "measure b m" using measured by blast
   then show "\<exists>m. goodIn b m" using goodness by blast
 qed
 show ?thesis using positive privation by blast
qed

lemma the_wicked_person_is_good_as_human_and_evil_as_unjust_under_two_distinct_respects:
  fixes human :: "'being"
    and nature iniquity :: "'respect"
    and goodNature defective wicked :: "'being \<Rightarrow> bool"
    and good evil :: "'being \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes vice: "wicked human"
    and corrupt: "\<forall>x. wicked x \<longrightarrow> defective x"
    and subject: "\<forall>x. defective x \<longrightarrow> goodNature x"
    and natural: "\<forall>x. goodNature x \<longrightarrow> good x nature"
    and moral: "\<forall>x. wicked x \<longrightarrow> evil x iniquity"
    and opposites: "\<forall>x r. good x r \<longrightarrow> \<not> evil x r"
  shows "(good human nature \<and> evil human iniquity) \<and> (\<not> evil human nature \<and> \<not> good human iniquity) \<and> nature \<noteq> iniquity"
proof -
 note bearer = a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked[where human=human and goodNature=goodNature and defective=defective and wicked=wicked, OF vice corrupt subject]
 show ?thesis using bearer natural moral opposites by metis
qed

lemma isaiahs_rebuke_applies_to_praising_the_fault_or_condemning_the_nature_while_the_qualified_twofold_judgment_escapes_it:
  fixes human :: "'being"
    and nature iniquity :: "'respect"
    and goodNature defective wicked :: "'being \<Rightarrow> bool"
    and good evil :: "'being \<Rightarrow> 'respect \<Rightarrow> bool"
    and honest :: "'judgment"
    and callsGood callsEvil :: "'judgment \<Rightarrow> 'respect \<Rightarrow> bool"
    and rebuked :: "'judgment \<Rightarrow> bool"
  assumes vice: "wicked human"
    and corrupt: "\<forall>x. wicked x \<longrightarrow> defective x"
    and subject: "\<forall>x. defective x \<longrightarrow> goodNature x"
    and natural: "\<forall>x. goodNature x \<longrightarrow> good x nature"
    and moral: "\<forall>x. wicked x \<longrightarrow> evil x iniquity"
    and opposites: "\<forall>x r. good x r \<longrightarrow> \<not> evil x r"
    and criterion: "\<forall>j. rebuked j \<longleftrightarrow> (\<exists>r. (callsGood j r \<and> evil human r) \<or> (callsEvil j r \<and> good human r))"
    and rightPraise: "\<forall>r. callsGood honest r \<longleftrightarrow> r = nature"
    and rightBlame: "\<forall>r. callsEvil honest r \<longleftrightarrow> r = iniquity"
  shows "(callsGood honest nature \<and> callsEvil honest iniquity \<and> \<not> rebuked honest) \<and> (\<forall>j. callsGood j iniquity \<or> callsEvil j nature \<longrightarrow> rebuked j)"
proof -
 note respects = the_wicked_person_is_good_as_human_and_evil_as_unjust_under_two_distinct_respects[where human=human and nature=nature and iniquity=iniquity and goodNature=goodNature and defective=defective and wicked=wicked and good=good and evil=evil, OF vice corrupt subject natural moral opposites]
 have praise: "callsGood honest r \<longleftrightarrow> r = nature" for r using rightPraise by blast
 have blame: "callsEvil honest r \<longleftrightarrow> r = iniquity" for r using rightBlame by blast
 have judge: "rebuked j \<longleftrightarrow> (\<exists>r. (callsGood j r \<and> evil human r) \<or> (callsEvil j r \<and> good human r))" for j using criterion by blast
 have safe: "\<not> rebuked honest" using respects by (simp add: judge praise blame ex_disj_distrib)
 have guilty: "callsGood j iniquity \<or> callsEvil j nature \<Longrightarrow> rebuked j" for j
 proof -
   assume charge: "callsGood j iniquity \<or> callsEvil j nature"
   show "rebuked j" unfolding judge using charge respects by blast
 qed
 show ?thesis using safe guilty by (simp add: praise blame)
qed

lemma the_same_subject_can_receive_opposite_descriptions_without_instantiating_both_contraries_in_one_respect:
  fixes human :: "'being"
    and nature iniquity :: "'respect"
    and goodNature defective wicked :: "'being \<Rightarrow> bool"
    and good evil :: "'being \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes vice: "wicked human"
    and corrupt: "\<forall>x. wicked x \<longrightarrow> defective x"
    and subject: "\<forall>x. defective x \<longrightarrow> goodNature x"
    and natural: "\<forall>x. goodNature x \<longrightarrow> good x nature"
    and moral: "\<forall>x. wicked x \<longrightarrow> evil x iniquity"
    and opposites: "\<forall>x r. good x r \<longrightarrow> \<not> evil x r"
  shows "((\<exists>r. good human r) \<and> (\<exists>r. evil human r)) \<and> \<not> (\<exists>r. good human r \<and> evil human r) \<and> \<not> (\<forall>x. (\<exists>r. good x r) \<longrightarrow> \<not> (\<exists>r. evil x r))"
proof -
 note respects = the_wicked_person_is_good_as_human_and_evil_as_unjust_under_two_distinct_respects[where human=human and nature=nature and iniquity=iniquity and goodNature=goodNature and defective=defective and wicked=wicked and good=good and evil=evil, OF vice corrupt subject natural moral opposites]
 show ?thesis using respects opposites by blast
qed

lemma bede_includes_an_offense_against_natural_innocence_without_requiring_that_the_offender_despise_a_known_written_law:
  fixes deed :: "'act"
    and natural written :: "'law"
    and divineLaw :: "'law \<Rightarrow> bool"
    and violates :: "'act \<Rightarrow> 'law \<Rightarrow> bool"
    and lawless knowsWritten despisesKnownWritten :: "'act \<Rightarrow> bool"
  assumes naturalRule: "divineLaw natural"
    and breach: "violates deed natural"
    and unwritten: "\<not> violates deed written"
    and criterion: "\<forall>x l. divineLaw l \<longrightarrow> violates x l \<longrightarrow> lawless x"
    and ignorance: "\<not> knowsWritten deed"
    and contempt: "\<forall>x. despisesKnownWritten x \<longrightarrow> knowsWritten x"
  shows "(lawless deed \<and> \<not> despisesKnownWritten deed) \<and> \<not> (\<forall>x. lawless x \<longrightarrow> knowsWritten x) \<and> \<not> (\<forall>x. lawless x \<longrightarrow> violates x written)"
proof -
 note scope = violation_of_natural_law_suffices_for_the_lawlessness_in_john_without_contempt_for_a_written_precept[where deed=deed and natural=natural and written=written and divineLaw=divineLaw and violates=violates and lawless=lawless, OF naturalRule breach unwritten criterion]
 show ?thesis using scope ignorance contempt by blast
qed

lemma total_abstinence_can_harm_the_body_without_the_abstinence_being_a_substance:
  fixes food abstention fault :: "'condition"
    and body soul :: "'patient"
    and substance :: "'condition \<Rightarrow> bool"
    and withdrawsFrom :: "'condition \<Rightarrow> 'condition \<Rightarrow> bool"
    and harms :: "'condition \<Rightarrow> 'patient \<Rightarrow> bool"
  assumes nourishment: "substance food"
    and lack: "\<not> substance abstention"
    and foodGone: "withdrawsFrom abstention food"
    and weakened: "harms abstention body"
    and soulCase: "\<not> substance fault \<and> harms fault soul"
  shows "(food \<noteq> abstention \<and> withdrawsFrom abstention food \<and> harms abstention body) \<and> (\<not> substance fault \<and> harms fault soul) \<and> \<not> (\<forall>x s. harms x s \<longrightarrow> substance x)"
  using assms by metis

lemma the_wounded_traveler_reading_distinguishes_the_loss_of_a_gift_from_the_injury_of_a_remaining_natural_power:
  fixes gift power :: "'good"
    and heldBefore heldAfter injured :: "'good \<Rightarrow> bool"
  assumes original: "heldBefore gift \<and> heldBefore power"
    and robbery: "\<not> heldAfter gift"
    and woundCase: "injured power"
    and remains: "heldAfter power"
  shows "(heldBefore gift \<and> \<not> heldAfter gift) \<and> (heldBefore power \<and> heldAfter power \<and> injured power) \<and> (\<exists>lost retained. heldBefore lost \<and> \<not> heldAfter lost \<and> heldAfter retained \<and> lost \<noteq> retained) \<and> \<not> (\<forall>g. injured g \<longrightarrow> \<not> heldAfter g)"
proof -
 have persistence: "(\<forall>g. heldBefore g \<longrightarrow> heldAfter g) \<longrightarrow> \<not> (\<not> (\<forall>g. heldBefore g \<longrightarrow> heldAfter g))" by blast
 have alive: "\<exists>g. heldAfter g" using remains by blast
 have damaged: "\<not> (\<forall>g. heldBefore g \<longrightarrow> heldAfter g)" using robbery original by blast
 note pair = corruption_that_harms_a_surviving_nature_distinguishes_a_lost_good_from_a_remaining_good[where heldBefore=heldBefore and heldAfter=heldAfter and harm="\<not> (\<forall>g. heldBefore g \<longrightarrow> heldAfter g)", OF damaged persistence alive]
 have lost: "\<exists>lost remaining. heldBefore lost \<and> \<not> heldAfter lost \<and> heldAfter remaining \<and> lost \<noteq> remaining" using pair by blast
 show ?thesis using lost original robbery woundCase remains by blast
qed

lemma the_loss_of_the_original_bodily_gift_need_not_mean_that_it_was_the_irrevocable_immortality_of_the_risen:
  fixes first fallen :: "'state"
    and nourished maintained canDie confirmed protectedFromSuffering :: "'state \<Rightarrow> bool"
  assumes food: "nourished first"
    and sustains: "\<forall>x. nourished x \<longrightarrow> maintained x"
    and possibleDeath: "canDie first"
    and irrevocable: "\<forall>x. confirmed x \<longrightarrow> \<not> canDie x"
    and before: "protectedFromSuffering first"
    and loss: "\<not> protectedFromSuffering fallen"
  shows "(maintained first \<and> \<not> confirmed first) \<and> (protectedFromSuffering first \<and> \<not> protectedFromSuffering fallen \<and> first \<noteq> fallen) \<and> \<not> (\<forall>x. protectedFromSuffering x \<longrightarrow> confirmed x)"
proof -
 note earlier = preserving_health_for_a_time_is_distinct_from_perfecting_it_irrevocably[where first=first and nourished=nourished and maintained=maintained and canDie=canDie and confirmed=confirmed, OF food sustains possibleDeath irrevocable]
 show ?thesis using earlier before loss by metis
qed

lemma the_privative_action_of_fault_and_the_deprivation_suffered_as_a_penalty_have_distinct_attributions:
  fixes fault penalty :: "'aspect"
    and good :: "'good"
    and creature god :: "'agent"
    and deprives sufferedLoss :: "'aspect \<Rightarrow> 'good \<Rightarrow> bool"
    and asFault asPenalty :: "'aspect \<Rightarrow> bool"
    and authored :: "'agent \<Rightarrow> 'aspect \<Rightarrow> bool"
  assumes doing: "deprives fault good"
    and undergoing: "sufferedLoss penalty good"
    and culpable: "asFault fault"
    and penal: "asPenalty penalty"
    and humanSource: "authored creature fault"
    and justice: "\<forall>x. asPenalty x \<longrightarrow> authored god x"
    and guilt: "\<forall>x. asFault x \<longrightarrow> \<not> authored god x"
  shows "(deprives fault good \<and> sufferedLoss penalty good \<and> fault \<noteq> penalty) \<and> (authored creature fault \<and> authored god penalty \<and> \<not> authored god fault) \<and> \<not> (\<forall>x y g. deprives x g \<longrightarrow> sufferedLoss y g \<longrightarrow> authored god y \<longrightarrow> authored god x)"
  using assms by metis

lemma a_good_nature_can_initiate_a_defective_choice_without_presupposing_a_prior_evil_creator_or_nature:
  fixes god angel :: "'being"
    and first later :: "'event"
    and createdBy :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and goodAtOrigin :: "'being \<Rightarrow> bool"
    and agent :: "'event \<Rightarrow> 'being"
    and causes prior :: "'event \<Rightarrow> 'event \<Rightarrow> bool"
    and bad :: "'event \<Rightarrow> bool"
  assumes creation: "createdBy god angel"
    and good: "goodAtOrigin angel"
    and choice: "agent first = angel"
    and fault: "bad first"
    and priority: "\<forall>x. causes x first \<longrightarrow> prior x first"
    and firstness: "\<forall>x. prior x first \<longrightarrow> \<not> bad x"
    and laterEffect: "causes first later"
  shows "(createdBy god (agent first) \<and> goodAtOrigin (agent first) \<and> bad first) \<and> (\<not> (\<exists>x. causes x first \<and> bad x)) \<and> causes first later \<and> first \<noteq> later"
proof -
 note noEarlier = the_first_fault_cannot_presuppose_a_prior_evil_cause[where first=first and causes=causes and prior=prior and evil=bad, OF priority firstness]
 show ?thesis using noEarlier creation good choice fault laterEffect by metis
qed

lemma evodiuss_appeal_to_the_judgment_of_sinning_angels_requires_voluntary_fault_without_condemning_upright_angels:
  fixes fallen upright :: "'person"
    and angel judgedForFault errs voluntary condemnedUnjustly :: "'person \<Rightarrow> bool"
  assumes objects: "angel fallen \<and> angel upright"
    and paul: "judgedForFault fallen"
    and uprightness: "\<not> errs upright"
    and liability: "\<forall>p. judgedForFault p \<longrightarrow> errs p"
    and involuntary: "\<forall>p. judgedForFault p \<longrightarrow> errs p \<longrightarrow> (\<not> voluntary p) \<longrightarrow> condemnedUnjustly p"
    and justice: "\<forall>p. \<not> condemnedUnjustly p"
  shows "(angel fallen \<and> errs fallen \<and> voluntary fallen) \<and> (angel upright \<and> \<not> judgedForFault upright) \<and> \<not> (\<forall>p. angel p \<longrightarrow> judgedForFault p)"
  using assms by metis

lemma augustines_comparison_with_a_wise_person_rules_out_attributing_the_fault_that_worsens_a_person_to_the_divine_will:
  fixes wise god :: "'agent"
    and introducesDecline willsDecline capableOfFault :: "'agent \<Rightarrow> bool"
    and atLeastAsFreeOfFault :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes wiseCharacter: "\<not> capableOfFault wise"
    and superior: "atLeastAsFreeOfFault god wise"
    and bound: "\<forall>x y. atLeastAsFreeOfFault x y \<longrightarrow> capableOfFault x \<longrightarrow> capableOfFault y"
    and culpableAuthor: "\<forall>x. introducesDecline x \<longrightarrow> capableOfFault x"
    and byWill: "\<forall>x. introducesDecline x \<longleftrightarrow> willsDecline x"
    and faultHasOwner: "\<exists>x. willsDecline x"
  shows "(\<not> introducesDecline wise \<and> \<not> introducesDecline god) \<and> (\<not> willsDecline god) \<and> (\<exists>x. x \<noteq> god \<and> willsDecline x)"
  using assms by metis

end
