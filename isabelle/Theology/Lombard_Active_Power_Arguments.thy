theory Lombard_Active_Power_Arguments
  imports Lombard_Election_And_Immutable_Knowledge_Arguments
begin

lemma bringing_about_a_bodily_action_does_not_require_having_its_organs:
  fixes god :: "'agent"
    and causesWalking walks hasOrgans :: "'agent \<Rightarrow> bool"
  assumes worksThrough: "causesWalking god"
    and embodiment: "\<forall>p. walks p \<longrightarrow> hasOrgans p"
    and incorporeal: "\<not> hasOrgans god"
  shows "causesWalking god \<and> \<not> walks god"
  using assms by metis

lemma a_saints_wishes_for_his_own_power_do_not_make_him_omnipotent:
  fixes salvation :: "'work"
    and wantsAbility desiresOutcome canBringAbout :: "'work \<Rightarrow> bool"
  assumes content: "\<forall>x. wantsAbility x \<longrightarrow> canBringAbout x"
    and intercession: "desiresOutcome salvation"
    and limit: "\<not> canBringAbout salvation"
  shows "(\<forall>x. wantsAbility x \<longrightarrow> canBringAbout x) \<and> \<not> (\<forall>x. desiresOutcome x \<longrightarrow> canBringAbout x)"
  using assms by metis

lemma conditional_justice_of_an_alternative_does_not_make_it_obligatory:
  fixes alternative :: "'work"
    and wouldBeJust owed performed :: "'work \<Rightarrow> bool"
  assumes fitting: "wouldBeJust alternative"
    and omitted: "\<not> performed alternative"
    and discharges: "\<forall>x. owed x \<longrightarrow> performed x"
  shows "wouldBeJust alternative \<and> \<not> owed alternative"
  using assms by metis

lemma an_alternative_work_can_be_foreknown_there_without_being_foreknown_as_actual:
  fixes actual other :: "'order"
    and foreknown performed :: "'order \<Rightarrow> bool"
  assumes absent: "\<not> performed actual"
    and possibleWork: "performed other"
    and factivity: "\<forall>w. foreknown w \<longrightarrow> performed w"
    and prevision: "\<forall>w. performed w \<longrightarrow> foreknown w"
  shows "(\<exists>w. performed w \<and> foreknown w) \<and> \<not> foreknown actual"
proof -
  have possible: "\<exists>w. \<not> performed w" using absent by blast
  have fore: "foreknown other" using prevision possibleWork by blast
  have prior: "performed other \<and> (\<exists>w. \<not> performed w \<and> \<not> foreknown w)"
    by (rule foreknowledge_is_infallible_in_each_circumstance[where actual=other and foreknown=foreknown and occurs=performed, OF factivity fore possible])
  show ?thesis
  proof (rule conjI)
    show "\<exists>w. performed w \<and> foreknown w" by (rule exI[where x=other], rule conjI[OF conjunct1[OF prior] fore])
    show "\<not> foreknown actual" using absent factivity by blast
  qed
qed

lemma enlarging_created_capacity_can_improve_the_created_effect:
  fixes actual enlarged :: "'condition"
    and good :: "'good"
    and canReceive :: "'condition \<Rightarrow> 'good \<Rightarrow> bool"
    and possible :: "'condition \<Rightarrow> bool"
  assumes limitation: "\<not> canReceive actual good"
    and greater: "canReceive enlarged good"
    and maker: "possible enlarged"
  shows "(\<exists>c. possible c \<and> canReceive c good) \<and> actual \<noteq> enlarged"
  using assms by metis

lemma the_same_resurrection_under_different_tenses_has_one_object_of_power:
  fixes futureWords pastWords :: "'expression"
    and resurrection :: "'event"
    and designates :: "'expression \<Rightarrow> 'event"
    and power :: "'event \<Rightarrow> 'power"
  assumes first: "designates futureWords = resurrection"
    and later: "designates pastWords = resurrection"
    and words: "futureWords \<noteq> pastWords"
  shows "futureWords \<noteq> pastWords \<and> power (designates futureWords) = power (designates pastWords)"
proof -
  have terms: "futureWords \<noteq> pastWords \<and> designates futureWords = designates pastWords"
    by (rule earlier_and_later_tense_descriptions_can_designate_the_same_known_event[where futureWords=futureWords and pastWords=pastWords and event=resurrection and designates=designates, OF first later words])
  show ?thesis using terms by simp
qed

lemma acting_by_ones_own_natural_power_does_not_require_having_that_power_from_oneself:
  fixes son :: "'person"
    and actsByOwnPower receivedPower powerFromSelf :: "'person \<Rightarrow> bool"
  assumes exercise: "actsByOwnPower son"
    and origin: "receivedPower son"
    and distinction: "\<forall>p. powerFromSelf p \<longrightarrow> \<not> receivedPower p"
  shows "\<not> (\<forall>p. actsByOwnPower p \<longrightarrow> powerFromSelf p)"
  using assms by metis

lemma the_most_fitting_means_of_healing_need_not_be_the_only_possible_means:
  fixes incarnation alternative :: "'means"
    and possible moreFittingThanChosen :: "'means \<Rightarrow> bool"
  assumes other: "alternative \<noteq> incarnation"
    and available: "possible alternative"
    and optimal: "\<forall>m. possible m \<longrightarrow> \<not> moreFittingThanChosen m"
  shows "(\<exists>m. possible m \<and> m \<noteq> incarnation) \<and> \<not> (\<exists>m. possible m \<and> moreFittingThanChosen m)"
  using assms by metis

lemma creating_in_stages_does_not_exclude_the_power_to_create_simultaneously:
  fixes simultaneous successive :: "'order"
    and canCreate chosen :: "'order \<Rightarrow> bool"
  assumes ability: "canCreate simultaneous"
    and history: "chosen successive"
    and different: "simultaneous \<noteq> successive"
    and oneHistory: "\<forall>x y. chosen x \<longrightarrow> chosen y \<longrightarrow> x = y"
  shows "\<not> chosen simultaneous \<and> \<not> (\<forall>x. canCreate x \<longrightarrow> chosen x)"
  using assms by metis

lemma unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work:
  fixes willed performed possible :: "'work \<Rightarrow> bool"
  assumes efficacy: "\<forall>w. willed w \<longrightarrow> performed w"
    and actuality: "\<forall>w. performed w \<longrightarrow> possible w"
  shows "(\<forall>w. willed w \<longrightarrow> possible w) \<and> \<not> (\<exists>w. willed w \<and> \<not> possible w)"
  using assms by metis

lemma the_necessitarians_restriction_follows_only_if_ability_and_obligation_are_linked_in_their_direction:
  fixes possible owed performed :: "'work \<Rightarrow> bool"
  assumes restriction: "\<forall>w. possible w \<longrightarrow> owed w"
    and discharge: "\<forall>w. owed w \<longrightarrow> performed w"
  shows "(\<forall>w. possible w \<longrightarrow> performed w) \<and> (\<forall>w. \<not> performed w \<longrightarrow> \<not> possible w)"
  using assms by metis

lemma the_address_to_lot_exhibits_a_qualified_cannot_compatible_with_ability_in_power:
  fixes actionBeforeArrival :: "'work"
    and withinPower justlyWilled permittedUnderResolution :: "'work \<Rightarrow> bool"
  assumes power: "withinPower actionBeforeArrival"
    and withheld: "\<not> justlyWilled actionBeforeArrival"
    and restriction: "\<forall>w. permittedUnderResolution w \<longrightarrow> justlyWilled w"
  shows "\<not> permittedUnderResolution actionBeforeArrival \<and> \<not> (\<forall>w. \<not> permittedUnderResolution w \<longrightarrow> \<not> withinPower w)"
  using assms by metis

lemma one_enduring_rational_ground_can_admit_two_different_dispositions_of_the_same_work:
  fixes actual alternative :: "'order"
    and work :: "'work"
    and ground :: "'order \<Rightarrow> 'ground"
    and performed :: "'order \<Rightarrow> 'work \<Rightarrow> bool"
  assumes sameReason: "ground actual = ground alternative"
    and present: "performed actual work"
    and otherwise: "\<not> performed alternative work"
  shows "actual \<noteq> alternative \<and> \<not> (\<forall>a b. ground a = ground b \<longrightarrow> (\<forall>w. performed a w \<longleftrightarrow> performed b w))"
  using assms by metis

lemma willing_the_power_for_a_work_and_willing_the_work_differ_on_the_qualified_reading_of_augustine:
  fixes unperformed :: "'work"
    and canDo willsToBeAble willsToDo :: "'work \<Rightarrow> bool"
  assumes ability: "canDo unperformed"
    and scope: "\<forall>w. canDo w \<longrightarrow> willsToBeAble w"
    and notChosen: "\<not> willsToDo unperformed"
  shows "willsToBeAble unperformed \<and> \<not> (\<forall>w. willsToBeAble w \<longrightarrow> willsToDo w)"
  using assms by metis

lemma the_works_willed_form_a_proper_part_of_the_works_within_power_under_lombards_unperformed_alternative:
  fixes alternative :: "'work"
    and willed performed possible :: "'work \<Rightarrow> bool"
  assumes efficacy: "\<forall>w. willed w \<longrightarrow> performed w"
    and actuality: "\<forall>w. performed w \<longrightarrow> possible w"
    and inPower: "possible alternative"
    and notWilled: "\<not> willed alternative"
  shows "(\<forall>w. willed w \<longrightarrow> possible w) \<and> \<not> (\<forall>w. possible w \<longrightarrow> willed w)"
proof (intro conjI)
  note earlier = unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work[where willed=willed and performed=performed and possible=possible, OF efficacy actuality]
  then show "\<forall>w. willed w \<longrightarrow> possible w" by blast
  show "\<not> (\<forall>w. possible w \<longrightarrow> willed w)" using inPower notWilled by blast
qed

lemma matthews_legions_supply_an_unexercised_ability_for_both_the_request_and_the_response:
  fixes son father :: "'person"
    and request provision :: "'work"
    and canDo did :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
  assumes petition: "canDo son request"
    and noRequest: "\<not> did son request"
    and response: "canDo father provision"
    and noProvision: "\<not> did father provision"
  shows "(\<exists>w. canDo son w \<and> \<not> did son w) \<and> (\<exists>w. canDo father w \<and> \<not> did father w)"
  using assms by metis

lemma a_different_eternal_willing_in_an_alternative_order_need_not_be_a_new_willing_within_that_order:
  fixes actual alternative :: "'order"
    and chosen :: "'order \<Rightarrow> 'time \<Rightarrow> bool"
  assumes omitted: "\<forall>t. \<not> chosen actual t"
    and eternallyWilled: "\<forall>t. chosen alternative t"
  shows "(\<forall>t. chosen alternative t \<and> \<not> chosen actual t) \<and> \<not> (\<exists>before after. \<not> chosen alternative before \<and> chosen alternative after)"
  using assms by metis

lemma the_divine_power_can_be_intrinsic_with_respect_to_a_work_effected_through_a_creature:
  fixes god maker :: "'agent"
    and house :: "'work"
    and executes hasPowerOfSelf :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
    and worksThrough :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'work \<Rightarrow> bool"
  assumes construction: "executes maker house"
    and mediation: "worksThrough god maker house"
    and source: "hasPowerOfSelf god house"
    and received: "\<not> hasPowerOfSelf maker house"
  shows "(executes maker house \<and> \<not> hasPowerOfSelf maker house) \<and> (worksThrough god maker house \<and> hasPowerOfSelf god house) \<and> god \<noteq> maker"
  using assms by metis

lemma neither_absolute_perfection_nor_a_merely_present_capacity_establishes_an_unsurpassable_created_good:
  fixes actual enlarged :: "'condition"
    and furtherGood :: "'good"
    and receives :: "'condition \<Rightarrow> 'good \<Rightarrow> bool"
    and possible :: "'condition \<Rightarrow> bool"
    and unsurpassable complete :: "bool"
  assumes alternatives: "unsurpassable \<longrightarrow> complete \<or> (\<forall>c. possible c \<longrightarrow> \<not> receives c furtherGood)"
    and creatorAlone: "\<not> complete"
    and present: "\<not> receives actual furtherGood"
    and enlargement: "receives enlarged furtherGood"
    and power: "possible enlarged"
  shows "\<not> unsurpassable \<and> actual \<noteq> enlarged"
proof -
 have extension: "(\<exists>c. possible c \<and> receives c furtherGood) \<and> actual \<noteq> enlarged"
  by (rule enlarging_created_capacity_can_improve_the_created_effect[where actual=actual and enlarged=enlarged and good=furtherGood and canReceive=receives and possible=possible, OF present enlargement power])
 show ?thesis using extension alternatives creatorAlone by blast
qed

lemma a_capacity_for_a_fault_entails_the_ability_to_fail_in_acting_and_so_is_incompatible_with_omnipotence:
  fixes god :: "'agent"
    and omnipotent :: "'agent \<Rightarrow> bool"
    and available sins fails :: "'agent \<Rightarrow> 'course \<Rightarrow> bool"
  assumes divine: "omnipotent god"
    and fault: "\<forall>a h. sins a h \<longrightarrow> fails a h"
    and perfection: "\<forall>a h. omnipotent a \<longrightarrow> available a h \<longrightarrow> \<not> fails a h"
  shows "(\<forall>a. (\<exists>h. available a h \<and> sins a h) \<longrightarrow> \<not> omnipotent a) \<and> \<not> (\<exists>h. available god h \<and> sins god h)"
  using assms by blast

lemma the_divine_words_truth_excludes_intentional_falsehood_even_when_a_human_speaker_can_utter_it:
  fixes claim :: "'content"
    and wordAffirms humanAffirms humanKnowsFalse trueContent :: "'content \<Rightarrow> bool"
  assumes falseClaim: "\<not> trueContent claim"
    and humanSpeech: "humanAffirms claim"
    and deliberate: "humanKnowsFalse claim"
    and verity: "\<forall>x. wordAffirms x \<longrightarrow> trueContent x"
  shows "(\<not> wordAffirms claim \<and> humanAffirms claim \<and> humanKnowsFalse claim) \<and> \<not> (\<forall>x. humanAffirms x \<longrightarrow> wordAffirms x) \<and> (\<forall>x. wordAffirms x \<longrightarrow> \<not> (\<not> trueContent x))"
  using assms by blast

lemma an_opposing_creatures_will_cannot_defeat_a_divine_effect_which_the_psalm_affirms_is_accomplished:
  fixes opposes prevents :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and wills accomplished possible :: "'work \<Rightarrow> bool"
    and person :: "'person"
    and work :: "'work"
  assumes resolve: "wills work"
    and resistance: "opposes person work"
    and psalm: "\<forall>w. wills w \<longrightarrow> accomplished w"
    and actuality: "\<forall>w. accomplished w \<longrightarrow> possible w"
    and prevention: "\<forall>a w. prevents a w \<longrightarrow> \<not> accomplished w"
  shows "(\<forall>w. wills w \<longrightarrow> possible w) \<and> (opposes person work \<and> accomplished work \<and> \<not> prevents person work) \<and> \<not> (\<forall>a w. opposes a w \<longrightarrow> prevents a w)"
proof -
 have scope: "(\<forall>w. wills w \<longrightarrow> possible w) \<and> \<not> (\<exists>w. wills w \<and> \<not> possible w)"
   by (rule unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work[OF psalm actuality])
 show ?thesis using scope resolve resistance psalm prevention by blast
qed

lemma a_possible_unchosen_order_and_an_impossible_fault_give_different_senses_of_not_willed:
  fixes simultaneous successive fault :: "'work"
    and possible chosen isFault :: "'work \<Rightarrow> bool"
  assumes simultaneity: "possible simultaneous"
    and history: "chosen successive"
    and different: "simultaneous \<noteq> successive"
    and oneOrder: "\<forall>x y. chosen x \<longrightarrow> chosen y \<longrightarrow> x = y"
    and evil: "isFault fault"
    and perfection: "\<forall>w. isFault w \<longrightarrow> \<not> possible w"
    and efficacy: "\<forall>w. chosen w \<longrightarrow> possible w"
  shows "(\<not> chosen simultaneous \<and> possible simultaneous) \<and> (\<not> chosen fault \<and> \<not> possible fault) \<and> simultaneous \<noteq> fault \<and> \<not> (\<forall>w. \<not> chosen w \<longrightarrow> \<not> possible w)"
proof -
 have earlier: "\<not> chosen simultaneous \<and> \<not> (\<forall>x. possible x \<longrightarrow> chosen x)"
   by (rule creating_in_stages_does_not_exclude_the_power_to_create_simultaneously[where simultaneous=simultaneous and successive=successive and canCreate=possible and chosen=chosen, OF simultaneity history different oneOrder])
 show ?thesis using earlier evil perfection efficacy simultaneity by metis
qed

lemma the_will_to_possess_power_can_extend_beyond_the_will_that_the_corresponding_work_occur:
  fixes alternative :: "'work"
    and wantsPower wantsOccurrence occurs canDo :: "'work \<Rightarrow> bool"
  assumes ability: "canDo alternative"
    and unperformed: "\<not> occurs alternative"
    and endorsement: "\<forall>x. canDo x \<longrightarrow> wantsPower x"
    and efficacy: "\<forall>x. wantsOccurrence x \<longrightarrow> occurs x"
    and actuality: "\<forall>x. occurs x \<longrightarrow> canDo x"
  shows "(\<forall>x. wantsOccurrence x \<longrightarrow> wantsPower x) \<and> (wantsPower alternative \<and> \<not> wantsOccurrence alternative) \<and> \<not> (\<forall>x. wantsPower x \<longrightarrow> wantsOccurrence x)"
proof -
 have possible: "(\<forall>w. wantsOccurrence w \<longrightarrow> canDo w) \<and> \<not> (\<exists>w. wantsOccurrence w \<and> \<not> canDo w)"
   by (rule unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work[OF efficacy actuality])
 show ?thesis using possible endorsement ability unperformed efficacy by blast
qed

lemma an_ability_to_prevent_a_permitted_wrong_distinguishes_permission_from_defeat_by_the_wrongdoer:
  fixes wrong :: "'work"
    and wronglyDone permitted permissionJust ableToPrevent externallyForced :: "'work \<Rightarrow> bool"
  assumes wrongdoing: "wronglyDone wrong"
    and permission: "permitted wrong"
    and justice: "\<forall>x. permitted x \<longrightarrow> permissionJust x"
    and power: "\<forall>x. permitted x \<longrightarrow> ableToPrevent x"
    and constraint: "\<forall>x. externallyForced x \<longrightarrow> \<not> ableToPrevent x"
  shows "(wronglyDone wrong \<and> permissionJust wrong \<and> ableToPrevent wrong) \<and> \<not> externallyForced wrong \<and> \<not> (\<forall>x. wronglyDone x \<and> permitted x \<longrightarrow> externallyForced x)"
  using assms by blast

lemma the_true_son_named_by_scripture_cannot_be_only_called_son_by_a_decree_that_leaves_his_origin_absent:
  fixes son :: "'person"
    and witness trueSon fromFather :: "'person \<Rightarrow> bool"
  assumes named: "witness son"
    and truth: "\<forall>p. witness p \<longrightarrow> trueSon p"
    and generation: "\<forall>p. trueSon p \<longrightarrow> fromFather p"
  shows "(trueSon son \<and> fromFather son) \<and> \<not> (\<exists>p. witness p \<and> \<not> fromFather p)"
using assms by blast

lemma the_later_appearance_of_a_nobler_creature_suppresses_an_inference_from_priority_to_being_unmade:
  fixes together succession :: "'order"
    and first later :: "'being"
    and canDo chosen :: "'order \<Rightarrow> bool"
    and prior nobler :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and made :: "'being \<Rightarrow> bool"
  assumes power: "canDo together"
    and history: "chosen succession"
    and alternatives: "together \<noteq> succession"
    and one: "\<forall>x y. chosen x \<longrightarrow> chosen y \<longrightarrow> x = y"
    and order: "prior first later"
    and dignity: "nobler later first"
    and created: "made first"
  shows "(canDo together \<and> \<not> chosen together) \<and> (prior first later \<and> nobler later first \<and> made first) \<and> \<not> (\<forall>x y. prior x y \<longrightarrow> \<not> made x)"
proof -
  note p = creating_in_stages_does_not_exclude_the_power_to_create_simultaneously[where simultaneous=together and successive=succession and canCreate=canDo and chosen=chosen, OF power history alternatives one]
  show ?thesis using p power order dignity created by blast
qed

lemma giving_and_sustaining_a_creatures_bodily_activity_does_not_make_its_incorporeal_cause_the_bodily_subject:
  fixes god :: "'agent"
    and walk speak :: "'act"
    and gives sustains causes performs hasOrgan :: "'agent \<Rightarrow> 'act \<Rightarrow> bool"
  assumes initial: "gives god walk \<and> gives god speak"
    and actual: "sustains god walk \<and> sustains god speak"
    and causal: "\<forall>p x. gives p x \<longrightarrow> sustains p x \<longrightarrow> causes p x"
    and bodily: "\<forall>p x. performs p x \<longrightarrow> hasOrgan p x"
    and incorporeal: "\<forall>x. \<not> hasOrgan god x"
  shows "(causes god walk \<and> \<not> performs god walk) \<and> (causes god speak \<and> \<not> performs god speak) \<and> \<not> (\<forall>x. causes god x \<longrightarrow> performs god x)"
proof -
  have walkCause: "causes god walk" using initial actual causal by blast
  have p: "causes god walk \<and> \<not> performs god walk"
    apply (rule bringing_about_a_bodily_action_does_not_require_having_its_organs[where god=god and causesWalking="\<lambda>p. causes p walk" and walks="\<lambda>p. performs p walk" and hasOrgans="\<lambda>p. hasOrgan p walk"])
    using walkCause bodily incorporeal by blast+
  show ?thesis using p initial actual causal bodily incorporeal by blast
qed

lemma the_possibility_of_a_defeat_or_an_unwanted_change_would_conflict_with_the_invulnerability_described_in_augustines_creed_sermon:
  fixes possible defeated unwillingChange secure :: "'course \<Rightarrow> bool"
  assumes power: "\<forall>k. possible k \<longrightarrow> secure k"
    and loss: "\<forall>k. defeated k \<longrightarrow> \<not> secure k"
    and change: "\<forall>k. unwillingChange k \<longrightarrow> \<not> secure k"
  shows "(\<forall>k. possible k \<longrightarrow> \<not> defeated k \<and> \<not> unwillingChange k) \<and> \<not> (\<exists>k. possible k \<and> (defeated k \<or> unwillingChange k))"
using assms by blast

lemma success_in_every_intended_work_and_immunity_to_corruption_exclude_two_distinct_kinds_of_vulnerability:
  fixes god :: "'agent"
    and wills accomplished :: "'work \<Rightarrow> bool"
    and blocks :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
    and corrupts :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and vulnerable :: "'agent \<Rightarrow> bool"
  assumes effective: "\<forall>x. wills x \<longrightarrow> accomplished x"
    and barrier: "\<forall>p x. blocks p x \<longrightarrow> \<not> accomplished x"
    and injury: "\<forall>p q. corrupts p q \<longrightarrow> vulnerable q"
    and immune: "\<not> vulnerable god"
  shows "(\<forall>p x. wills x \<longrightarrow> \<not> blocks p x) \<and> (\<forall>p. \<not> corrupts p god) \<and> \<not> (\<exists>p x. wills x \<and> (blocks p x \<or> corrupts p god))"
using assms by blast

lemma the_human_divergence_between_willing_and_ability_in_augustines_discussion_of_faith_does_not_transfer_to_a_divine_decree:
  fixes one other :: "'work"
    and humanWill humanPower divineWill accomplished canDo :: "'work \<Rightarrow> bool"
  assumes lacks: "humanWill one \<and> \<not> humanPower one"
    and spares: "humanPower other \<and> \<not> humanWill other"
    and effective: "\<forall>x. divineWill x \<longrightarrow> accomplished x"
    and actuality: "\<forall>x. accomplished x \<longrightarrow> canDo x"
  shows "(\<not> (\<forall>x. humanWill x \<longrightarrow> humanPower x) \<and> \<not> (\<forall>x. humanPower x \<longrightarrow> humanWill x)) \<and> (\<forall>x. divineWill x \<longrightarrow> canDo x) \<and> \<not> (\<exists>x. divineWill x \<and> \<not> canDo x)"
proof -
  note p = unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work[where willed=divineWill and performed=accomplished and possible=canDo, OF effective actuality]
  show ?thesis using p lacks spares by blast
qed

lemma the_latin_creed_sermons_inability_to_deny_oneself_does_not_supply_a_counterinstance_to_the_psalms_claim_about_willed_works:
  fixes selfDenial :: "'work"
    and wills accomplished canDo :: "'work \<Rightarrow> bool"
  assumes psalm: "\<forall>x. wills x \<longrightarrow> accomplished x"
    and actuality: "\<forall>x. accomplished x \<longrightarrow> canDo x"
    and fidelity: "\<not> canDo selfDenial"
  shows "(\<forall>x. wills x \<longrightarrow> canDo x) \<and> \<not> wills selfDenial \<and> \<not> accomplished selfDenial \<and> \<not> (\<forall>x. canDo x)"
proof -
  note p = unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work[where willed=wills and performed=accomplished and possible=canDo, OF psalm actuality]
  show ?thesis using p actuality fidelity by blast
qed

lemma the_blessed_can_do_all_they_propose_to_do_themselves_while_desiring_anothers_salvation_beyond_their_power:
  fixes salvation :: "'work"
    and wantsPower intendsSelf desiresResult accomplished canDo :: "'work \<Rightarrow> bool"
  assumes content: "\<forall>x. wantsPower x \<longrightarrow> canDo x"
    and conduct: "\<forall>x. intendsSelf x \<longrightarrow> accomplished x"
    and actuality: "\<forall>x. accomplished x \<longrightarrow> canDo x"
    and hope: "desiresResult salvation"
    and limit: "\<not> canDo salvation"
  shows "(\<forall>x. intendsSelf x \<longrightarrow> canDo x) \<and> (desiresResult salvation \<and> \<not> wantsPower salvation \<and> \<not> intendsSelf salvation) \<and> \<not> (\<forall>x. desiresResult x \<longrightarrow> canDo x)"
proof -
  note p = a_saints_wishes_for_his_own_power_do_not_make_him_omnipotent[where salvation=salvation and wantsAbility=wantsPower and desiresOutcome=desiresResult and canBringAbout=canDo, OF content hope limit]
  show ?thesis using p content hope limit conduct actuality by blast
qed

lemma the_sons_received_power_and_the_creatures_received_power_differ_as_to_identity_with_the_fathers_natural_power:
  fixes father son spirit angel :: "'person"
    and faculty :: "'person \<Rightarrow> 'power"
    and own received underived :: "'person \<Rightarrow> bool"
  assumes origin: "received son \<and> received spirit \<and> received angel"
    and acts: "own son \<and> own spirit"
    and distinct: "\<forall>p. underived p \<longrightarrow> \<not> received p"
    and unity: "faculty son = faculty father \<and> faculty spirit = faculty father"
    and created: "faculty angel \<noteq> faculty father"
  shows "(faculty son = faculty spirit \<and> faculty son \<noteq> faculty angel) \<and> (received angel \<and> own spirit) \<and> \<not> (\<forall>p. received p \<longrightarrow> faculty p \<noteq> faculty father) \<and> \<not> (\<forall>p. own p \<longrightarrow> underived p) \<and> \<not> underived spirit"
proof -
  note p = acting_by_ones_own_natural_power_does_not_require_having_that_power_from_oneself[where son=son and actsByOwnPower=own and receivedPower=received and powerFromSelf=underived, OF _ _ distinct]
  show ?thesis using p origin acts unity created distinct by metis
qed

lemma a_just_omission_entails_an_inability_to_do_the_work_only_under_the_opponents_further_exclusion_of_permitted_alternatives:
  fixes alternative :: "'work"
    and omitted lawfulToOmit mustOmit canDo :: "'work \<Rightarrow> bool"
  assumes caseOmitted: "omitted alternative"
    and lawful: "lawfulToOmit alternative"
    and openWork: "canDo alternative"
    and exclusion: "\<forall>x. mustOmit x \<longrightarrow> \<not> canDo x"
  shows "\<not> mustOmit alternative \<and> \<not> (\<forall>x. omitted x \<longrightarrow> lawfulToOmit x \<longrightarrow> mustOmit x) \<and> ((\<forall>x. omitted x \<longrightarrow> mustOmit x) \<longrightarrow> (\<forall>x. omitted x \<longrightarrow> \<not> canDo x))"
using assms by blast

lemma augustines_human_case_of_forfeiting_justice_and_the_address_to_lot_both_exclude_a_collapse_into_absolute_incapacity:
  fixes early :: "'work"
    and humanCase :: "'course"
    and attempt keepsJustice :: "'course \<Rightarrow> bool"
    and withinPower justlyWilled underResolution :: "'work \<Rightarrow> bool"
  assumes fall: "attempt humanCase"
    and incompatible: "\<forall>k. attempt k \<longrightarrow> \<not> keepsJustice k"
    and power: "withinPower early"
    and withheld: "\<not> justlyWilled early"
    and resolution: "\<forall>x. underResolution x \<longrightarrow> justlyWilled x"
  shows "(\<not> keepsJustice humanCase \<and> \<not> (\<exists>k. attempt k \<and> keepsJustice k)) \<and> (\<not> underResolution early \<and> \<not> (\<forall>x. \<not> underResolution x \<longrightarrow> \<not> withinPower x))"
proof -
  note p = the_address_to_lot_exhibits_a_qualified_cannot_compatible_with_ability_in_power[where actionBeforeArrival=early and withinPower=withinPower and justlyWilled=justlyWilled and permittedUnderResolution=underResolution, OF power withheld resolution]
  show ?thesis using p fall incompatible by blast
qed

lemma a_debt_by_promise_can_bind_the_promised_work_without_binding_every_other_fitting_work:
  fixes pledge alternative :: "'work"
    and promised owed performed fitting :: "'work \<Rightarrow> bool"
  assumes word: "promised pledge"
    and binding: "\<forall>x. promised x \<longrightarrow> owed x"
    and faithful: "\<forall>x. owed x \<longrightarrow> performed x"
    and good: "fitting alternative"
    and omitted: "\<not> performed alternative"
  shows "(owed pledge \<and> performed pledge) \<and> (fitting alternative \<and> \<not> owed alternative \<and> \<not> promised alternative) \<and> \<not> (\<forall>x. fitting x \<longrightarrow> owed x)"
proof -
  note p = conditional_justice_of_an_alternative_does_not_make_it_obligatory[where alternative=alternative and wouldBeJust=fitting and owed=owed and performed=performed, OF good omitted faithful]
  show ?thesis using p binding word faithful by blast
qed

lemma the_masters_reply_to_the_second_reasoning_about_omissions_rejects_the_unique_rational_disposition_of_each_work:
  fixes now other :: "'order"
    and item :: "'work"
    and ground :: "'order \<Rightarrow> 'ground"
    and doesWork reasonToAct reasonToOmit :: "'order \<Rightarrow> 'work \<Rightarrow> bool"
  assumes unchanged: "ground now = ground other"
    and present: "doesWork now item"
    and absent: "\<not> doesWork other item"
    and positive: "\<forall>k x. doesWork k x \<longrightarrow> reasonToAct k x"
    and negative: "\<forall>k x. \<not> doesWork k x \<longrightarrow> reasonToOmit k x"
  shows "(reasonToAct now item \<and> reasonToOmit other item) \<and> now \<noteq> other \<and> \<not> (\<forall>m n. ground m = ground n \<longrightarrow> (\<forall>x. doesWork m x \<longleftrightarrow> doesWork n x))"
proof -
  note p = one_enduring_rational_ground_can_admit_two_different_dispositions_of_the_same_work[where actual=now and alternative=other and work=item and ground=ground and performed=doesWork, OF unchanged present absent]
  show ?thesis using p positive negative present absent by blast
qed

lemma augustines_inability_to_will_self_denial_and_the_masters_capacity_for_an_unwilled_good_have_different_objects:
  fixes good denial :: "'work"
    and canDo wantsCapacity wantsAct :: "'work \<Rightarrow> bool"
  assumes openWork: "canDo good"
    and endorses: "\<forall>x. canDo x \<longrightarrow> wantsCapacity x"
    and notChosen: "\<not> wantsAct good"
    and truth: "\<not> canDo denial"
    and efficacy: "\<forall>x. wantsAct x \<longrightarrow> canDo x"
  shows "(wantsCapacity good \<and> \<not> wantsAct good) \<and> (\<not> wantsAct denial \<and> good \<noteq> denial) \<and> \<not> (\<forall>x. wantsCapacity x \<longrightarrow> wantsAct x)"
proof -
  note p = willing_the_power_for_a_work_and_willing_the_work_differ_on_the_qualified_reading_of_augustine[where unperformed=good and canDo=canDo and willsToBeAble=wantsCapacity and willsToDo=wantsAct, OF openWork endorses notChosen]
  show ?thesis using p notChosen truth efficacy openWork by metis
qed

lemma the_three_ways_of_being_corrupted_considered_in_the_confessions_fail_for_distinct_reasons:
  fixes corruption voluntary compelled unforeseen good overcome :: "bool"
  assumes routes: "corruption \<longrightarrow> voluntary \<or> compelled \<or> unforeseen"
    and choice: "voluntary \<longrightarrow> good"
    and force: "compelled \<longrightarrow> overcome"
    and loss: "\<not> good"
    and power: "\<not> overcome"
    and knowledge: "\<not> unforeseen"
  shows "\<not> corruption \<and> \<not> voluntary \<and> \<not> compelled"
using assms by blast

lemma abelards_conditional_on_the_efficacy_of_prayer_needs_a_possible_petition_to_yield_the_masters_two_unexercised_abilities:
  fixes son father :: "'person"
    and request provision :: "'work"
    and actual available :: "'course"
    and happens :: "'course \<Rightarrow> 'person \<Rightarrow> 'work \<Rightarrow> bool"
  assumes answer: "\<forall>k. happens k son request \<longrightarrow> happens k father provision"
    and canAsk: "happens available son request"
    and noAsk: "\<not> happens actual son request"
    and noAid: "\<not> happens actual father provision"
  shows "((\<exists>x. (\<exists>k. happens k son x) \<and> \<not> happens actual son x) \<and> (\<exists>x. (\<exists>k. happens k father x) \<and> \<not> happens actual father x)) \<and> ((\<forall>k. k = actual \<longrightarrow> happens k son request \<longrightarrow> happens k father provision) \<and> \<not> (\<exists>k. k = actual \<and> happens k son request) \<and> \<not> (\<exists>k. k = actual \<and> happens k father provision))"
proof -
  have ask: "\<exists>k. happens k son request" using canAsk by blast
  have reply: "\<exists>k. happens k father provision" using answer canAsk by blast
  note p = matthews_legions_supply_an_unexercised_ability_for_both_the_request_and_the_response[where son=son and father=father and request=request and provision=provision and canDo="\<lambda>person work. \<exists>k. happens k person work" and did="happens actual", OF ask noAsk reply noAid]
  show ?thesis using p answer noAsk noAid by blast
qed

lemma the_legions_and_the_camel_counter_the_claim_that_every_divine_possibility_needs_an_accomplished_example:
  fixes legions camel :: "'work"
    and possible performed :: "'work \<Rightarrow> bool"
    and instanceOf :: "'occurrence \<Rightarrow> 'work \<Rightarrow> bool"
  assumes alternatives: "possible legions \<and> possible camel"
    and unperformed: "\<not> performed legions \<and> \<not> performed camel"
    and attestation: "\<forall>record x. instanceOf record x \<longrightarrow> performed x"
  shows "(\<not> (\<exists>record. instanceOf record legions) \<and> \<not> (\<exists>record. instanceOf record camel)) \<and> \<not> (\<forall>x. possible x \<longrightarrow> (\<exists>record. instanceOf record x) \<and> (\<exists>x. possible x \<and> \<not> performed x))"
using assms by blast

lemma the_two_persons_of_the_verb_in_the_enchiridion_put_different_conditions_on_the_same_possible_salvation:
  fixes first second :: "'case"
    and divineWill humanWill possibleSalvation :: "'case \<Rightarrow> bool"
  assumes one: "divineWill first \<and> \<not> humanWill first \<and> \<not> possibleSalvation first"
    and other: "humanWill second \<and> \<not> divineWill second \<and> \<not> possibleSalvation second"
  shows "((humanWill first \<longrightarrow> possibleSalvation first) \<and> \<not> (divineWill first \<longrightarrow> possibleSalvation first)) \<and> ((divineWill second \<longrightarrow> possibleSalvation second) \<and> \<not> (humanWill second \<longrightarrow> possibleSalvation second))"
using assms by blast

lemma the_explicit_contrast_of_body_and_mind_in_the_masters_example_preserves_the_inference_to_an_unperformed_work:
  fixes lazarus judas :: "'person"
    and body mind :: "'mode"
    and canRaise raised :: "'person \<Rightarrow> 'mode \<Rightarrow> bool"
  assumes fact: "raised lazarus body"
    and actuality: "\<forall>p m. raised p m \<longrightarrow> canRaise p m"
    and power: "canRaise judas mind"
    and absence: "\<not> raised judas mind"
    and respects: "body \<noteq> mind"
  shows "(raised lazarus body \<and> canRaise lazarus body) \<and> (\<exists>m. canRaise judas m \<and> \<not> raised judas m) \<and> \<not> (\<forall>m. canRaise judas m \<longrightarrow> raised judas m) \<and> body \<noteq> mind"
proof -
  note p = possible_restoration_of_judas_exceeds_actual_works[where restoreJudas=mind and canDo="canRaise judas" and performed="raised judas", OF power absence]
  show ?thesis using p fact actuality respects by blast
qed

lemma the_counterfactual_repentance_of_tyre_and_sidon_and_the_unbelief_of_the_witnesses_refute_a_uniform_response_to_miracles:
  fixes actual other :: "'order"
    and galilean phoenician :: "'audience"
    and signs repent :: "'order \<Rightarrow> 'audience \<Rightarrow> bool"
  assumes witness: "signs actual galilean"
    and hardened: "\<not> repent actual galilean"
    and hypothesis: "signs other phoenician"
    and prediction: "\<forall>k. signs k phoenician \<longrightarrow> repent k phoenician"
    and withheld: "\<not> signs actual phoenician"
  shows "(repent other phoenician \<and> actual \<noteq> other) \<and> \<not> (\<forall>k a. signs k a \<longrightarrow> repent k a) \<and> \<not> (\<forall>k a. signs k a \<longrightarrow> \<not> repent k a)"
using assms by blast

lemma a_work_which_never_occurs_can_be_fitting_if_done_without_being_a_good_deed_in_actual_history:
  fixes actual other :: "'order"
    and occasion :: "'time"
    and occurs justAct :: "'order \<Rightarrow> 'time \<Rightarrow> bool"
  assumes omitted: "\<forall>t. \<not> occurs actual t"
    and realized: "occurs other occasion"
    and fitting: "\<forall>k t. occurs k t \<longrightarrow> justAct k t"
    and instanceReq: "\<forall>k t. justAct k t \<longrightarrow> occurs k t"
  shows "(\<not> (\<exists>t. justAct actual t) \<and> justAct other occasion) \<and> actual \<noteq> other"
using assms by blast

lemma the_possible_justification_of_all_can_differ_from_actual_history_without_a_new_divine_decision_at_a_later_time:
  fixes actual other :: "'order"
    and one :: "'person"
    and justified :: "'order \<Rightarrow> 'person \<Rightarrow> bool"
    and decree :: "'order \<Rightarrow> 'time \<Rightarrow> bool"
  assumes counter: "\<not> justified actual one"
    and universal: "\<forall>p. justified other p"
    and now: "\<forall>t. \<not> decree actual t"
    and eternal: "\<forall>t. decree other t"
  shows "(actual \<noteq> other \<and> \<not> (\<forall>p. justified actual p)) \<and> (\<forall>t. decree other t \<and> \<not> decree actual t) \<and> \<not> (\<exists>before after. \<not> decree other before \<and> decree other after)"
proof -
  note p = a_different_eternal_willing_in_an_alternative_order_need_not_be_a_new_willing_within_that_order[where actual=actual and alternative=other and chosen=decree, OF now eternal]
  show ?thesis using p universal counter by metis
qed

lemma the_dilemma_that_excludes_an_unequal_son_cannot_identify_every_created_work_with_the_divine_goodness:
  fixes son creature :: "'person"
    and equalNature fromSubstance :: "'person \<Rightarrow> bool"
    and able refuses envious :: "bool"
  assumes failure: "\<not> equalNature son \<longrightarrow> \<not> able \<or> refuses"
    and power: "able"
    and envyTest: "refuses \<longrightarrow> envious"
    and good: "\<not> envious"
    and origin: "fromSubstance son"
    and condition: "\<forall>p. equalNature p \<longrightarrow> fromSubstance p"
    and created: "\<not> fromSubstance creature"
  shows "(equalNature son \<and> fromSubstance son) \<and> \<not> equalNature creature \<and> \<not> (\<forall>p. \<not> envious \<longrightarrow> equalNature p)"
proof -
  note p = unequal_generation_would_imply_weakness_or_envy[where couldGive=able and refuses=refuses and envious=envious and equal="equalNature son", OF failure power envyTest good]
  show ?thesis using p origin condition created good by blast
qed

lemma the_master_adds_inability_to_sin_where_augustine_compares_a_nature_that_never_wills_sin_with_one_that_resists_it:
  fixes confirmed resisting :: "'person"
    and canSin willsSin sins :: "'person \<Rightarrow> bool"
  assumes immunity: "\<not> canSin confirmed"
    and inclination: "\<not> willsSin confirmed"
    and power: "canSin resisting"
    and resistance: "\<not> willsSin resisting"
    and voluntary: "\<forall>p. sins p \<longrightarrow> canSin p \<and> willsSin p"
  shows "(\<not> sins confirmed \<and> \<not> sins resisting) \<and> (\<not> willsSin confirmed \<and> \<not> willsSin resisting) \<and> confirmed \<noteq> resisting \<and> \<not> (\<forall>p. \<not> willsSin p \<longrightarrow> \<not> canSin p)"
using assms by blast

lemma creating_only_members_of_the_better_kind_removes_the_lower_kind_even_if_the_number_of_individuals_increases:
  fixes first second :: "'member"
    and higher lower :: "'kind"
    and belongs :: "'member \<Rightarrow> 'kind"
    and mixed uniform :: "'member \<Rightarrow> bool"
  assumes one: "mixed first \<and> belongs first = higher"
    and two: "mixed second \<and> belongs second = lower"
    and distinct: "higher \<noteq> lower"
    and onlyHigh: "\<forall>x. uniform x \<longrightarrow> belongs x = higher"
  shows "((\<exists>x. mixed x \<and> belongs x = higher) \<and> (\<exists>x. mixed x \<and> belongs x = lower)) \<and> \<not> (\<exists>x. uniform x \<and> belongs x = lower) \<and> \<not> (\<forall>k. (\<exists>x. mixed x \<and> belongs x = k) \<longrightarrow> (\<exists>x. uniform x \<and> belongs x = k))"
proof -
  have firstKind: "\<exists>x. mixed x \<and> belongs x = higher" using one by blast
  have secondKind: "\<exists>x. mixed x \<and> belongs x = lower" using two by blast
  have noLower: "\<not> (\<exists>x. uniform x \<and> belongs x = lower)" using onlyHigh distinct by metis
  have fails: "\<not> (\<forall>k. (\<exists>x. mixed x \<and> belongs x = k) \<longrightarrow> (\<exists>x. uniform x \<and> belongs x = k))" using secondKind noLower by blast
  show ?thesis using firstKind secondKind noLower fails by blast
qed

lemma a_better_equal_or_lesser_quality_of_the_product_is_compatible_with_one_wisdom_in_its_making:
  fixes actual better peer worse :: "'work"
    and superior :: "'work \<Rightarrow> 'work \<Rightarrow> bool"
    and rank :: "'work \<Rightarrow> nat"
    and wisdom :: "'work \<Rightarrow> 'manner"
    and perfect :: "'manner"
  assumes above: "superior better actual"
    and below: "superior actual worse"
    and strict: "\<forall>x. \<not> superior x x"
    and oneWisdom: "\<forall>x. wisdom x = perfect"
    and different: "peer \<noteq> actual"
    and equalRank: "rank peer = rank actual"
  shows "(better \<noteq> actual \<and> wisdom better = wisdom actual) \<and> (peer \<noteq> actual \<and> rank peer = rank actual \<and> wisdom peer = wisdom actual) \<and> (actual \<noteq> worse \<and> wisdom actual = wisdom worse)"
proof -
  note hi = better_effect_does_not_require_a_better_manner[where actual=actual and better=better and superior=superior and manner=wisdom and perfect=perfect, OF above strict oneWisdom]
  note lo = better_effect_does_not_require_a_better_manner[where actual=worse and better=actual and superior=superior and manner=wisdom and perfect=perfect, OF below strict oneWisdom]
  show ?thesis using hi lo equalRank different oneWisdom by metis
qed

lemma the_display_of_prior_love_provides_a_reason_for_the_fitness_of_the_incarnation_as_a_remedy_for_despair:
  fixes incarnation alternative :: "'means"
    and possible better sharesMortality showsLove supportsHope :: "'means \<Rightarrow> bool"
  assumes separate: "alternative \<noteq> incarnation"
    and feasible: "possible alternative"
    and fit: "\<forall>r. possible r \<longrightarrow> \<not> better r"
    and assumption: "sharesMortality incarnation"
    and manifest: "\<forall>r. sharesMortality r \<longrightarrow> showsLove r"
    and remedy: "\<forall>r. showsLove r \<longrightarrow> supportsHope r"
  shows "(showsLove incarnation \<and> supportsHope incarnation) \<and> (\<exists>r. possible r \<and> r \<noteq> incarnation) \<and> \<not> (\<exists>r. possible r \<and> better r)"
proof -
  note p = the_most_fitting_means_of_healing_need_not_be_the_only_possible_means[where incarnation=incarnation and alternative=alternative and possible=possible and moreFittingThanChosen=better, OF separate feasible fit]
  show ?thesis using p assumption manifest remedy by blast
qed

lemma one_incarnation_already_accomplished_and_a_further_possible_assumption_would_be_numerically_different_events:
  fixes first byFather fresh :: "'event"
    and son father :: "'person"
    and past later :: "'time"
    and subject :: "'event \<Rightarrow> 'person"
    and occasion :: "'event \<Rightarrow> 'time"
    and possible :: "'event \<Rightarrow> bool"
  assumes original: "subject first = son \<and> occasion first = past"
    and another: "subject byFather = father"
    and distinct: "son \<noteq> father"
    and date: "occasion fresh = later"
    and times: "past \<noteq> later"
    and available: "possible byFather"
  shows "(first \<noteq> byFather \<and> first \<noteq> fresh) \<and> (\<exists>e. possible e \<and> e \<noteq> first) \<and> \<not> (\<forall>e. possible e \<longrightarrow> subject e = son)"
using assms by metis

lemma saying_today_on_consecutive_days_changes_the_object_of_the_reading_claim_while_saying_yesterday_later_preserves_it:
  fixes early pastWords repeated :: "'expression"
    and reading :: "'event"
    and firstDay nextDay :: "'day"
    and names :: "'expression \<Rightarrow> 'event"
    and dated :: "'event \<Rightarrow> 'day"
    and power :: "'event \<Rightarrow> 'power"
  assumes initial: "names early = reading"
    and retrospect: "names pastWords = reading"
    and words: "early \<noteq> pastWords"
    and firstDate: "dated reading = firstDay"
    and newDate: "dated (names repeated) = nextDay"
    and distinct: "firstDay \<noteq> nextDay"
  shows "(early \<noteq> pastWords \<and> power (names early) = power (names pastWords)) \<and> names early \<noteq> names repeated \<and> names pastWords \<noteq> names repeated"
proof -
  note p = the_same_resurrection_under_different_tenses_has_one_object_of_power[where futureWords=early and pastWords=pastWords and resurrection=reading and designates=names and power=power, OF initial retrospect words]
  show ?thesis using p initial retrospect firstDate newDate distinct by metis
qed

lemma having_performed_a_work_and_retaining_the_power_which_performed_it_are_distinct_in_a_creature_who_has_lost_sight:
  fixes human god :: "'agent"
    and acted onceAble ableNow :: "'agent \<Rightarrow> bool"
  assumes history: "acted human \<and> acted god"
    and exercise: "\<forall>p. acted p \<longrightarrow> onceAble p"
    and lost: "\<not> ableNow human"
    and permanence: "onceAble god \<longrightarrow> ableNow god"
  shows "(onceAble human \<and> \<not> ableNow human) \<and> (onceAble god \<and> ableNow god) \<and> \<not> (\<forall>p. acted p \<longrightarrow> ableNow p)"
using assms by blast

end
