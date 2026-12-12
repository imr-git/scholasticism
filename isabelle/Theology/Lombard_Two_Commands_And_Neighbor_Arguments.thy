theory Lombard_Two_Commands_And_Neighbor_Arguments
  imports Lombard_Faith_In_The_Mediator_And_Hope_Arguments
begin

lemma charitable_neighbor_love_reaches_god_and_failure_to_love_the_neighbor_excludes_it:
  fixes lover :: "'person"
    and neighbor charity god :: "'object"
    and loves :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
  assumes reflection: "\<forall>p. loves p neighbor \<longrightarrow> loves p charity"
    and identity: "charity = god"
    and johannine: "\<forall>p. loves p god \<longrightarrow> loves p neighbor"
  shows "(loves lover neighbor \<longrightarrow> loves lover god) \<and> (\<not> loves lover neighbor \<longrightarrow> \<not> loves lover god)"
proof (rule conjI)
  show "loves lover neighbor \<longrightarrow> loves lover god"
    by (intro impI, rule loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading[where lover=lover and neighbor=neighbor and charity=charity and god=god and loves=loves], assumption, rule reflection, rule identity)
  show "\<not> loves lover neighbor \<longrightarrow> \<not> loves lover god" using johannine by blast
qed

lemma a_command_can_direct_the_wayfarer_before_its_full_measure_is_reached:
  fixes runner :: "'person"
    and given knowsGoal advances complete :: "'person \<Rightarrow> bool"
  assumes running: "advances runner"
    and goalRequired: "\<forall>p. advances p \<longrightarrow> knowsGoal p"
    and instructionRequired: "\<forall>p. knowsGoal p \<longrightarrow> given p"
    and remaining: "\<not> complete runner"
  shows "(given runner \<and> knowsGoal runner \<and> advances runner) \<and> \<not> (\<forall>p. advances p \<longrightarrow> complete p)"
  using assms by metis

lemma a_command_to_love_the_whole_neighbor_reaches_the_neighbors_body_without_another_precept:
  fixes body soul :: "'part"
    and inNeighbor due separatePrecept :: "'part \<Rightarrow> bool"
  assumes whole: "inNeighbor body \<and> inNeighbor soul"
    and care: "\<forall>p. inNeighbor p \<longrightarrow> due p"
    and unspecified: "\<not> separatePrecept body"
  shows "(due body \<and> due soul) \<and> \<not> (\<forall>p. due p \<longrightarrow> separatePrecept p)"
  using assms by metis

lemma mercy_received_extends_neighbor_love_beyond_those_to_whom_a_person_can_currently_give:
  fixes angel human :: "'agent"
    and helps needsFrom neighbor :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes ministry: "helps angel human"
    and reciprocal: "\<forall>a b. helps a b \<longrightarrow> neighbor b a"
    and noNeed: "\<not> needsFrom angel human"
  shows "neighbor human angel \<and> \<not> (\<forall>a b. neighbor a b \<longrightarrow> needsFrom b a)"
  using assms by metis

lemma natural_self_love_can_coexist_with_self_harm_in_the_choice_of_an_end:
  fixes sinner :: "'agent"
    and lovesSelfNaturally aimsAtInjustice harmsSelf :: "'agent \<Rightarrow> bool"
  assumes nature: "lovesSelfNaturally sinner"
    and disorder: "aimsAtInjustice sinner"
    and effect: "\<forall>a. aimsAtInjustice a \<longrightarrow> harmsSelf a"
  shows "(\<exists>a. lovesSelfNaturally a \<and> harmsSelf a) \<and> \<not> (\<forall>a. lovesSelfNaturally a \<longrightarrow> \<not> harmsSelf a)"
  using assms by metis

lemma the_benefactor_criterion_for_neighbor_love_is_restricted_by_the_distinction_of_precepts:
  fixes god humanBenefactor :: "'object"
    and benefits withinNeighborPrecept :: "'object \<Rightarrow> bool"
  assumes source: "benefits god"
    and divinePrecept: "\<not> withinNeighborPrecept god"
    and service: "benefits humanBenefactor \<and> withinNeighborPrecept humanBenefactor"
  shows "\<not> (\<forall>p. benefits p \<longrightarrow> withinNeighborPrecept p) \<and> god \<noteq> humanBenefactor"
  using assms by metis

lemma one_supreme_gift_is_the_principle_of_love_for_both_god_and_neighbor:
  fixes charity spirit :: "'gift"
    and god neighbor :: "'object"
    and principle :: "'object \<Rightarrow> 'gift"
    and greater :: "'gift \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes first: "\<forall>g. \<not> greater g charity"
    and second: "\<forall>g. \<not> greater g spirit"
    and uniqueRank: "charity \<noteq> spirit \<longrightarrow> greater charity spirit \<or> greater spirit charity"
    and oneLove: "principle god = charity"
    and neighborLove: "principle neighbor = charity"
    and objects: "god \<noteq> neighbor"
  shows "(\<exists>x y. x \<noteq> y \<and> principle x = spirit \<and> principle y = spirit) \<and> charity = spirit"
  using two_unsurpassed_gifts_are_identical_if_distinct_gifts_admit_strict_comparison[OF first second] uniqueRank oneLove neighborLove objects by metis

lemma two_givings_can_signify_two_precepts_without_requiring_a_second_spirit:
  fixes earth heaven :: "'occasion"
    and spirit :: "'gift"
    and god neighbor :: "'object"
    and givenAt :: "'occasion \<Rightarrow> 'gift"
    and commendsLoveOf :: "'occasion \<Rightarrow> 'object"
  assumes distinct: "earth \<noteq> heaven"
    and first: "givenAt earth = spirit"
    and second: "givenAt heaven = spirit"
    and earthly: "commendsLoveOf earth = neighbor"
    and heavenly: "commendsLoveOf heaven = god"
    and objects: "neighbor \<noteq> god"
  shows "(\<exists>x y. x \<noteq> y \<and> givenAt x = givenAt y) \<and> commendsLoveOf earth \<noteq> commendsLoveOf heaven"
  using two_givings_of_the_spirit_need_not_be_two_personal_gifts[OF distinct first second] earthly heavenly objects by metis

lemma the_standard_for_loving_oneself_in_the_good_transfers_to_the_neighbors_good:
  fixes fault :: "'good"
    and properForSelf properForNeighbor :: "'good \<Rightarrow> bool"
  assumes standard: "\<forall>g. properForNeighbor g \<longleftrightarrow> properForSelf g"
    and evil: "\<not> properForSelf fault"
  shows "\<not> properForNeighbor fault \<and> (\<forall>g. properForSelf g \<longrightarrow> properForNeighbor g)"
  using assms by metis

lemma referring_the_whole_intellect_will_and_memory_to_god_leaves_no_act_of_these_powers_outside_the_command:
  fixes intellect will memory :: "'faculty"
    and power :: "'act \<Rightarrow> 'faculty"
    and refersToGod :: "'act \<Rightarrow> bool"
  assumes rangeOfActs: "\<forall>x. power x = intellect \<or> power x = will \<or> power x = memory"
    and understanding: "\<forall>x. power x = intellect \<longrightarrow> refersToGod x"
    and volition: "\<forall>x. power x = will \<longrightarrow> refersToGod x"
    and recollection: "\<forall>x. power x = memory \<longrightarrow> refersToGod x"
  shows "(\<forall>x. refersToGod x) \<and> \<not> (\<exists>x. \<not> refersToGod x)"
  using assms by blast

lemma the_extent_of_love_through_all_ones_powers_and_the_end_for_which_god_is_loved_are_distinct_questions:
  fixes act other :: "'act"
    and god ulterior :: "'aim"
    and aim :: "'act \<Rightarrow> 'aim"
    and withinScope :: "'act \<Rightarrow> bool"
  assumes coverage: "\<forall>x. withinScope x"
    and direct: "aim act = god"
    and instrumental: "aim other = ulterior"
    and ends: "ulterior \<noteq> god"
  shows "(withinScope act \<and> aim act = god) \<and> (withinScope other \<and> aim other \<noteq> god) \<and> \<not> (\<forall>x. withinScope x \<longrightarrow> aim x = god)"
  using assms by metis

lemma fellowship_in_the_end_and_entrusted_bodily_care_give_two_different_reasons_for_loving_created_goods:
  fixes neighbor body tool :: "'object"
    and usable sharesEnd needsCare loved :: "'object \<Rightarrow> bool"
  assumes objects: "usable neighbor \<and> usable body \<and> usable tool"
    and fellow: "sharesEnd neighbor"
    and entrusted: "needsCare body"
    and mereUse: "\<not> sharesEnd tool \<and> \<not> needsCare tool"
    and ruleOfLove: "\<forall>x. usable x \<longrightarrow> (loved x \<longleftrightarrow> sharesEnd x \<or> needsCare x)"
  shows "(loved neighbor \<and> loved body) \<and> (usable tool \<and> \<not> loved tool) \<and> \<not> (\<forall>x. usable x \<longrightarrow> loved x)"
  using assms by blast

lemma christs_outward_gift_of_life_can_exhibit_human_charity_while_the_virtues_of_faith_and_hope_are_absent:
  fixes christ :: "'person"
    and fruition resurrection :: "'good"
    and possesses expects :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and seesClearly faithVirtue hopeVirtue humanCharity givesLife manifestsCharity :: "'person \<Rightarrow> bool"
  assumes known: "seesClearly christ"
    and future: "expects christ resurrection"
    and enjoys: "possesses christ fruition"
    and bodily: "\<not> possesses christ resurrection"
    and faith: "\<forall>p. faithVirtue p \<longrightarrow> \<not> seesClearly p"
    and hope: "\<forall>p. hopeVirtue p \<longrightarrow> \<not> possesses p fruition"
    and love: "humanCharity christ"
    and gift: "givesLife christ"
    and exhibition: "\<forall>p. humanCharity p \<longrightarrow> givesLife p \<longrightarrow> manifestsCharity p"
  shows "(humanCharity christ \<and> manifestsCharity christ) \<and> (\<not> faithVirtue christ \<and> \<not> hopeVirtue christ) \<and> \<not> (\<forall>p. manifestsCharity p \<longrightarrow> faithVirtue p \<and> hopeVirtue p)"
proof -
 note earlier = present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds[where christ=christ and fruition=fruition and resurrection=resurrection and possesses=possesses and expects=expects and seesClearly=seesClearly and faithVirtue=faithVirtue and hopeVirtue=hopeVirtue, OF known future enjoys bodily faith hope]
 show ?thesis using earlier love gift exhibition by blast
qed

lemma giving_ones_life_for_a_person_still_hostile_excludes_a_restriction_to_persons_already_friendly:
  fixes before after :: "'time"
    and loved sinful hostile reconciled receivesGift :: "'time \<Rightarrow> bool"
  assumes abiding: "\<forall>t. loved t"
    and oldFault: "sinful before"
    and enmity: "\<forall>t. sinful t \<longrightarrow> hostile t"
    and newPeace: "reconciled after"
    and restored: "\<forall>t. reconciled t \<longrightarrow> \<not> hostile t"
    and death: "receivesGift before"
  shows "(receivesGift before \<and> loved before \<and> hostile before) \<and> (loved after \<and> \<not> hostile after) \<and> \<not> (\<forall>t. receivesGift t \<longrightarrow> \<not> hostile t)"
proof -
 note history = reconciliation_can_end_human_enmity_while_divine_love_precedes_and_survives_it[where before=before and after=after and loved=loved and sinful=sinful and hostile=hostile and reconciled=reconciled, OF abiding oldFault enmity newPeace restored]
 show ?thesis using history death by blast
qed

lemma a_martyr_can_imitate_the_gift_of_life_without_sharing_power_to_resume_life_or_remit_sins_by_that_death:
  fixes christ martyr :: "'person"
    and givesLife resumesAtWill remitsOtherSinsByDeath :: "'person \<Rightarrow> bool"
  assumes passion: "givesLife christ"
    and imitation: "givesLife martyr"
    and power: "resumesAtWill christ"
    and dependence: "\<not> resumesAtWill martyr"
    and redemption: "remitsOtherSinsByDeath christ"
    and limit: "\<not> remitsOtherSinsByDeath martyr"
  shows "(givesLife christ \<and> givesLife martyr) \<and> (remitsOtherSinsByDeath christ \<and> \<not> remitsOtherSinsByDeath martyr) \<and> \<not> (\<forall>p. givesLife p \<longrightarrow> resumesAtWill p) \<and> \<not> (\<forall>p. givesLife p \<longrightarrow> remitsOtherSinsByDeath p)"
proof -
 note earlier = the_martyrs_laying_down_of_life_does_not_entail_power_to_take_it_up_at_will[where christ=christ and martyr=martyr and laysLifeForOthers=givesLife and canResumeAtWill=resumesAtWill, OF passion imitation power dependence]
 show ?thesis using earlier passion imitation redemption limit by blast
qed

lemma augustines_runners_need_to_know_the_end_but_showing_the_same_end_to_two_people_does_not_make_them_both_run:
  fixes runner hearer :: "'person"
    and given knowsGoal complete :: "'person \<Rightarrow> bool"
  assumes different: "hearer \<noteq> runner"
    and knows: "knowsGoal runner"
    and otherKnows: "knowsGoal hearer"
    and teaching: "\<forall>x. knowsGoal x \<longrightarrow> given x"
    and unfinished: "\<not> complete runner"
  shows "\<exists>advances::'person \<Rightarrow> bool. (\<forall>x. advances x \<longrightarrow> knowsGoal x) \<and> (given runner \<and> advances runner \<and> \<not> complete runner) \<and> (given hearer \<and> knowsGoal hearer \<and> \<not> advances hearer) \<and> \<not> (\<forall>x. knowsGoal x \<longrightarrow> advances x)"
proof -
 let ?adv = "\<lambda>x. x = runner"
 have motion: "?adv runner" by simp
 have requirement: "\<forall>x. ?adv x \<longrightarrow> knowsGoal x" using knows by simp
 note result = a_command_can_direct_the_wayfarer_before_its_full_measure_is_reached[where runner=runner and given=given and knowsGoal=knowsGoal and advances="?adv" and complete=complete, OF motion requirement teaching unfinished]
 show ?thesis by (rule exI[of _ ?adv]; use result requirement different otherKnows teaching unfinished in auto)
qed

lemma the_love_that_is_present_amid_resisted_desire_is_fulfilled_in_vision_while_the_modes_of_believing_and_hoping_cease:
  fixes journey arrival :: "'stage"
    and charity :: "'stage \<Rightarrow> nat"
    and stirred restrained consents full sees possesses believes hopes :: "'stage \<Rightarrow> bool"
  assumes earlier: "0 < charity journey"
    and growth: "charity journey < charity arrival"
    and desire: "stirred journey"
    and restraint: "restrained journey"
    and withheld: "\<forall>s. restrained s \<longrightarrow> \<not> consents s"
    and incomplete: "\<forall>s. stirred s \<longrightarrow> \<not> full s"
    and fulfilled: "full arrival"
    and vision: "sees arrival"
    and fruition: "possesses arrival"
    and faith: "\<forall>s. believes s \<longrightarrow> \<not> sees s"
    and hope: "\<forall>s. hopes s \<longrightarrow> \<not> possesses s"
  shows "(0 < charity journey \<and> stirred journey \<and> \<not> consents journey \<and> \<not> full journey) \<and> (0 < charity arrival \<and> full arrival \<and> \<not> stirred arrival \<and> \<not> believes arrival \<and> \<not> hopes arrival) \<and> journey \<noteq> arrival \<and> \<not> (\<forall>s. 0 < charity s \<longrightarrow> (believes s \<or> hopes s))"
proof -
 have greater: "0 < charity arrival" using earlier growth by linarith
 have noFaith: "\<not> believes arrival" using faith vision by blast
 have noHope: "\<not> hopes arrival" using hope fruition by blast
 have partialLove: "\<not> full journey" using incomplete desire by blast
 have distinct: "journey \<noteq> arrival" using partialLove fulfilled by blast
 show ?thesis using earlier desire restraint withheld partialLove greater fulfilled incomplete noFaith noHope distinct by blast
qed

lemma the_physician_and_the_friend_can_seek_a_good_for_another_person_who_does_not_yet_possess_it:
  fixes physician patient friend neighbor :: "'person"
    and health disease divineGood :: "'good"
    and has :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and willsFor removes :: "'person \<Rightarrow> 'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes illness: "has patient disease"
    and notHealed: "\<not> has patient health"
    and medicine: "willsFor physician patient health"
    and opposes: "removes physician patient disease"
    and intention: "\<forall>a b g. removes a b g \<longrightarrow> \<not> willsFor a b g"
    and charity: "willsFor friend neighbor divineGood"
    and absentGood: "\<not> has neighbor divineGood"
  shows "(willsFor physician patient health \<and> \<not> willsFor physician patient disease \<and> health \<noteq> disease) \<and> (willsFor friend neighbor divineGood \<and> \<not> has neighbor divineGood) \<and> \<not> (\<forall>a b g. willsFor a b g \<longrightarrow> has b g) \<and> \<not> (\<forall>g. has patient g \<longrightarrow> willsFor physician patient g)"
  using assms by metis

end
