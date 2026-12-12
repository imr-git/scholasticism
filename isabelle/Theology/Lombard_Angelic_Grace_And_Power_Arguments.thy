theory Lombard_Angelic_Grace_And_Power_Arguments
  imports Lombard_Angelic_Innocence_Arguments
begin

lemma an_innocent_angel_can_need_assistance_without_needing_to_be_restored_from_fault:
  fixes angel :: "'angel"
    and vicious needsHealing attainsPerfectLove aided :: "'angel \<Rightarrow> bool"
  assumes innocence: "\<not> vicious angel"
    and restoration: "\<forall>x. needsHealing x \<longrightarrow> vicious x"
    and love: "attainsPerfectLove angel"
    and cooperation: "\<forall>x. attainsPerfectLove x \<longrightarrow> aided x"
  shows "aided angel \<and> \<not> needsHealing angel"
  using assms by metis

lemma a_reward_given_before_later_service_is_not_temporally_earned_by_that_service:
  fixes eventTime meritTime laterService :: "nat"
  assumes simultaneous: "meritTime = eventTime"
    and afterReward: "eventTime < laterService"
  shows "\<not> (meritTime < eventTime) \<and> \<not> (laterService < eventTime)"
  using assms by linarith

lemma occupation_of_a_prison_at_every_time_need_not_fix_which_spirit_is_there:
  fixes inPrison :: "'spirit \<Rightarrow> 'time \<Rightarrow> bool"
  assumes staffed: "\<forall>t. \<exists>s. inPrison s t"
    and rotation: "\<forall>s. \<exists>t. \<not> inPrison s t"
  shows "(\<forall>t. \<exists>s. inPrison s t) \<and> \<not> (\<exists>s. \<forall>t. inPrison s t)"
  using assms by metis

lemma loss_of_access_now_is_distinct_from_the_future_grant_of_access:
  fixes present future :: "'time"
    and canTempt :: "'time \<Rightarrow> bool"
  assumes bound: "\<not> canTempt present"
    and released: "canTempt future"
  shows "present \<noteq> future \<and> \<not> (\<forall>t u. canTempt t \<longrightarrow> canTempt u)"
  using assms by metis

lemma permanent_good_choice_need_not_be_an_original_impossibility_of_sin:
  fixes angel :: "'angel"
    and canSinAtCreation canSinConfirmed choosesFreely :: "'angel \<Rightarrow> bool"
  assumes original: "canSinAtCreation angel"
    and stable: "\<not> canSinConfirmed angel"
    and spontaneous: "choosesFreely angel"
  shows "choosesFreely angel \<and> \<not> (\<forall>a. \<not> canSinConfirmed a \<longrightarrow> \<not> canSinAtCreation a)"
  using assms by metis

lemma empirical_knowledge_can_survive_the_loss_of_a_good_will:
  fixes fallen :: "'spirit"
    and event :: "'fact"
    and experienced knows :: "'spirit \<Rightarrow> 'fact \<Rightarrow> bool"
    and goodWill :: "'spirit \<Rightarrow> bool"
  assumes occasion: "experienced fallen event"
    and learning: "\<forall>s f. experienced s f \<longrightarrow> knows s f"
    and corruption: "\<not> goodWill fallen"
  shows "knows fallen event \<and> \<not> (\<forall>s. knows s event \<longrightarrow> goodWill s)"
  using assms by metis

lemma a_prohibition_and_a_natural_impossibility_block_performance_in_different_ways:
  fixes walking flying :: "'work"
    and natural permitted executable :: "'work \<Rightarrow> bool"
  assumes capacity: "natural walking"
    and barred: "\<not> permitted walking"
    and noWings: "\<not> natural flying"
    and leave: "permitted flying"
    and requiresBoth: "\<forall>x. executable x \<longrightarrow> natural x \<and> permitted x"
  shows "(natural walking \<and> \<not> executable walking) \<and> (permitted flying \<and> \<not> executable flying)"
  using assms by metis

lemma a_voluntary_fall_can_be_imputed_without_imputing_the_absence_of_grace:
  fixes initial :: "'stage"
    and canStand canAdvance hasGrace deservesGrace :: "'stage \<Rightarrow> bool"
    and fellWillingly culpable :: "bool"
  assumes standing: "canStand initial"
    and unassisted: "\<not> hasGrace initial"
    and advance: "\<forall>s. canAdvance s \<longrightarrow> hasGrace s"
    and merit: "\<forall>s. deservesGrace s \<longrightarrow> canAdvance s"
    and turned: "fellWillingly"
    and imputes: "canStand initial \<longrightarrow> fellWillingly \<longrightarrow> culpable"
  shows "culpable \<and> \<not> deservesGrace initial"
  using standing_and_meritorious_advance_have_different_conditions[where canStand=canStand and initial=initial and hasGrace=hasGrace and canAdvance=canAdvance and deservesGrace=deservesGrace, OF standing unassisted advance merit] turned imputes by blast

lemma ability_to_use_wealth_for_temptation_does_not_give_disposal_of_every_fortune:
  fixes occasion withheld :: "'fortune"
    and uses mayAssign :: "'fortune \<Rightarrow> bool"
  assumes temptation: "uses occasion"
    and limit: "\<not> mayAssign withheld"
  shows "(\<exists>x. uses x) \<and> \<not> (\<forall>x. mayAssign x)"
  using assms by metis

lemma the_opposed_angelic_cases_refute_a_uniform_two_way_test_for_free_choice:
  fixes confirmed hardened :: "'agent"
    and free mayTurnGood mayTurnEvil :: "'agent \<Rightarrow> bool"
  assumes freeGood: "free confirmed"
    and freeEvil: "free hardened"
    and grace: "\<not> mayTurnEvil confirmed"
    and obduracy: "\<not> mayTurnGood hardened"
  shows "\<not> (\<forall>a. free a \<longrightarrow> mayTurnEvil a) \<and> \<not> (\<forall>a. free a \<longrightarrow> mayTurnGood a)"
  using assms by metis

lemma grace_never_previously_bestowed_cannot_have_been_withdrawn_as_the_cause_of_angelic_aversion:
  fixes fallen :: "'angel"
    and previouslyGiven nowWithheld withdrawn :: "'angel \<Rightarrow> bool"
  assumes neverGiven: "\<not> previouslyGiven fallen"
    and left: "nowWithheld fallen"
    and withdrawal: "\<forall>a. withdrawn a \<longrightarrow> previouslyGiven a"
  shows "\<not> withdrawn fallen \<and> \<not> (\<forall>a. nowWithheld a \<longrightarrow> withdrawn a)"
  using assms by metis

lemma success_in_the_serpent_case_and_failure_in_the_gnat_case_exclude_unrestricted_power:
  fixes serpent gnats :: "'sign"
    and accomplished :: "'sign \<Rightarrow> bool"
  assumes first: "accomplished serpent"
    and thirdPlague: "\<not> accomplished gnats"
  shows "serpent \<noteq> gnats \<and> \<not> (\<forall>p. accomplished p) \<and> (\<exists>p. accomplished p)"
  using assms by metis

lemma a_shared_original_capacity_does_not_select_either_of_the_subsequent_angelic_choices:
  fixes faithful fallen :: "'angel"
    and canDiscern canChoose laterTurnsToGod :: "'angel \<Rightarrow> bool"
  assumes creation: "\<forall>a. canDiscern a \<and> canChoose a"
    and conversion: "laterTurnsToGod faithful"
    and aversion: "\<not> laterTurnsToGod fallen"
  shows "faithful \<noteq> fallen \<and> \<not> (\<forall>a. canDiscern a \<and> canChoose a \<longrightarrow> laterTurnsToGod a) \<and> \<not> (\<forall>a. canDiscern a \<and> canChoose a \<longrightarrow> \<not> laterTurnsToGod a)"
  using assms by metis

lemma a_single_leading_spirit_in_the_dragon_image_does_not_make_the_fall_solitary:
  fixes leader follower :: "'spirit"
    and equalPower imitation :: "'end"
    and aim :: "'spirit \<Rightarrow> 'end"
    and falls :: "'spirit \<Rightarrow> bool"
    and assentsTo :: "'spirit \<Rightarrow> 'spirit \<Rightarrow> bool"
  assumes different: "follower \<noteq> leader"
    and leading: "falls leader"
    and assent: "assentsTo follower leader"
    and companions: "\<forall>p. assentsTo p leader \<longrightarrow> falls p"
    and ambition: "aim leader = equalPower"
    and contrast: "equalPower \<noteq> imitation"
  shows "(falls leader \<and> aim leader \<noteq> imitation) \<and> (\<exists>p. p \<noteq> leader \<and> falls p \<and> assentsTo p leader) \<and> \<not> (\<forall>p. falls p \<longrightarrow> p = leader)"
  using assms by metis

lemma being_cast_out_of_the_empyrean_is_compatible_with_dwelling_in_the_air_called_heaven:
  fixes expulsion struggle :: "'sense"
    and empyrean air pit :: "'place"
    and now futureVerdict :: "'stage"
    and denotes :: "'sense \<Rightarrow> 'place"
    and assigned :: "'stage \<Rightarrow> 'place"
  assumes former: "denotes expulsion = empyrean"
    and paul: "denotes struggle = air"
    and apart: "empyrean \<noteq> air"
    and present: "assigned now = air"
    and sentence: "assigned futureVerdict = pit"
    and change: "air \<noteq> pit"
  shows "denotes expulsion \<noteq> denotes struggle \<and> assigned now = denotes struggle \<and> assigned now \<noteq> denotes expulsion \<and> now \<noteq> futureVerdict"
  using assms by metis

lemma the_release_of_just_captives_and_retention_of_the_unjust_excludes_a_universal_emptying:
  fixes just unjust :: "'person"
    and formerlyHeld broughtOut remains :: "'person \<Rightarrow> bool"
  assumes righteous: "formerlyHeld just \<and> broughtOut just"
    and wicked: "formerlyHeld unjust \<and> remains unjust"
    and retention: "\<forall>p. remains p \<longrightarrow> \<not> broughtOut p"
  shows "just \<noteq> unjust \<and> (\<exists>p. formerlyHeld p \<and> broughtOut p) \<and> (\<exists>p. formerlyHeld p \<and> \<not> broughtOut p) \<and> \<not> (\<forall>p. formerlyHeld p \<longrightarrow> broughtOut p)"
  using assms by metis

lemma an_all_times_reading_of_jeromes_two_way_choice_would_remove_freedom_from_each_kind_of_angel:
  fixes confirmed hardened :: "'agent"
    and spontaneous free mayTurnGood mayTurnEvil :: "'agent \<Rightarrow> bool"
  assumes willing: "spontaneous confirmed \<and> spontaneous hardened"
    and liberty: "\<forall>p. spontaneous p \<longrightarrow> free p"
    and grace: "\<not> mayTurnEvil confirmed"
    and obduracy: "\<not> mayTurnGood hardened"
  shows "((\<forall>p. free p \<longrightarrow> mayTurnGood p \<and> mayTurnEvil p) \<longrightarrow> \<not> free confirmed \<and> \<not> free hardened) \<and> (free confirmed \<and> free hardened) \<and> \<not> (\<forall>p. free p \<longrightarrow> mayTurnEvil p) \<and> \<not> (\<forall>p. free p \<longrightarrow> mayTurnGood p)"
proof -
 have good: "free confirmed" and bad: "free hardened" using willing liberty by blast+
 have limits: "\<not> (\<forall>a. free a \<longrightarrow> mayTurnEvil a) \<and> \<not> (\<forall>a. free a \<longrightarrow> mayTurnGood a)"
  by (rule the_opposed_angelic_cases_refute_a_uniform_two_way_test_for_free_choice[where confirmed=confirmed and hardened=hardened and free=free and mayTurnGood=mayTurnGood and mayTurnEvil=mayTurnEvil, OF good bad grace obduracy])
 show ?thesis using good bad limits grace obduracy by blast
qed

lemma having_a_single_available_moral_direction_does_not_make_the_confirmed_and_hardened_equally_free_from_sin:
  fixes confirmed hardened :: "'agent"
    and good evil :: "'direction"
    and can :: "'agent \<Rightarrow> 'direction \<Rightarrow> bool"
    and enslaved :: "'agent \<Rightarrow> bool"
  assumes opposition: "good \<noteq> evil"
    and confirmedDirection: "\<forall>d. can confirmed d \<longleftrightarrow> d = good"
    and hardenedDirection: "\<forall>d. can hardened d \<longleftrightarrow> d = evil"
    and liberation: "\<not> enslaved confirmed"
    and bondage: "enslaved hardened"
  shows "(\<exists>d. can confirmed d \<and> (\<forall>x. can confirmed x \<longrightarrow> x = d)) \<and> (\<exists>d. can hardened d \<and> (\<forall>x. can hardened x \<longrightarrow> x = d)) \<and> (\<not> can confirmed evil \<and> \<not> can hardened good) \<and> \<not> (enslaved confirmed \<longleftrightarrow> enslaved hardened)"
  using assms by metis

lemma the_magicians_power_to_perform_a_permitted_sign_does_not_make_it_a_worthy_object_of_ambition:
  fixes serpent gnats :: "'sign"
    and accomplished permitted warns toBeSought :: "'sign \<Rightarrow> bool"
  assumes serpentSign: "accomplished serpent"
    and thirdPlague: "\<not> accomplished gnats"
    and bound: "\<forall>x. accomplished x \<longrightarrow> permitted x"
    and lesson: "warns serpent"
    and caution: "\<forall>x. warns x \<longrightarrow> \<not> toBeSought x"
  shows "(permitted serpent \<and> warns serpent \<and> \<not> toBeSought serpent) \<and> \<not> (\<forall>x. accomplished x \<longrightarrow> toBeSought x) \<and> \<not> (\<forall>x. accomplished x)"
proof -
 have restricted: "serpent \<noteq> gnats \<and> \<not> (\<forall>p. accomplished p) \<and> (\<exists>p. accomplished p)"
  by (rule success_in_the_serpent_case_and_failure_in_the_gnat_case_exclude_unrestricted_power[where serpent=serpent and gnats=gnats and accomplished=accomplished, OF serpentSign thirdPlague])
 show ?thesis using restricted bound lesson caution serpentSign by blast
qed

lemma a_truth_known_by_experience_and_a_truth_disclosed_by_a_holy_angel_need_not_be_known_in_the_same_way:
  fixes holy fallen :: "'spirit"
    and observed reported :: "'fact"
    and experienced knows taughtByGod :: "'spirit \<Rightarrow> 'fact \<Rightarrow> bool"
    and goodWill :: "'spirit \<Rightarrow> bool"
    and discloses :: "'spirit \<Rightarrow> 'spirit \<Rightarrow> 'fact \<Rightarrow> bool"
  assumes experience: "experienced fallen observed"
    and learning: "\<forall>s f. experienced s f \<longrightarrow> knows s f"
    and loss: "\<not> goodWill fallen"
    and holyWill: "goodWill holy"
    and firstSource: "taughtByGod holy reported"
    and commission: "discloses holy fallen reported"
    and transmission: "\<forall>h s f. taughtByGod h f \<longrightarrow> discloses h s f \<longrightarrow> knows s f"
    and independent: "\<not> discloses holy fallen observed"
  shows "(knows fallen observed \<and> knows fallen reported \<and> holy \<noteq> fallen \<and> observed \<noteq> reported) \<and> \<not> (\<forall>f. knows fallen f \<longrightarrow> discloses holy fallen f) \<and> \<not> (\<forall>s. knows s observed \<longrightarrow> goodWill s)"
proof -
 note acquired = empirical_knowledge_can_survive_the_loss_of_a_good_will[where fallen=fallen and event=observed and experienced=experienced and knows=knows and goodWill=goodWill, OF experience learning loss]
 have receipt: "knows fallen reported" using transmission firstSource commission by blast
 show ?thesis using acquired receipt holyWill loss independent commission by metis
qed

lemma announcing_an_intended_deed_can_give_the_appearance_of_divination_without_a_disclosure_about_someone_elses_future:
  fixes speaker :: "'spirit"
    and planned other :: "'event"
    and intends announces knowsPlan :: "'spirit \<Rightarrow> 'event \<Rightarrow> bool"
    and willOccur :: "'event \<Rightarrow> bool"
    and revealedExternally :: "'spirit \<Rightarrow> 'event \<Rightarrow> bool"
  assumes purpose: "intends speaker planned"
    and selfKnowledge: "\<forall>s x. intends s x \<longrightarrow> knowsPlan s x"
    and report: "announces speaker planned"
    and fulfilled: "willOccur planned"
    and ownSource: "\<not> revealedExternally speaker planned"
    and outside: "\<not> knowsPlan speaker other"
  shows "(knowsPlan speaker planned \<and> announces speaker planned \<and> willOccur planned \<and> planned \<noteq> other) \<and> \<not> (\<forall>s x. announces s x \<longrightarrow> willOccur x \<longrightarrow> revealedExternally s x) \<and> \<not> (\<forall>x. knowsPlan speaker x)"
  using assms by metis

lemma the_failure_at_the_gnats_excludes_matter_obeying_the_magicians_at_every_command:
  fixes serpent gnats :: "'sign"
    and attempted accomplished :: "'sign \<Rightarrow> bool"
    and obeysAtEveryCommand :: "bool"
  assumes success: "accomplished serpent"
    and failure: "\<not> accomplished gnats"
    and request: "attempted gnats"
    and unrestricted: "obeysAtEveryCommand \<longrightarrow> (\<forall>x. attempted x \<longrightarrow> accomplished x)"
  shows "(serpent \<noteq> gnats \<and> (\<exists>x. accomplished x) \<and> \<not> obeysAtEveryCommand) \<and> \<not> (\<forall>x. attempted x \<longrightarrow> accomplished x)"
proof -
 note scope = success_in_the_serpent_case_and_failure_in_the_gnat_case_exclude_unrestricted_power[where serpent=serpent and gnats=gnats and accomplished=accomplished, OF success failure]
 show ?thesis using scope request failure unrestricted by blast
qed

lemma the_parent_the_farmer_and_the_angel_can_supply_conditions_for_growth_without_creating_the_principles_they_use:
  fixes parenting cultivation angelicWork :: "'act"
    and uses :: "'act \<Rightarrow> 'seed \<Rightarrow> bool"
    and helpsGeneration createsFromNothing :: "'act \<Rightarrow> bool"
  assumes parentSeed: "\<exists>s. uses parenting s"
    and farmerSeed: "\<exists>s. uses cultivation s"
    and angelSeed: "\<exists>s. uses angelicWork s"
    and occasion: "\<forall>x s. uses x s \<longrightarrow> helpsGeneration x"
    and creation: "\<forall>x. createsFromNothing x \<longrightarrow> (\<forall>s. \<not> uses x s)"
  shows "(helpsGeneration parenting \<and> \<not> createsFromNothing parenting) \<and> (helpsGeneration cultivation \<and> \<not> createsFromNothing cultivation) \<and> (helpsGeneration angelicWork \<and> \<not> createsFromNothing angelicWork) \<and> \<not> (\<forall>x. helpsGeneration x \<longrightarrow> createsFromNothing x)"
proof -
 have cases: "\<And>x. (\<exists>s. uses x s) \<Longrightarrow> helpsGeneration x \<and> \<not> createsFromNothing x"
 proof -
  fix x assume seeds: "\<exists>s. uses x s"
  note limited = seed_mediation_is_not_creation_from_nothing[where sign=x and uses=uses and createsFromNothing=createsFromNothing, OF seeds creation]
  show "helpsGeneration x \<and> \<not> createsFromNothing x" using limited occasion seeds by blast
 qed
 show ?thesis using cases parentSeed farmerSeed angelSeed by blast
qed

lemma a_preacher_can_serve_the_inward_formation_of_a_mind_without_exercising_the_justifying_office_of_its_creator:
  fixes god sincere opportunist :: "'agent"
    and hearer :: "'patient"
    and preaches judgesRightMotive :: "'agent \<Rightarrow> bool"
    and servesOutwardly formsInwardly :: "'agent \<Rightarrow> 'patient \<Rightarrow> bool"
  assumes preachers: "preaches sincere \<and> preaches opportunist"
    and motives: "judgesRightMotive sincere \<and> \<not> judgesRightMotive opportunist"
    and office: "\<forall>p. preaches p \<longrightarrow> servesOutwardly p hearer"
    and creatures: "sincere \<noteq> god \<and> opportunist \<noteq> god"
    and unique: "\<forall>p h. formsInwardly p h \<longrightarrow> p = god"
    and gift: "formsInwardly god hearer"
  shows "(sincere \<noteq> opportunist \<and> servesOutwardly sincere hearer \<and> servesOutwardly opportunist hearer) \<and> (formsInwardly god hearer \<and> \<not> formsInwardly sincere hearer \<and> \<not> formsInwardly opportunist hearer) \<and> \<not> (\<forall>p h. servesOutwardly p h \<longrightarrow> formsInwardly p h)"
  using assms by metis

lemma the_shared_confession_of_beatitude_at_confirmation_does_not_decide_whether_the_act_at_confirmation_earns_it:
  fixes atOnce later :: "'account"
    and agreesWithAuthorities blessedAtConfirmation meritsAtConfirmation :: "'account \<Rightarrow> bool"
  assumes reported: "agreesWithAuthorities atOnce \<and> agreesWithAuthorities later"
    and date: "\<forall>x. agreesWithAuthorities x \<longrightarrow> blessedAtConfirmation x"
    and division: "meritsAtConfirmation atOnce \<and> \<not> meritsAtConfirmation later"
  shows "(blessedAtConfirmation atOnce \<and> blessedAtConfirmation later) \<and> atOnce \<noteq> later \<and> \<not> (\<forall>x. blessedAtConfirmation x \<longrightarrow> meritsAtConfirmation x) \<and> \<not> (\<forall>x. blessedAtConfirmation x \<longrightarrow> \<not> meritsAtConfirmation x)"
  using assms by metis

lemma causal_priority_can_be_asserted_at_a_common_instant_without_putting_either_that_merit_or_the_later_service_before_confirmation:
  fixes merit reward ministry :: "'time"
    and instant :: "'time \<Rightarrow> nat"
    and grounds :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes simultaneous: "instant merit = instant reward"
    and afterward: "instant reward < instant ministry"
    and reason: "grounds merit reward"
  shows "(grounds merit reward \<and> \<not> instant merit < instant reward) \<and> (instant reward < instant ministry \<and> \<not> instant ministry < instant reward) \<and> \<not> (\<forall>x y. grounds x y \<longrightarrow> instant x < instant y)"
proof -
 note temporal = a_reward_given_before_later_service_is_not_temporally_earned_by_that_service[where eventTime="instant reward" and meritTime="instant merit" and laterService="instant ministry", OF simultaneous afterward]
 show ?thesis using temporal afterward reason by blast
qed

lemma the_soldiers_later_service_and_the_angels_later_joy_give_different_objects_to_the_two_accounts_of_reward:
  fixes ministry :: "'act"
    and essential addedJoy :: "'good"
    and possessedBefore earnedInPreferred earnedInCommentary :: "'act \<Rightarrow> 'good \<Rightarrow> bool"
  assumes gift: "possessedBefore ministry essential"
    and master: "earnedInPreferred ministry essential"
    and limit: "\<forall>x g. possessedBefore x g \<longrightarrow> g = essential \<longrightarrow> \<not> earnedInCommentary x g"
    and fruit: "earnedInCommentary ministry addedJoy"
  shows "(possessedBefore ministry essential \<and> earnedInPreferred ministry essential \<and> \<not> earnedInCommentary ministry essential) \<and> addedJoy \<noteq> essential \<and> \<not> (\<forall>x g. earnedInPreferred x g \<longleftrightarrow> earnedInCommentary x g)"
  using assms by metis

lemma the_opening_comparison_places_every_angel_at_or_below_lucifer_and_any_distinct_equal_among_those_who_stood:
  fixes lucifer :: "'angel"
    and rank :: "'angel \<Rightarrow> nat"
    and stood :: "'angel \<Rightarrow> bool"
  assumes fallen: "\<forall>x. \<not> stood x \<longrightarrow> x \<noteq> lucifer \<longrightarrow> rank x < rank lucifer"
    and steadfast: "\<forall>x. stood x \<longrightarrow> \<not> rank lucifer < rank x"
  shows "(\<forall>x. rank x \<le> rank lucifer) \<and> (\<forall>x. x \<noteq> lucifer \<longrightarrow> rank x = rank lucifer \<longrightarrow> stood x)"
proof -
 have bound: "\<forall>x. rank x \<le> rank lucifer"
   using fallen steadfast by (metis le_refl not_le_imp_less less_asym)
 have equal: "\<forall>x. x \<noteq> lucifer \<longrightarrow> rank x = rank lucifer \<longrightarrow> stood x"
   using fallen by (metis less_irrefl_nat)
 show ?thesis using bound equal by blast
qed

lemma the_seal_of_likeness_expresses_natural_excellence_even_in_one_who_fails_to_imitate_god_in_will:
  fixes angel human :: "'bearer"
    and subtlety image :: "'bearer \<Rightarrow> nat"
    and seeksPower imitates :: "'bearer \<Rightarrow> bool"
  assumes nature: "subtlety human < subtlety angel"
    and expression: "\<forall>x y. subtlety x < subtlety y \<longrightarrow> image x < image y"
    and ambition: "seeksPower angel"
    and distinction: "\<forall>x. seeksPower x \<longrightarrow> \<not> imitates x"
  shows "(image human < image angel \<and> \<not> imitates angel) \<and> \<not> (\<forall>x. image human < image x \<longrightarrow> imitates x)"
  using assms by metis

lemma the_stones_read_as_all_the_angelic_hosts_extend_the_strict_comparison_to_every_other_angel:
  fixes lucifer :: "'angel"
    and rank :: "'angel \<Rightarrow> nat"
    and inHost :: "'angel \<Rightarrow> 'host \<Rightarrow> bool"
    and signifies :: "'stone \<Rightarrow> 'host \<Rightarrow> bool"
    and beneath :: "'host \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes orders: "\<forall>x. x \<noteq> lucifer \<longrightarrow> (\<exists>h. inHost x h)"
    and stones: "\<forall>h. \<exists>s. signifies s h"
    and covering: "\<forall>s h. signifies s h \<longrightarrow> beneath h lucifer"
    and comparison: "\<forall>x h. x \<noteq> lucifer \<longrightarrow> inHost x h \<longrightarrow> beneath h lucifer \<longrightarrow> rank x < rank lucifer"
  shows "(\<forall>x. x \<noteq> lucifer \<longrightarrow> rank x < rank lucifer) \<and> (\<forall>x. rank x = rank lucifer \<longrightarrow> x = lucifer)"
proof -
 have strict: "\<forall>x. x \<noteq> lucifer \<longrightarrow> rank x < rank lucifer"
   using orders stones covering comparison by metis
 show ?thesis using strict by (metis less_irrefl_nat)
qed

lemma primacy_of_order_in_the_reading_of_job_does_not_require_that_the_first_angel_was_created_at_an_earlier_instant:
  fixes lucifer other :: "'angel"
    and rank created :: "'angel \<Rightarrow> nat"
  assumes otherAngel: "other \<noteq> lucifer"
    and preeminence: "\<forall>x. x \<noteq> lucifer \<longrightarrow> rank x < rank lucifer"
    and commonOrigin: "created lucifer = created other"
  shows "(rank other < rank lucifer \<and> \<not> created lucifer < created other) \<and> \<not> (\<forall>x y. rank y < rank x \<longrightarrow> created x < created y)"
proof -
 have higher: "rank other < rank lucifer" using preeminence otherAngel by blast
 have together: "\<not> created lucifer < created other" using commonOrigin by simp
 show ?thesis using higher together by blast
qed

lemma the_three_present_orders_attest_distinct_superiors_and_subjects_without_perpetuating_any_case_of_peer_rule:
  fixes fallen :: "'order"
    and present final :: "'stage"
    and kind :: "'person \<Rightarrow> 'order"
    and governs :: "'stage \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes instances: "\<forall>k. \<exists>x y. kind x = k \<and> kind y = k \<and> governs present x y"
    and strict: "\<forall>x. \<not> governs present x x"
    and peerEnd: "\<forall>x y. kind x = kind y \<longrightarrow> \<not> governs final x y"
  shows "(\<forall>k. \<exists>x y. kind x = k \<and> kind y = k \<and> x \<noteq> y \<and> governs present x y \<and> \<not> governs final x y) \<and> present \<noteq> final \<and> \<not> (\<forall>x y. governs present x y \<longrightarrow> governs final x y) \<and> (\<forall>x y. governs final x y \<longrightarrow> kind x \<noteq> kind y)"
proof -
 have change: "\<forall>k. \<exists>x y. kind x = k \<and> kind y = k \<and> x \<noteq> y \<and> governs present x y \<and> \<not> governs final x y" using instances strict peerEnd by metis
 obtain x y where step: "governs present x y" "\<not> governs final x y" using change[rule_format, of fallen] by blast
 show ?thesis using change step peerEnd by blast
qed

end
