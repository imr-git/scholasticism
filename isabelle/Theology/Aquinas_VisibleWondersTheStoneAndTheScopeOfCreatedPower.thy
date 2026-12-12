theory Aquinas_VisibleWondersTheStoneAndTheScopeOfCreatedPower
  imports Aquinas_LocalMotionAndTheApplicationOfBodilyCauses
begin

lemma a_sign_frequently_worked_through_a_named_order_does_not_identify_its_ministers_as_the_principal_agents:
  fixes minister god :: "'agent"
    and sign :: "'event"
    and through principal :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "through minister sign"
    "principal god sign"
    "\<forall> x e. principal x e \<longrightarrow> x = god"
    "minister \<noteq> god"
  shows "(through minister sign \<and> principal god sign \<and> \<not> principal minister sign) \<and> \<not> (\<forall> a e. through a e \<longrightarrow> principal a e)"
  using assms by metis

lemma a_similar_visible_result_can_be_sought_by_private_pact_or_under_public_authority_without_equating_the_two_titles:
  fixes pact prayer misuse :: "'act"
    and seen :: "'act \<Rightarrow> 'appearance"
    and warrant :: "'act \<Rightarrow> 'title"
  assumes "seen pact = seen prayer"
    "warrant pact \<noteq> warrant prayer"
    "warrant misuse \<noteq> warrant prayer"
  shows "(pact \<noteq> prayer \<and> misuse \<noteq> prayer) \<and> \<not> (\<forall> a b. seen a = seen b \<longrightarrow> warrant a = warrant b)"
  using assms by metis

lemma a_possible_visible_cure_does_not_specify_the_mode_in_which_a_lower_power_could_reach_it:
  fixes cure :: "'work"
    and naturalKind usualMode exceedsManner exceedsKind visiblyPossible :: "'work \<Rightarrow> bool"
  assumes "naturalKind cure"
    "\<not> usualMode cure"
    "\<forall> x. naturalKind x \<longrightarrow> \<not> usualMode x \<longrightarrow> exceedsManner x"
    "\<forall> x. exceedsKind x \<longrightarrow> \<not> naturalKind x"
    "visiblyPossible cure"
  shows "(visiblyPossible cure \<and> exceedsManner cure \<and> \<not> exceedsKind cure) \<and> \<not> (\<forall> e. visiblyPossible e \<longrightarrow> usualMode e)"
  using the_cure_from_fever_can_exceed_ordinary_nature_in_manner_without_becoming_an_effect_unavailable_in_kind[where cure=cure and naturalKind=naturalKind and usualMode=usualMode and exceedsManner=exceedsManner and exceedsKind=exceedsKind, OF assms(1-4)] assms(2,5) by blast

lemma surpassing_a_bodily_agents_scope_implies_a_miracle_only_if_bodily_causes_exhaust_created_power:
  fixes motion :: "'event"
    and bodily spiritual createdOrder :: "'event \<Rightarrow> bool"
  assumes "\<not> bodily motion"
    "spiritual motion"
    "\<forall> e. spiritual e \<longrightarrow> createdOrder e"
  shows "(createdOrder motion \<and> \<not> bodily motion) \<and> \<not> (\<forall> e. createdOrder e \<longrightarrow> bodily e)"
  using assms by blast

lemma the_psalms_exclusive_ascription_of_great_wonders_to_god_rules_out_a_second_independent_worker_of_such_a_wonder:
  fixes god angel :: "'agent"
    and work :: "'event"
    and great :: "'event \<Rightarrow> bool"
    and independently :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "great work \<and> independently god work"
    "\<forall> e a. great e \<longrightarrow> independently a e \<longrightarrow> a = god"
    "angel \<noteq> god"
  shows "(independently god work \<and> \<not> independently angel work) \<and> (\<forall> a. independently a work \<longrightarrow> a = god)"
  using assms by blast

lemma throwing_a_stone_upward_exceeds_the_stones_own_tendency_without_leaving_the_order_of_created_nature:
  fixes thrower :: "'agent"
    and upward :: "'event"
    and own :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
    and creature :: "'agent \<Rightarrow> bool"
    and inCreatedOrder strict accordingToStone :: "'event \<Rightarrow> bool"
  assumes "creature thrower"
    "own thrower upward"
    "\<forall> x e. creature x \<longrightarrow> own x e \<longrightarrow> inCreatedOrder e"
    "\<forall> e. strict e \<longrightarrow> \<not> inCreatedOrder e"
    "\<not> accordingToStone upward"
  shows "(\<not> accordingToStone upward \<and> inCreatedOrder upward \<and> \<not> strict upward) \<and> \<not> (\<forall> e. \<not> accordingToStone e \<longrightarrow> strict e)"
  using what_a_creature_does_by_its_own_power_is_within_created_nature[where angel=thrower and wonder=upward and performsByOwnPower=own and creature=creature and withinCreatedOrder=inCreatedOrder and strictMiracle=strict, OF assms(1-4)] assms by blast

lemma the_exclusion_of_each_creature_as_principal_cause_identifies_the_agent_on_the_creator_creature_division:
  fixes god agent :: "'agent"
    and wonder :: "'event"
    and created :: "'agent \<Rightarrow> bool"
    and own :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
    and inCreatedOrder :: "'event \<Rightarrow> bool"
  assumes "\<forall> a. a \<noteq> god \<longrightarrow> created a"
    "own agent wonder"
    "\<forall> a e. created a \<longrightarrow> own a e \<longrightarrow> inCreatedOrder e"
    "\<not> inCreatedOrder wonder"
  shows "agent = god \<and> own god wonder"
  using assms by metis

lemma the_saint_whose_desire_is_answered_and_the_angel_gathering_dust_can_both_be_associated_with_a_work_of_which_god_is_principal:
  fixes god angel saint :: "'agent"
    and gathers raises answered associated :: "'agent \<Rightarrow> bool"
  assumes "gathers angel"
    "raises god"
    "\<forall> a. raises a \<longrightarrow> a = god"
    "angel \<noteq> god"
    "answered saint \<and> saint \<noteq> god"
    "\<forall> a. answered a \<longrightarrow> associated a"
    "\<forall> a. gathers a \<longrightarrow> associated a"
  shows "(associated saint \<and> \<not> raises saint) \<and> (associated angel \<and> \<not> raises angel) \<and> raises god"
  using gathering_the_dust_at_resurrection_and_restoring_life_assign_different_acts_to_the_respective_agents[where angel=angel and god=god and gathers=gathers and raises=raises, OF assms(1-4)] assms(3,5-7) by blast

lemma an_effect_surprising_to_every_present_witness_can_belong_to_an_unknown_created_power:
  fixes wonder :: "'event"
    and present :: "'person \<Rightarrow> bool"
    and understands :: "'person \<Rightarrow> 'event \<Rightarrow> bool"
    and inCreatedOrder surprising strict :: "'event \<Rightarrow> bool"
  assumes "\<forall> p. present p \<longrightarrow> \<not> understands p wonder"
    "inCreatedOrder wonder"
    "(\<forall> p. present p \<longrightarrow> \<not> understands p wonder) \<longrightarrow> surprising wonder"
    "\<forall> e. strict e \<longrightarrow> \<not> inCreatedOrder e"
  shows "(surprising wonder \<and> \<not> strict wonder) \<and> \<not> (\<forall> e. (\<forall> p. present p \<longrightarrow> \<not> understands p e) \<longrightarrow> \<not> inCreatedOrder e)"
  using ignorance_of_a_secondary_cause_even_by_every_present_witness_does_not_establish_a_cause_hidden_by_its_nature[where eclipse=wonder and present=present and understands=understands and withinCreated=inCreatedOrder, OF assms(1-2)] assms by blast

lemma using_an_authorized_sign_can_obtain_a_response_without_establishing_the_users_justice_or_success_in_every_case:
  fixes badge sons :: "'use"
    and publicSign effective upright :: "'use \<Rightarrow> bool"
  assumes "publicSign badge \<and> effective badge \<and> \<not> upright badge"
    "publicSign sons \<and> \<not> effective sons"
  shows "(\<not> (\<forall> x. publicSign x \<longrightarrow> effective x \<longrightarrow> upright x)) \<and> (\<not> (\<forall> x. publicSign x \<longrightarrow> effective x)) \<and> badge \<noteq> sons"
  using assms by metis

lemma the_ministers_local_application_of_seeds_accounts_for_a_visible_change_within_the_created_order:
  fixes parent farming angel :: "'act"
    and uses :: "'act \<Rightarrow> 'seed \<Rightarrow> bool"
    and helps creates moves naturalRoute :: "'act \<Rightarrow> bool"
  assumes "\<exists> s. uses parent s"
    "\<exists> s. uses farming s"
    "\<exists> s. uses angel s"
    "\<forall> x s. uses x s \<longrightarrow> helps x"
    "\<forall> x. creates x \<longrightarrow> (\<forall> s. \<not> uses x s)"
    "\<forall> s. uses angel s \<longrightarrow> moves angel"
    "\<forall> x. helps x \<longrightarrow> moves x \<longrightarrow> naturalRoute x"
  shows "(moves angel \<and> helps angel \<and> naturalRoute angel) \<and> \<not> creates angel"
  using bringing_existing_seeds_to_the_right_place_supplies_locomotion_without_making_the_minister_the_creator_of_the_seeds[where parent=parent and farming=farming and angel=angel and uses=uses and helps=helps and creates=creates and moves=moves, OF assms(1-6)] assms(7) by blast

lemma exceeding_the_scope_of_bodies_can_be_true_of_an_effect_which_fails_the_stricter_test_of_exceeding_all_creation:
  fixes caseGiven :: "'event"
    and bodily angelic createdOrder strict :: "'event \<Rightarrow> bool"
  assumes "\<not> bodily caseGiven"
    "angelic caseGiven"
    "\<forall> e. bodily e \<longrightarrow> createdOrder e"
    "\<forall> e. angelic e \<longrightarrow> createdOrder e"
    "\<forall> e. strict e \<longrightarrow> \<not> createdOrder e"
  shows "(\<forall> e. bodily e \<longrightarrow> createdOrder e) \<and> (\<exists> e. createdOrder e \<and> \<not> bodily e) \<and> \<not> (\<forall> e. \<not> bodily e \<longrightarrow> strict e)"
  using assms by blast

end
