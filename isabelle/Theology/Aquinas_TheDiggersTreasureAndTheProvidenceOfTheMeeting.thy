theory Aquinas_TheDiggersTreasureAndTheProvidenceOfTheMeeting
  imports Aquinas_TheInterruptionOfATendencyAndTheMeetingOfTwoCauses
begin

lemma the_star_coming_to_rest_over_the_child_cannot_be_used_as_if_the_child_had_followed_the_star_to_his_birth:
  fixes star child :: "'agent"
    and follows :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "follows star child"
    "\<forall> x y. follows x y \<longrightarrow> \<not> follows y x"
  shows "(follows star child \<and> \<not> follows child star \<and> star \<noteq> child) \<and> \<not> (\<forall> x y. follows x y \<longrightarrow> follows y x)"
  using assms by metis

lemma deriving_the_name_fate_from_what_has_been_spoken_before_only_excludes_chance_under_an_unqualified_sense_of_chance:
  fixes arranger worker :: "'agent"
    and meeting :: "'event"
    and foresees announces :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "announces arranger meeting"
    "\<forall> a e. announces a e \<longrightarrow> foresees a e"
    "\<not> foresees worker meeting"
  shows "(foresees arranger meeting \<and> \<not> foresees worker meeting \<and> arranger \<noteq> worker) \<and> \<not> (\<forall> x y e. announces x e \<longrightarrow> foresees y e)"
  using assms by metis

lemma boethiuss_definition_applies_to_an_existing_order_of_mobile_causes_when_such_an_order_has_been_given:
  fixes course :: "'order"
    and inMovables connects calledFate :: "'order \<Rightarrow> bool"
  assumes "inMovables course \<and> connects course"
    "\<forall> orderItem. calledFate orderItem \<longleftrightarrow> inMovables orderItem \<and> connects orderItem"
  shows "(\<exists> orderItem. calledFate orderItem \<and> inMovables orderItem) \<and> \<not> (\<forall> orderItem. \<not> calledFate orderItem)"
  using assms by blast

lemma the_master_can_intend_the_meeting_in_structuring_two_errands_while_each_servant_intends_only_their_own_errand:
  fixes master left right :: "'agent"
    and meeting :: "'event"
    and intends :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
    and arranges :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "arranges master left meeting \<and> arranges master right meeting"
    "\<forall> x y e. arranges x y e \<longrightarrow> intends x e"
    "\<not> intends left meeting \<and> \<not> intends right meeting"
  shows "(intends master meeting \<and> \<not> intends left meeting \<and> \<not> intends right meeting) \<and> master \<noteq> left \<and> master \<noteq> right"
  using an_encounter_unintended_by_the_servants_can_be_intended_by_the_master[where master=master and left=left and right=right and meeting=meeting and intends=intends and arranged=arranges, OF assms] by metis

lemma a_digger_can_find_an_unintended_treasure_where_an_informed_director_intended_the_intersection_of_two_descriptions:
  fixes director digger :: "'agent"
    and digging finding :: "'end"
    and intends knows :: "'agent \<Rightarrow> 'end \<Rightarrow> bool"
  assumes "intends digger digging \<and> \<not> intends digger finding"
    "knows director finding \<and> intends director finding"
  shows "(intends digger digging \<and> intends director finding \<and> director \<noteq> digger) \<and> digging \<noteq> finding \<and> \<not> (\<forall> a e. knows a e \<longrightarrow> intends digger e)"
  using assms by metis

lemma the_two_extreme_accounts_of_chance_and_birth_configurations_are_both_excluded_on_the_preceding_premises:
  fixes meeting choice :: "'event"
    and localChance provided voluntary starDetermined :: "'event \<Rightarrow> bool"
  assumes "localChance meeting \<and> provided meeting"
    "voluntary choice \<and> \<not> starDetermined choice"
  shows "\<not> (\<forall> e. localChance e \<longrightarrow> \<not> provided e) \<and> \<not> (\<forall> e. voluntary e \<longrightarrow> starDetermined e)"
  using assms by blast

lemma rejecting_the_astrological_sense_of_fate_is_compatible_with_recognizing_a_divinely_ordered_series_under_a_different_use_of_the_word:
  fixes astrological providential :: "'sense"
    and affirmed misunderstanding :: "'sense \<Rightarrow> bool"
  assumes "\<not> affirmed astrological \<and> affirmed providential"
    "misunderstanding astrological"
  shows "(affirmed providential \<and> misunderstanding astrological \<and> providential \<noteq> astrological) \<and> \<not> (\<forall> x y. affirmed x \<longrightarrow> affirmed y)"
  using assms by metis

lemma being_unforeseen_by_the_immediate_agent_is_compatible_with_the_universal_providence_invoked_against_absolute_chance:
  fixes discovery :: "'event"
    and locallyExpected provided absolutelyChancy :: "'event \<Rightarrow> bool"
  assumes "\<not> locallyExpected discovery"
    "\<forall> e. provided e"
    "\<forall> e. absolutelyChancy e \<longrightarrow> \<not> provided e"
  shows "(\<not> locallyExpected discovery \<and> provided discovery \<and> \<not> absolutelyChancy discovery) \<and> \<not> (\<forall> e. provided e \<longrightarrow> locallyExpected e)"
  using a_chance_event_for_the_particular_agent_can_still_belong_to_the_providence_under_which_augustine_denies_absolute_chance[where meeting=discovery and withinLocal=locallyExpected and provided=provided and absoluteChance=absolutelyChancy, OF assms] by blast

end
