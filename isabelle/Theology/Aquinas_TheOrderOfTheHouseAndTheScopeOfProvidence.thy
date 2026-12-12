theory Aquinas_TheOrderOfTheHouseAndTheScopeOfProvidence
  imports Aquinas_TheSiteOfFormationAndTheDwellingReceivedAsAGift
begin

lemma lack_of_knowledge_in_a_natural_agent_excludes_its_conscious_selection_of_the_end_without_excluding_direction_toward_it:
  fixes agent instrument :: "'being"
    and knows selects directed :: "'being \<Rightarrow> bool"
  assumes "knows agent \<and> \<not> knows instrument"
    "directed instrument"
    "\<forall> p. selects p \<longrightarrow> knows p"
  shows "(directed instrument \<and> \<not> selects instrument) \<and> \<not> (\<forall> p. directed p \<longrightarrow> knows p)"
  using assms by blast

lemma stability_of_a_whole_with_respect_to_place_need_not_imply_that_its_members_have_no_operation:
  fixes world member :: "'thing"
    and partOf :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and changesPlace operates :: "'thing \<Rightarrow> bool"
  assumes "\<not> changesPlace world"
    "partOf member world"
    "operates member"
  shows "(\<not> changesPlace world \<and> (\<exists> p. partOf p world \<and> operates p)) \<and> \<not> (\<forall> w. \<not> changesPlace w \<longrightarrow> (\<forall> p. partOf p w \<longrightarrow> \<not> operates p))"
  using assms by blast

lemma being_determined_to_one_operation_does_not_exclude_dependence_on_the_source_of_that_determination:
  fixes body :: "'subject"
    and hasDisposition determined dependent :: "'subject \<Rightarrow> bool"
  assumes "hasDisposition body"
    "\<forall> x. hasDisposition x \<longrightarrow> determined x"
    "\<forall> x. hasDisposition x \<longrightarrow> dependent x"
  shows "(determined body \<and> dependent body) \<and> \<not> (\<forall> x. determined x \<longrightarrow> \<not> dependent x)"
  using assms by blast

lemma the_boats_governance_in_wisdom_and_boethiuss_world_order_differ_in_scope_until_a_universal_premise_is_supplied:
  fixes vessel world :: "'thing"
    and member :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and guided :: "'thing \<Rightarrow> bool"
  assumes "guided vessel"
    "guided world"
    "\<forall> p. member p world \<longrightarrow> guided world \<longrightarrow> guided p"
  shows "(\<exists> p. guided p) \<and> (\<forall> p. member p world \<longrightarrow> guided p) \<and> guided vessel"
  using assms by blast

lemma the_ordered_house_analogy_reaches_regular_nature_only_through_a_further_premise_about_what_chance_can_explain:
  fixes house nature :: "'system"
    and ordered fortuitous directed :: "'system \<Rightarrow> bool"
  assumes "ordered house \<and> directed house"
    "ordered nature"
    "\<forall> s. ordered s \<longrightarrow> (fortuitous s \<or> directed s)"
    "\<not> fortuitous nature"
  shows "(directed house \<and> directed nature) \<and> \<not> (\<forall> s. ordered s \<longrightarrow> fortuitous s)"
  using assms by blast

lemma aristotles_subterranean_observers_supply_a_different_comparison_from_cleanthess_house_although_each_reaches_a_governing_intelligence:
  fixes stoic peripatetic :: "'account"
    and institutionalExample firstView concludes :: "'account \<Rightarrow> bool"
  assumes "institutionalExample stoic \<and> concludes stoic"
    "firstView peripatetic \<and> \<not> institutionalExample peripatetic \<and> concludes peripatetic"
  shows "(concludes stoic \<and> concludes peripatetic) \<and> stoic \<noteq> peripatetic \<and> \<not> (\<forall> r. concludes r \<longrightarrow> institutionalExample r)"
  using assms by blast

lemma a_good_cause_of_existence_directs_its_effect_to_completion_given_the_additional_principle_that_the_best_agent_leads_its_creation_to_its_end:
  fixes created byGood broughtToEnd governed :: "'thing \<Rightarrow> bool"
  assumes "\<forall> x. created x \<longrightarrow> byGood x"
    "\<forall> x. byGood x \<longrightarrow> broughtToEnd x"
    "\<forall> x. broughtToEnd x \<longrightarrow> governed x"
  shows "(\<forall> x. created x \<longrightarrow> governed x) \<and> \<not> (\<exists> x. created x \<and> \<not> broughtToEnd x)"
  using creation_by_the_highest_good_entails_direction_to_completion[where producedByGood=byGood and orderedToCompletion=broughtToEnd and governed=governed] assms by blast

lemma the_direction_of_a_noncognitive_natural_order_by_one_intelligence_depends_on_the_union_of_its_members_in_one_order:
  fixes nature :: "'being \<Rightarrow> bool"
    and order :: "'being"
    and knows regular purposive :: "'being \<Rightarrow> bool"
    and directs member :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "\<not> knows order"
    "regular order"
    "\<forall> p. regular p \<longrightarrow> purposive p"
    "\<forall> p. \<not> knows p \<longrightarrow> purposive p \<longrightarrow> (\<exists> d. knows d \<and> directs d p)"
    "\<forall> p. nature p \<longrightarrow> member p order"
    "\<forall> d p. directs d order \<longrightarrow> member p order \<longrightarrow> directs d p"
  shows "(\<exists> d. knows d \<and> (\<forall> p. nature p \<longrightarrow> directs d p)) \<and> (\<forall> p. nature p \<longrightarrow> (\<exists> d. knows d \<and> directs d p))"
  using fifth_way[where natural=nature and whole=order and knows=knows and regular=regular and purposive=purposive and directs=directs and member_of=member] assms by blast

lemma stability_in_existence_can_require_present_conservation_even_when_no_change_of_place_or_form_is_in_question:
  fixes thing :: "'thing"
    and participated existsNow dependent sourceActive stable :: "'thing \<Rightarrow> bool"
  assumes "participated thing"
    "existsNow thing"
    "\<forall> x. participated x \<longrightarrow> existsNow x \<longrightarrow> dependent x"
    "\<forall> x. dependent x \<longrightarrow> sourceActive x"
    "stable thing"
  shows "(stable thing \<and> sourceActive thing) \<and> \<not> (\<forall> x. stable x \<longrightarrow> \<not> dependent x)"
  using participated_existence_requires_continued_causation[where creature=thing and participates=participated and existsNow=existsNow and dependsNow=dependent and sourceActive=sourceActive, OF assms(1,2,3,4)] assms(1,2,3,5) by blast

lemma an_origin_without_preexisting_matter_alone_does_not_yield_the_claim_that_withdrawal_of_conservation_would_end_present_existence:
  fixes preservedCourse withdrawn :: "'course"
    and fromNothing persists receives :: "'course \<Rightarrow> bool"
  assumes "fromNothing preservedCourse \<and> fromNothing withdrawn"
    "persists preservedCourse"
    "\<not> receives withdrawn"
    "\<forall> h. persists h \<longrightarrow> receives h"
  shows "(fromNothing preservedCourse \<and> fromNothing withdrawn) \<and> (persists preservedCourse \<and> \<not> persists withdrawn) \<and> \<not> (\<forall> h. fromNothing h \<longrightarrow> persists h)"
  using assms by blast

lemma an_impressed_determination_can_be_intrinsic_to_a_natural_creature_even_though_the_artificial_direction_in_the_comparison_is_extrinsic:
  fixes natural instrument :: "'thing"
    and received intrinsic imposed :: "'thing \<Rightarrow> bool"
  assumes "received natural \<and> received instrument"
    "intrinsic natural \<and> \<not> intrinsic instrument"
    "imposed instrument"
    "\<forall> x. intrinsic x \<longrightarrow> \<not> imposed x"
  shows "(received natural \<and> \<not> imposed natural) \<and> (received instrument \<and> imposed instrument) \<and> \<not> (\<forall> x. received x \<longrightarrow> imposed x)"
  using assms by blast

end
