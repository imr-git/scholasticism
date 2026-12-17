theory Aquinas_ThePlanInTheMindAndTheOrderAmongItsInstruments
  imports Aquinas_TheDiggersTreasureAndTheProvidenceOfTheMeeting
begin

lemma naming_the_will_of_the_source_as_fate_would_locate_it_in_god_only_under_that_particular_use_of_the_name:
  fixes will order :: "'entity"
    and divine inheresInThings named :: "'entity \<Rightarrow> bool"
  assumes "divine will \<and> named will"
    "inheresInThings order \<and> named order"
    "\<not> divine order"
  shows "(named will \<and> named order \<and> will \<noteq> order) \<and> \<not> (\<forall> x. named x \<longrightarrow> divine x)"
  using assms by metis

lemma one_universal_cause_ordering_an_incidental_meeting_does_not_remove_the_several_causes_that_execute_the_order:
  fixes governor left right :: "'cause"
    and orders executes :: "'cause \<Rightarrow> bool"
  assumes "orders governor"
    "executes left \<and> \<not> orders left"
    "executes right \<and> left \<noteq> right"
  shows "(orders governor \<and> governor \<noteq> left \<and> executes left \<and> executes right) \<and> \<not> (\<forall> x. executes x \<longrightarrow> orders x)"
  using assms by metis

lemma one_common_order_can_stand_in_distinct_relations_to_created_members_without_multiplying_the_source:
  fixes left right :: "'cause"
    and first :: "'source"
    and sourceOf :: "'cause \<Rightarrow> 'source"
  assumes "left \<noteq> right"
    "sourceOf left = first \<and> sourceOf right = first"
  shows "(left \<noteq> right \<and> sourceOf left = sourceOf right) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> sourceOf x \<noteq> sourceOf y)"
  using assms by metis

lemma boethiuss_definition_identifies_the_created_location_by_identifying_what_carries_the_disposition:
  fixes arrangement :: "'order"
    and mobile :: "'subject \<Rightarrow> bool"
    and inSubject :: "'order \<Rightarrow> 'subject \<Rightarrow> bool"
    and fate :: "'order \<Rightarrow> bool"
  assumes "fate arrangement"
    "\<forall> orderItem. fate orderItem \<longrightarrow> (\<exists> x. mobile x \<and> inSubject orderItem x)"
  shows "(\<exists> x. mobile x \<and> inSubject arrangement x) \<and> \<not> (\<forall> x. mobile x \<longrightarrow> \<not> inSubject arrangement x)"
  using assms by blast

lemma one_provided_effect_can_be_related_to_its_planning_source_and_to_the_distinct_created_series_that_executes_it:
  fixes god instrument :: "'agent"
    and event :: "'effect"
    and plans :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
    and mediated underFate :: "'effect \<Rightarrow> bool"
  assumes "plans god event"
    "mediated event"
    "\<forall> e. plans god e \<longrightarrow> mediated e \<longrightarrow> underFate e"
    "\<not> plans instrument event"
  shows "(plans god event \<and> underFate event \<and> god \<noteq> instrument) \<and> \<not> (\<forall> x. underFate event \<longrightarrow> plans x event)"
  using one_planned_effect_can_have_a_created_order_of_execution[where god=god and effect=event and plans=plans and throughCreatedSeries=mediated and underFate=underFate, OF assms(1-3)] assms(4) by metis

lemma causing_the_order_of_secondary_causes_and_being_that_order_distinguish_the_two_uses_of_the_name_fate:
  fixes source series :: "'entity"
    and causes :: "'entity \<Rightarrow> 'entity \<Rightarrow> bool"
    and essential causalName :: "'entity \<Rightarrow> bool"
  assumes "essential series \<and> \<not> essential source"
    "causes source series"
    "\<forall> x y. causes x y \<longrightarrow> essential y \<longrightarrow> causalName x"
  shows "(causalName source \<and> essential series \<and> source \<noteq> series) \<and> \<not> (\<forall> x. causalName x \<longrightarrow> essential x)"
  using assms by metis

lemma a_series_can_be_described_as_causal_through_the_ordered_causes_that_act_in_it:
  fixes tool :: "'cause"
    and course :: "'series"
    and result :: "'effect"
    and member :: "'cause \<Rightarrow> 'series \<Rightarrow> bool"
    and produces :: "'cause \<Rightarrow> 'effect \<Rightarrow> bool"
    and throughSeries :: "'series \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "member tool course"
    "produces tool result"
    "\<forall> s e. throughSeries s e \<longleftrightarrow> (\<exists> c. member c s \<and> produces c e)"
  shows "throughSeries course result \<and> (\<exists> c. member c course \<and> produces c result)"
  using assms by blast

lemma one_army_under_one_commander_can_include_different_orders_of_office_among_its_members:
  fixes first second :: "'unit"
    and commander :: "'authority"
    and under :: "'unit \<Rightarrow> 'authority"
    and post :: "'unit \<Rightarrow> 'office"
  assumes "under first = commander \<and> under second = commander"
    "post first \<noteq> post second"
  shows "(under first = under second \<and> post first \<noteq> post second \<and> first \<noteq> second) \<and> \<not> (\<forall> x y. under x = under y \<longrightarrow> post x = post y)"
  using assms by metis

end
