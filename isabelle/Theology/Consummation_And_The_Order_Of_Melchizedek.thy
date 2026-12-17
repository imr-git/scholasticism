theory Consummation_And_The_Order_Of_Melchizedek
  imports Expiation_And_The_Priests_Prayer
begin

lemma the_absence_of_future_fault_leaves_open_dependence_on_the_lamb_for_glory:
  fixes saint :: "'person"
    and guilty needsPardon illumined dependsForGlory :: "'person \<Rightarrow> bool"
  assumes isaiah: "\<not> guilty saint"
    and pardon: "(\<forall> p. needsPardon p \<longrightarrow> guilty p)"
    and lamp: "illumined saint"
    and consummation: "(\<forall> p. illumined p \<longrightarrow> dependsForGlory p)"
  shows "(\<not> needsPardon saint \<and> dependsForGlory saint) \<and> \<not> ((\<forall> p. dependsForGlory p \<longrightarrow> needsPardon p))"
using assms by blast

lemma a_single_temporal_offering_can_ground_an_effect_at_every_later_stage:
  "\<exists>offered attained :: nat \<Rightarrow> bool. (\<exists>!t. offered t) \<and> (\<forall>t. 0<t \<longrightarrow> attained t) \<and> \<not> (\<forall>t. attained t \<longrightarrow> offered t)"
proof -
  obtain offered attained :: "nat \<Rightarrow> bool" where one: "\<exists>t. offered t \<and> (\<forall>u. offered u \<longrightarrow> u=t)"
    and later: "\<forall>t. 0<t \<longrightarrow> attained t" and n: "\<not> offered 1" and present: "attained 1"
    using an_oblation_once_made_can_have_an_enduring_consummation by blast
  have unique: "\<exists>!t. offered t" using one by blast
  have counter: "\<not> (\<forall>t. attained t \<longrightarrow> offered t)" using n present by blast
  from unique later counter show ?thesis by blast
qed

lemma the_entry_into_the_sanctuary_distinguishes_offering_from_the_way_opened_to_others:
  fixes sacrifice entry :: "'rite"
    and outside inside :: "'place"
    and whereAt :: "'rite \<Rightarrow> 'place"
    and opensWay :: "'rite \<Rightarrow> bool"
  assumes oblation: "whereAt sacrifice = outside"
    and sanctuary: "whereAt entry = inside"
    and distinct: "outside \<noteq> inside"
    and access: "opensWay entry"
  shows "sacrifice \<noteq> entry \<and> ((\<exists> x. whereAt x = inside \<and> opensWay x))"
using assms by auto

lemma one_entry_in_each_year_is_compatible_with_many_entries_across_years:
  fixes entry :: "nat \<Rightarrow> 'event"
    and year :: "'event \<Rightarrow> nat"
  assumes calendar: "(\<forall> n. year (entry n) = n)"
  shows "((\<forall> n m. entry n = entry m \<longrightarrow> n = m)) \<and> entry 0 \<noteq> entry 1"
proof -
  have inj: "\<And>n m. entry n = entry m \<Longrightarrow> n = m"
  proof -
    fix n m assume eq: "entry n = entry m"
    have "year (entry n) = year (entry m)" using eq by simp
    then show "n=m" using calendar by simp
  qed
  then have distinct: "entry 0 \<noteq> entry 1" by auto
  with inj show ?thesis by blast
qed

lemma naming_an_order_after_a_figure_does_not_subordinate_the_fulfilment_to_that_figure:
  fixes christ melchizedek levi :: "'person"
    and namedAfter figuresOver subordinate :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes psalm: "namedAfter christ melchizedek"
    and sign: "figuresOver melchizedek levi"
    and source: "\<not> subordinate christ melchizedek"
  shows "(namedAfter christ melchizedek \<and> figuresOver melchizedek levi) \<and> \<not> ((\<forall> p q. namedAfter p q \<longrightarrow> subordinate p q))"
using assms by blast

lemma abrahams_tithe_yields_levitical_precedence_only_under_the_rule_of_ancestral_representation:
  fixes abraham levi melchizedek :: "'person"
    and tithes descends figuredTithe precedes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes payment: "tithes abraham melchizedek"
    and line: "descends levi abraham"
    and solidarity: "(\<forall> x p r. descends x p \<longrightarrow> tithes p r \<longrightarrow> figuredTithe x r)"
    and office: "(\<forall> p r. figuredTithe p r \<longrightarrow> precedes r p)"
    and asymmetric: "(\<forall> p q. precedes p q \<longrightarrow> \<not> precedes q p)"
  shows "figuredTithe levi melchizedek \<and> precedes melchizedek levi \<and> \<not> precedes levi melchizedek"
proof -
  have both: "figuredTithe levi melchizedek \<and> precedes melchizedek levi"
    by (rule the_tithe_figures_precedence_over_the_levitical_priesthood[where abraham=abraham and levi=levi and melchizedek=melchizedek and tithes=tithes and descends=descends and figured_tithe=figuredTithe and precedes=precedes]; use payment line solidarity office in blast)
  then show ?thesis using asymmetric by blast
qed

lemma the_two_priestly_figures_reverse_order_when_the_aspect_of_comparison_changes:
  fixes legal breadWine :: "'figure"
    and oblation communion :: "'aspect"
    and clearer :: "'aspect \<Rightarrow> 'figure \<Rightarrow> 'figure \<Rightarrow> bool"
  assumes blood: "clearer oblation legal breadWine"
    and sharing: "clearer communion breadWine legal"
    and asymmetric: "(\<forall> a x y. clearer a x y \<longrightarrow> \<not> clearer a y x)"
  shows "oblation \<noteq> communion \<and> \<not> ((\<forall> a. clearer a legal breadWine)) \<and> \<not> ((\<forall> a. clearer a breadWine legal))"
proof -
  have n: "\<not> clearer communion legal breadWine" using asymmetric sharing by blast
  have m: "\<not> clearer oblation breadWine legal" using asymmetric blood by blast
  have diff: "oblation \<noteq> communion" using n blood by auto
  then show ?thesis using n m by blast
qed

lemma silence_about_parentage_does_not_identify_the_historical_priest_with_the_eternal_son:
  fixes historical son :: "'person"
    and recorded hasBeginning :: "'person \<Rightarrow> bool"
    and resembles :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes silence: "\<not> recorded historical"
    and created: "hasBeginning historical"
    and eternity: "\<not> hasBeginning son"
    and figure: "resembles historical son"
  shows "(\<not> recorded historical \<and> resembles historical son) \<and> historical \<noteq> son \<and> \<not> ((\<forall> p. \<not> recorded p \<longrightarrow> \<not> hasBeginning p))"
proof -
  have different: "historical \<noteq> son" using created eternity by auto
  from different silence created figure show ?thesis by blast
qed

lemma an_interval_without_a_new_exercise_of_the_human_office_does_not_interrupt_the_oblations_effect:
  fixes offeringTime interval :: "'time"
    and offered attained :: "'time \<Rightarrow> bool"
    and efficaciousAt :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes made: "offered offeringTime"
    and distinct: "offeringTime \<noteq> interval"
    and onlyOnce: "(\<forall> t. offered t \<longrightarrow> t = offeringTime)"
    and remains: "efficaciousAt offeringTime interval"
    and participation: "(\<forall> s t. offered s \<longrightarrow> efficaciousAt s t \<longrightarrow> attained t)"
  shows "(attained interval \<and> \<not> offered interval) \<and> \<not> ((\<forall> t. attained t \<longrightarrow> offered t))"
proof -
  have benefit: "attained interval" using made remains participation by blast
  have no: "\<not> offered interval" using onlyOnce distinct by auto
  with benefit show ?thesis by blast
qed

lemma the_two_nativities_supply_different_grounds_for_the_parental_descriptions_of_the_son:
  fixes earth heaven :: "'order"
    and hasFather hasMother :: "'order \<Rightarrow> bool"
  assumes earthly: "hasMother earth \<and> \<not> hasFather earth"
    and eternal: "hasFather heaven \<and> \<not> hasMother heaven"
  shows "earth \<noteq> heaven \<and> \<not> ((\<forall> k. \<not> hasFather k)) \<and> \<not> ((\<forall> k. \<not> hasMother k))"
proof -
  have separate: "earth \<noteq> heaven" using earthly eternal by auto
  then show ?thesis using earthly eternal by blast
qed

end
