theory Aquinas_ACompleteCauseAndTheAgentsWhoContribute
  imports Aquinas_OneFieldOfActionAndItsManyParts
begin

lemma the_failure_to_fill_space_removes_one_obstacle_to_colocation_but_does_not_by_itself_dispose_of_every_obstacle:
  fixes pair :: "'kind"
    and fills blocks canShare :: "'kind \<Rightarrow> bool"
  assumes "\<not> fills pair"
    "\<forall> c. blocks c \<longrightarrow> fills c"
    "\<forall> c. \<not> blocks c \<longrightarrow> canShare c"
  shows "\<not> blocks pair \<and> canShare pair"
  using assms by blast

lemma the_argument_from_the_more_dissimilar_pair_requires_monotonicity_of_colocation_in_respect_of_similarity:
  fixes mixed pair :: "'kind"
    and likeness :: "'kind \<Rightarrow> nat"
    and share :: "'kind \<Rightarrow> bool"
  assumes "share mixed"
    "likeness mixed < likeness pair"
    "\<forall> x y. share x \<longrightarrow> likeness x < likeness y \<longrightarrow> share y"
  shows "share pair \<and> mixed \<noteq> pair"
  using assms by (metis less_irrefl)

lemma bodily_affliction_and_the_souls_informing_the_body_would_imply_two_complete_spiritual_occupants_only_by_equating_their_causal_roles:
  fixes demon :: "'person"
    and patient :: "'kind"
    and reported affects indwells :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and creator :: "'person \<Rightarrow> bool"
  assumes "reported demon patient"
    "affects demon patient"
    "\<not> creator demon"
    "\<forall> x y. indwells x y \<longrightarrow> creator x"
  shows "(reported demon patient \<and> affects demon patient \<and> \<not> indwells demon patient) \<and> \<not> (\<forall> x y. affects x y \<longrightarrow> indwells x y)"
  using the_gospels_report_of_entry_into_a_person_does_not_itself_identify_substantial_entry_into_the_mind[where demon=demon and soul=patient and reportedEntry=reported and influences=affects and fillsSubstantially=indwells and creator=creator] assms by blast

lemma the_single_animating_soul_of_one_body_furnishes_an_analogy_only_if_definite_angelic_location_has_the_same_unifying_condition:
  fixes soul helper :: "'person"
    and body :: "'kind"
    and informs operates :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "informs soul body"
    "\<forall> x. informs x body \<longrightarrow> x = soul"
    "operates soul body \<and> operates helper body"
    "soul \<noteq> helper"
  shows "(informs soul body \<and> ((\<forall> x y. informs x body \<longrightarrow> informs y body \<longrightarrow> x = y) \<and> (\<exists> x y. operates x body \<and> operates y body \<and> x \<noteq> y))) \<and> \<not> informs helper body"
  using assms by metis

lemma two_complete_immediate_occupants_of_one_field_coincide_under_the_unity_of_its_proximate_cause:
  fixes assigned :: "'person"
    and place :: "'kind"
    and located complete :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and effect :: "'kind \<Rightarrow> 'kind"
  assumes "located assigned place"
    "\<forall> x p. located x p \<longrightarrow> complete x (effect p)"
    "\<forall> x y e. complete x e \<longrightarrow> complete y e \<longrightarrow> x = y"
  shows "(\<forall> x. located x place \<longrightarrow> x = assigned) \<and> (\<exists> x. located x place \<and> (\<forall> y. located y place \<longrightarrow> y = x))"
  using uniqueness_of_a_complete_immediate_cause[where sharesPlace=located and completeCause=complete and effectAt=effect] assms by metis

lemma two_distinct_sufficient_conditions_in_a_disjunction_show_why_uniqueness_is_a_metaphysical_premise:
  shows "(\<forall> p q::bool. (p \<longrightarrow> p \<or> q) \<and> (q \<longrightarrow> p \<or> q)) \<and> \<not> (\<forall> p q::bool. (p \<longrightarrow> p \<or> q) \<longrightarrow> (q \<longrightarrow> p \<or> q) \<longrightarrow> (p \<longleftrightarrow> q))"
  by blast

lemma the_pullers_collective_sufficiency_is_compatible_with_the_insufficiency_of_every_puller_taken_separately:
  fixes left right needed :: "nat"
  assumes "left < needed \<and> right < needed"
    "needed \<le> left + right"
  shows "(needed \<le> left + right \<and> \<not> needed \<le> left \<and> \<not> needed \<le> right) \<and> \<not> (\<forall> x y::nat. needed \<le> x + y \<longrightarrow> needed \<le> x \<or> needed \<le> y)"
  by (use assms in presburger)

lemma the_distinct_complete_spirits_cannot_share_the_field_on_a_causal_account_even_though_neither_fills_it_as_a_body:
  fixes a b :: "'person"
    and place :: "'kind"
    and located fills :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "a \<noteq> b"
    "\<not> fills a place \<and> \<not> fills b place"
    "\<forall> x y. located x place \<longrightarrow> located y place \<longrightarrow> x = y"
  shows "(\<not> (located a place \<and> located b place) \<and> (\<not> fills a place \<and> \<not> fills b place)) \<and> \<not> (\<not> (located a place \<and> located b place) \<longrightarrow> fills a place \<or> fills b place)"
  using assms by blast

lemma one_bodily_occupant_and_one_agent_present_by_power_are_compatible_with_uniqueness_in_each_mode:
  fixes body angel :: "'kind"
    and physical operative :: "'kind \<Rightarrow> bool"
  assumes "physical body \<and> operative angel"
    "body \<noteq> angel"
    "\<forall> x. operative x \<longrightarrow> x = angel"
  shows "(\<exists> x y. physical x \<and> operative y \<and> x \<noteq> y) \<and> \<not> (\<exists> x y. operative x \<and> operative y \<and> x \<noteq> y)"
  using assms by metis

lemma the_form_of_a_body_and_an_external_agent_affecting_it_are_distinct_in_the_very_respect_needed_for_the_comparison:
  fixes soul demon :: "'person"
    and body :: "'kind"
    and informs affects related :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "informs soul body"
    "affects demon body \<and> \<not> informs demon body"
    "\<forall> x y. informs x y \<longrightarrow> related x y"
    "\<forall> x y. affects x y \<longrightarrow> related x y"
  shows "(related soul body \<and> related demon body) \<and> (soul \<noteq> demon \<and> \<not> (\<forall> x. related x body \<longrightarrow> informs x body))"
  using assms by metis

end
