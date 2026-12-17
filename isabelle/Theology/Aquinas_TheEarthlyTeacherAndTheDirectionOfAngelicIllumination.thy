theory Aquinas_TheEarthlyTeacherAndTheDirectionOfAngelicIllumination
  imports Aquinas_ExhortationTheObjectOfDesireAndTheSourceOfWilling
begin

lemma pauls_permission_for_prophets_to_speak_in_turn_can_allow_a_superior_in_office_to_learn_from_another:
  fixes speaker hearer :: "'person"
    and office :: "'person \<Rightarrow> nat"
    and learnsFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "learnsFrom hearer speaker"
    "office speaker < office hearer"
  shows "(\<exists> a b. learnsFrom a b \<and> office b < office a) \<and> \<not> (\<forall> a b. learnsFrom a b \<longrightarrow> office a \<le> office b)"
  using assms by (metis not_less)

lemma a_divine_exception_in_one_order_does_not_automatically_supply_an_exception_in_the_other_order_it_established:
  fixes bodies spirits :: "'domain"
    and instituted hasException :: "'domain \<Rightarrow> bool"
  assumes "instituted bodies \<and> instituted spirits"
    "hasException bodies \<and> \<not> hasException spirits"
  shows "bodies \<noteq> spirits \<and> \<not> (\<forall> a b. instituted a \<longrightarrow> instituted b \<longrightarrow> hasException a \<longrightarrow> hasException b)"
  using assms by metis

lemma a_lower_angel_receiving_a_truth_without_an_intermediary_can_teach_that_intermediary_only_if_it_lacks_that_truth:
  fixes highest middle lowest :: "'angel"
    and message :: "'truth"
    and tells :: "'angel \<Rightarrow> 'angel \<Rightarrow> 'truth \<Rightarrow> bool"
    and already :: "'angel \<Rightarrow> 'truth \<Rightarrow> bool"
    and enlightens :: "'angel \<Rightarrow> 'angel \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "tells highest lowest message \<and> \<not> tells highest middle message"
    "already middle message"
    "\<forall> a b t. enlightens a b t \<longrightarrow> \<not> already b t"
  shows "(tells highest lowest message \<and> \<not> tells highest middle message) \<and> \<not> enlightens lowest middle message"
  using assms by blast

lemma the_dionysian_rule_excluding_reverse_illumination_presupposes_a_strict_relation_between_orders:
  fixes higher lower :: "'angel"
    and above enlightens :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes "above higher lower"
    "\<forall> a b. above a b \<longrightarrow> \<not> above b a"
    "\<forall> a b. enlightens a b \<longrightarrow> above a b"
  shows "above higher lower \<and> \<not> enlightens lower higher"
  using angelic_illumination_obeys_the_order_of_intellectual_rank[where higher=higher and lower=lower and superior=above and illuminates=enlightens, OF assms] assms(1) by blast

lemma obeying_the_prince_can_require_bypassing_a_governor_without_leaving_the_higher_order_of_authority:
  fixes deed :: "'act"
    and localScope court sovereign :: "'act \<Rightarrow> bool"
  assumes "\<forall> a. localScope a \<longrightarrow> court a"
    "\<forall> a. court a \<longrightarrow> sovereign a"
    "court deed \<and> \<not> localScope deed"
  shows "(\<forall> a. localScope a \<longrightarrow> sovereign a) \<and> sovereign deed \<and> \<not> (\<forall> a. sovereign a \<longrightarrow> localScope a)"
  using a_deed_outside_a_householders_order_can_belong_to_the_city_and_kingdom_without_overturning_either_inclusion[where civicAct=deed and house=localScope and city=court and kingdom=sovereign, OF assms] .

lemma a_visible_exception_can_serve_as_a_sign_to_human_beings_while_a_hidden_reversal_cannot_serve_them_in_that_way:
  fixes bodily hidden :: "'event"
    and visible sign higherPurpose dispensed :: "'event \<Rightarrow> bool"
  assumes "visible bodily \<and> sign bodily"
    "\<not> visible hidden"
    "\<forall> e. sign e \<longrightarrow> visible e"
    "higherPurpose hidden \<longrightarrow> sign hidden"
    "\<forall> e. dispensed e \<longrightarrow> higherPurpose e"
  shows "(sign bodily \<and> \<not> sign hidden) \<and> \<not> dispensed hidden"
  using assms by blast

lemma unequal_knowledge_across_subjects_can_reverse_a_church_rank_without_the_earthly_hierarchy_perfectly_reproducing_the_heavenly_one:
  fixes higher lower :: "'person"
    and field another :: "'subject"
    and office :: "'person \<Rightarrow> nat"
    and understanding :: "'person \<Rightarrow> 'subject \<Rightarrow> nat"
  assumes "office lower < office higher"
    "understanding higher field < understanding lower field"
    "understanding lower another < understanding higher another"
  shows "(office lower < office higher \<and> understanding higher field < understanding lower field) \<and> field \<noteq> another \<and> \<not> (\<forall> a b t. office a < office b \<longrightarrow> understanding a t \<le> understanding b t)"
  using assms by (metis less_asym not_less)

lemma two_divinely_established_orders_can_differ_in_whether_a_visible_departure_would_instruct_human_beings:
  fixes bodily spiritual :: "'domain"
    and divine visibleSign :: "'domain \<Rightarrow> bool"
  assumes "divine bodily \<and> divine spiritual"
    "visibleSign bodily \<and> \<not> visibleSign spiritual"
  shows "(divine spiritual \<and> \<not> visibleSign spiritual) \<and> \<not> (\<forall> d. divine d \<longrightarrow> visibleSign d) \<and> bodily \<noteq> spiritual"
  using assms by metis

lemma a_voluntary_turn_of_attention_can_obey_a_binding_order_without_becoming_an_indiscriminate_choice_of_any_route:
  fixes taught reversal :: "'route"
    and chooses lawful :: "'route \<Rightarrow> bool"
  assumes "chooses taught"
    "\<forall> r. chooses r \<longrightarrow> lawful r"
    "\<not> lawful reversal"
  shows "(chooses taught \<and> lawful taught) \<and> \<not> chooses reversal \<and> \<not> (\<forall> r. chooses r)"
  using assms by blast

end
