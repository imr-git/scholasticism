theory The_Two_Conditions_Of_Judicial_Law_And_The_Senses_Of_Exodus
  imports Moral_Judicial_Law Fulfilled_Signs_And_The_Apostolic_Dispute_Over_Observance
begin

lemma a_peaceful_transaction_tests_the_restriction_of_judicial_matter_to_a_pending_dispute:
  fixes sale :: "'a"
    and betweenNeighbors litigated judicial :: "'a \<Rightarrow> bool"
  assumes "betweenNeighbors sale \<and> \<not> litigated sale"
    "\<forall> a. judicial a \<longrightarrow> litigated a"
  shows "betweenNeighbors sale \<and> \<not> judicial sale \<and> \<not> (\<forall> a. betweenNeighbors a \<longrightarrow> judicial a)"
  using assms by blast

lemma voluntary_contracts_fall_under_public_regulation_before_the_parties_bring_any_litigation:
  fixes sale :: "'a"
    and voluntaryContract publicMatter withinJurisdiction disputed :: "'a \<Rightarrow> bool"
  assumes "voluntaryContract sale \<and> \<not> disputed sale"
    "\<forall> a. voluntaryContract a \<longrightarrow> publicMatter a"
    "\<forall> a. publicMatter a \<longrightarrow> withinJurisdiction a"
  shows "(withinJurisdiction sale \<and> \<not> disputed sale) \<and> \<not> (\<forall> a. withinJurisdiction a \<longrightarrow> disputed a)"
  using assms by blast

lemma a_commandment_of_the_second_table_orders_neighbors_and_so_defeats_an_unqualified_definition_by_subject_only:
  fixes commandment :: "'p"
    and secondTable neighbor moral judicial :: "'p \<Rightarrow> bool"
  assumes "secondTable commandment"
    "\<forall> p. secondTable p \<longrightarrow> neighbor p \<and> moral p"
    "\<forall> p. moral p \<longrightarrow> \<not> judicial p"
  shows "(neighbor commandment \<and> \<not> judicial commandment) \<and> \<not> (\<forall> p. neighbor p \<longrightarrow> judicial p)"
  using assms by blast

lemma the_neighborward_precept_binding_by_natural_reason_survives_the_removal_of_a_particular_statute:
  fixes duty :: "'p"
    and concernsNeighbor natural bindsWithoutStatute dependsWhollyOnStatute :: "'p \<Rightarrow> bool"
  assumes "concernsNeighbor duty \<and> natural duty"
    "\<forall> p. natural p \<longrightarrow> bindsWithoutStatute p"
    "\<forall> p. dependsWhollyOnStatute p \<longrightarrow> \<not> bindsWithoutStatute p"
  shows "(concernsNeighbor duty \<and> bindsWithoutStatute duty) \<and> \<not> dependsWhollyOnStatute duty"
  using assms by blast

lemma the_self_regarding_food_rule_only_supplies_a_self_regarding_civil_rule_if_the_analogy_transfers_that_feature:
  fixes food :: "'r"
    and ceremony selfDirected judicial :: "'r \<Rightarrow> bool"
  assumes "ceremony food \<and> selfDirected food"
    "\<forall> r. ceremony r \<longrightarrow> selfDirected r \<longrightarrow> (\<exists> s. judicial s \<and> selfDirected s)"
  shows "\<exists> s. judicial s \<and> selfDirected s"
  using assms by blast

lemma an_observance_disposing_the_worshipper_to_the_divine_end_can_be_ceremonial_although_its_immediate_subject_is_the_worshipper:
  fixes observance :: "'p"
    and god neighbor :: "'e"
    and prepares :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and ultimate :: "'e \<Rightarrow> bool"
    and instituted selfDirected servesWorship :: "'p \<Rightarrow> bool"
  assumes "prepares observance god \<and> instituted observance \<and> selfDirected observance"
    "ultimate god \<and> \<not> ultimate neighbor"
    "\<forall> p e. instituted p \<longrightarrow> prepares p e \<longrightarrow> ultimate e \<longrightarrow> servesWorship p"
  shows "(selfDirected observance \<and> servesWorship observance) \<and> god \<noteq> neighbor"
  using assms by metis

lemma the_true_judgment_in_ezekiel_has_two_persons_as_its_terms_and_is_among_the_acts_commended_to_the_just:
  fixes decision :: "'d"
    and first second :: "'p"
    and judgesBetween :: "'d \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and trueJudgment interpersonal commended :: "'d \<Rightarrow> bool"
  assumes "judgesBetween decision first second \<and> trueJudgment decision"
    "first \<noteq> second"
    "\<forall> d x y. judgesBetween d x y \<longrightarrow> x \<noteq> y \<longrightarrow> interpersonal d"
    "\<forall> d. trueJudgment d \<longrightarrow> commended d"
  shows "interpersonal decision \<and> commended decision"
  using assms by blast

lemma the_moral_duty_and_its_interpersonal_statutory_determination_satisfy_two_different_tests_for_obligation:
  fixes general civil :: "'p"
    and natural moral judicial neighbor statutory :: "'p \<Rightarrow> bool"
    and determines :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "natural general"
    "determines civil general"
    "\<forall> p. natural p \<longrightarrow> moral p"
    "\<forall> x p. natural p \<longrightarrow> determines x p \<longrightarrow> judicial x"
    "neighbor general"
    "\<forall> p. judicial p \<longrightarrow> neighbor p \<and> statutory p"
    "\<forall> p. natural p \<longrightarrow> \<not> statutory p"
  shows "(moral general \<and> neighbor general \<and> \<not> statutory general) \<and> (judicial civil \<and> neighbor civil \<and> statutory civil) \<and> general \<noteq> civil"
proof -
  note kinds = a_general_duty_of_justice_and_the_rule_that_determines_it_fall_under_distinct_grounds_of_classification[where general=general and civil=civil and natural=natural and moral=moral and judicial=judicial and determines=determines, OF assms(1-4)]
  from kinds assms(1,5-7) show ?thesis by metis
qed

lemma if_any_figurative_rule_were_ceremonial_a_single_figurative_judicial_rule_would_overturn_the_proposed_exclusivity:
  fixes rule :: "'p"
    and figurative judicial ceremonial :: "'p \<Rightarrow> bool"
  assumes "judicial rule"
    "figurative rule"
    "\<forall> p. judicial p \<longrightarrow> \<not> ceremonial p"
  shows "\<not> (\<forall> p. figurative p \<longrightarrow> ceremonial p)"
  using assms by blast

lemma the_inference_from_other_codes_to_the_absence_of_a_figure_in_israels_code_requires_a_common_rule_about_the_purpose_of_all_civil_law:
  fixes israel other :: "'p"
    and ordersAction figurative :: "'p \<Rightarrow> bool"
  assumes "ordersAction israel \<and> ordersAction other"
    "\<not> figurative other"
    "\<forall> p q. ordersAction p \<longrightarrow> ordersAction q \<longrightarrow> \<not> figurative p \<longrightarrow> \<not> figurative q"
  shows "\<not> figurative israel"
  using assms by blast

lemma the_lower_earthly_renown_of_a_people_does_not_cancel_the_historical_and_prophetic_aspects_of_an_event_in_its_election:
  fixes exodus fameOfRome :: "'e"
    and occurred figural historical moreCelebrated :: "'e \<Rightarrow> bool"
  assumes "occurred exodus"
    "figural exodus"
    "\<forall> e. occurred e \<longrightarrow> historical e"
    "moreCelebrated fameOfRome \<and> \<not> moreCelebrated exodus"
  shows "(historical exodus \<and> figural exodus \<and> \<not> moreCelebrated exodus) \<and> \<not> (\<forall> e. figural e \<longrightarrow> moreCelebrated e)"
proof -
  note both = pauls_typological_reading_of_events_presupposes_an_event_that_can_also_be_told_historically[where exodus=exodus and tookPlace=occurred and figurative=figural and supportsHistory=historical, OF assms(1-3)]
  from both assms(4) show ?thesis by blast
qed

lemma the_intelligibility_of_a_neighbors_due_excludes_a_necessary_figure_on_the_objections_account_of_why_figures_are_needed:
  fixes neighborsDue worship :: "'o"
    and knowable needsFigure :: "'o \<Rightarrow> bool"
  assumes "knowable neighborsDue \<and> \<not> knowable worship"
    "\<forall> obj. needsFigure obj \<longrightarrow> \<not> knowable obj"
  shows "\<not> needsFigure neighborsDue \<and> neighborsDue \<noteq> worship"
  using assms by metis

lemma one_rule_can_be_intelligible_as_to_its_social_end_and_figural_in_its_reference_to_divine_worship:
  fixes rule :: "'p"
    and equity worship :: "'e"
    and ordered :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and grasped figures :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "ordered rule equity \<and> ordered rule worship"
    "\<forall> p. ordered p equity \<longrightarrow> grasped p equity"
    "\<forall> p. ordered p worship \<longrightarrow> figures p worship \<and> \<not> grasped p worship"
  shows "(grasped rule equity \<and> figures rule worship) \<and> equity \<noteq> worship"
  using assms by metis

lemma the_release_in_the_seventh_year_has_two_distinct_correspondences_in_the_ordinary_gloss_on_exodus:
  fixes six seventh :: "'t"
    and active contemplation ages sabbath :: "'m"
    and gregory isidore :: "'t \<Rightarrow> 'm"
    and sameReading :: "bool"
  assumes "gregory six = active \<and> gregory seventh = contemplation"
    "isidore six = ages \<and> isidore seventh = sabbath"
    "contemplation \<noteq> sabbath"
    "sameReading \<longrightarrow> gregory seventh = isidore seventh"
  shows "(gregory six = active \<and> isidore six = ages) \<and> gregory seventh \<noteq> isidore seventh \<and> \<not> sameReading"
  using assms by metis

lemma a_law_primarily_ordering_a_polity_to_equity_can_receive_a_figural_sense_from_the_history_of_that_polity:
  fixes civil rite :: "'p"
    and israel :: "'n"
    and ordersPolity :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and typologicalHistory :: "'n \<Rightarrow> bool"
    and aimsAtEquity primarilySignifies furtherFigure figural :: "'p \<Rightarrow> bool"
  assumes "ordersPolity civil israel \<and> aimsAtEquity civil \<and> \<not> primarilySignifies civil"
    "typologicalHistory israel"
    "\<forall> p n. ordersPolity p n \<longrightarrow> typologicalHistory n \<longrightarrow> furtherFigure p"
    "primarilySignifies rite"
    "\<forall> p. primarilySignifies p \<or> furtherFigure p \<longrightarrow> figural p"
  shows "(aimsAtEquity civil \<and> furtherFigure civil \<and> figural civil) \<and> figural rite \<and> \<not> (\<forall> p. figural p \<longrightarrow> primarilySignifies p)"
  using assms by blast

end
