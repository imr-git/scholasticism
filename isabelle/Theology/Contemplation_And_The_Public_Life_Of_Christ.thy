theory Contemplation_And_The_Public_Life_Of_Christ
  imports The_Physical_Description_Of_Abstinence_Its_Moral_Measure_And_The_Connection_Of_Virtues_Disputed Religious_Communities_And_Ends The_Real_Dove_And_The_Voice_Of_The_Father
begin

lemma a_convention_associating_divinity_with_solitude_would_rule_out_a_public_manifestation_only_if_it_were_exclusive:
  fixes publicLife :: "'l"
    and exhibitsDivinity solitary :: "'l \<Rightarrow> bool"
  assumes "\<forall> l. exhibitsDivinity l \<longrightarrow> solitary l"
    "\<not> solitary publicLife"
  shows "\<not> exhibitsDivinity publicLife"
  using assms by blast

lemma human_conversation_can_make_the_witnesses_of_teaching_and_signs_available:
  fixes audience :: "'p"
    and accessible seesSigns learns :: "'p \<Rightarrow> bool"
  assumes "accessible audience"
    "\<forall> p. accessible p \<longrightarrow> seesSigns p"
    "\<forall> p. seesSigns p \<longrightarrow> learns p"
  shows "accessible audience \<and> learns audience"
  using assms by blast

lemma the_superiority_of_contemplation_over_bodily_activity_cannot_by_itself_rank_teaching_from_contemplation:
  fixes rankContemplation rankBodily rankTeaching :: "'r \<Rightarrow> nat"
    and first second :: "'r"
  assumes "rankBodily first < rankContemplation first \<and> rankBodily second < rankContemplation second"
    "rankTeaching first < rankContemplation first"
    "rankContemplation second < rankTeaching second"
  shows "(\<exists> r. rankBodily r < rankContemplation r \<and> rankTeaching r < rankContemplation r) \<and> \<not> (\<forall> r. rankBodily r < rankContemplation r \<longrightarrow> rankTeaching r < rankContemplation r)"
  using assms by (meson less_asym)

lemma imparting_contemplated_truth_to_others_retains_contemplation_and_adds_the_public_work_of_teaching:
  fixes solitary teacher :: "'a"
    and contemplates communicates ranksAboveSolitary :: "'a \<Rightarrow> bool"
  assumes "contemplates solitary \<and> \<not> communicates solitary"
    "contemplates teacher \<and> communicates teacher"
    "\<forall> a. contemplates a \<longrightarrow> communicates a \<longrightarrow> ranksAboveSolitary a"
  shows "((\<exists> a. contemplates a \<and> communicates a) \<and> \<not> (\<forall> a. contemplates a \<longrightarrow> communicates a)) \<and> ranksAboveSolitary teacher"
proof -
  have distinction: "(\<exists> a. contemplates a \<and> communicates a) \<and> \<not> (\<forall> a. contemplates a \<longrightarrow> communicates a)"
    by (rule sharing_the_fruit_of_contemplation_adds_an_act_for_the_neighbor[where considersTruth=contemplates and communicatesTruth=communicates and solitary=solitary and teacher=teacher, OF assms(1,2)])
  from distinction assms(2,3) show ?thesis by blast
qed

lemma an_occasional_retreat_implies_a_wholly_solitary_life_under_the_assumption_that_the_same_conduct_is_best_on_every_occasion:
  fixes retreat :: "'t"
    and solitary :: "'t \<Rightarrow> bool"
  assumes "solitary retreat"
    "\<forall> s t. solitary s \<longrightarrow> solitary t"
  shows "\<forall> t. solitary t"
  using assms by blast

lemma withdrawal_for_rest_or_prayer_can_coexist_with_public_communication_at_another_time:
  fixes mountain lesson :: "'t"
    and prayer publicTeaching :: "'t \<Rightarrow> bool"
  assumes "prayer mountain \<and> \<not> publicTeaching mountain"
    "publicTeaching lesson"
  shows "(\<exists> t. prayer t \<and> \<not> publicTeaching t) \<and> (\<exists> t. publicTeaching t) \<and> mountain \<noteq> lesson"
  using assms by auto

lemma baruchs_witness_to_living_among_people_excludes_an_entirely_solitary_life_on_the_articles_christological_reading:
  fixes earthly :: "'t"
    and withPeople :: "'t \<Rightarrow> bool"
  assumes "withPeople earthly"
  shows "(\<exists> t. withPeople t) \<and> \<not> (\<forall> t. \<not> withPeople t)"
  using assms by blast

lemma johns_austerity_supplies_a_rule_for_christ_only_if_more_perfect_teaching_requires_at_least_the_same_external_practice:
  fixes john christ :: "'p"
    and austere :: "'p \<Rightarrow> bool"
    and superiorTeaching :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "austere john"
    "superiorTeaching christ john"
    "\<forall> p q. superiorTeaching p q \<longrightarrow> austere q \<longrightarrow> austere p"
  shows "austere christ"
  using assms by blast

lemma pauls_distinction_between_the_kingdom_and_food_allows_exemplary_virtue_to_be_shown_at_a_common_table:
  fixes restrained commonMeal :: "'a"
    and reduces suitsNeed virtuous exemplifies :: "'a \<Rightarrow> bool"
  assumes "reduces restrained"
    "\<not> suitsNeed restrained"
    "\<forall> a. virtuous a \<longrightarrow> suitsNeed a"
    "\<not> reduces commonMeal"
    "exemplifies commonMeal"
  shows "\<not> (\<forall> a. reduces a \<longrightarrow> virtuous a) \<and> \<not> (\<forall> a. exemplifies a \<longrightarrow> reduces a)"
proof -
  have reduction: "\<not> (\<forall> a. reduces a \<longrightarrow> virtuous a)"
    by (rule pauls_exclusion_of_food_as_the_measure_of_the_kingdom_excludes_a_purely_material_criterion_of_virtue[where reducesFood=reduces and suitsNeed=suitsNeed and virtuousAbstinence=virtuous and choice=restrained, OF assms(1,2,3)])
  from reduction assms(4,5) show ?thesis by blast
qed

lemma an_appointed_remedy_for_continence_becomes_a_universal_obligation_only_if_it_is_necessary_for_its_end:
  fixes disciple :: "'p"
    and requiredContinence requiredAusterity :: "'p \<Rightarrow> bool"
  assumes "requiredContinence disciple"
    "\<forall> p. requiredContinence p \<longrightarrow> requiredAusterity p"
  shows "requiredAusterity disciple"
  using assms by blast

lemma an_alternative_source_of_self_control_prevents_treating_abstinence_as_its_only_means:
  fixes disciple :: "'p"
    and fasting strengthened continent :: "'p \<Rightarrow> bool"
  assumes "\<not> fasting disciple"
    "strengthened disciple"
    "\<forall> p. strengthened p \<longrightarrow> continent p"
  shows "(continent disciple \<and> \<not> fasting disciple) \<and> \<not> (\<forall> p. continent p \<longrightarrow> fasting p)"
  using assms by blast

lemma returning_to_common_meals_counts_as_an_abandoned_fast_if_a_temporary_practice_is_assumed_to_be_a_permanent_undertaking:
  fixes desert table :: "'t"
    and fasts :: "'t \<Rightarrow> bool"
  assumes "fasts desert"
    "\<not> fasts table"
  shows "(\<exists> t. fasts t) \<and> \<not> (\<forall> s t. fasts s \<longrightarrow> fasts t)"
  using assms by blast

lemma the_prior_desert_fast_and_later_table_fellowship_can_complete_successive_parts_of_one_teaching_life:
  fixes retreat table :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and prepared communicates :: "'t \<Rightarrow> bool"
    and completed :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "earlier retreat table"
    "prepared retreat"
    "communicates table"
    "\<forall> s t. completed s t \<longleftrightarrow> earlier s t \<and> prepared s \<and> communicates t"
  shows "completed retreat table"
  using assms by blast

lemma matthews_description_of_the_son_of_man_eating_and_drinking_supplies_a_public_counterexample_to_permanent_abstention:
  fixes occasion :: "'t"
    and eats drinks :: "'t \<Rightarrow> bool"
  assumes "eats occasion \<and> drinks occasion"
  shows "(\<exists> t. eats t \<and> drinks t) \<and> \<not> (\<forall> t. \<not> eats t)"
  using assms by blast

end
