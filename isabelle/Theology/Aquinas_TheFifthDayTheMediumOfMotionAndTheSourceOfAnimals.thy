theory Aquinas_TheFifthDayTheMediumOfMotionAndTheSourceOfAnimals
  imports Aquinas_TheOperationsOfASoulAndTheMotionOfTheHeavens
begin

lemma the_requirement_of_seed_in_one_kind_excludes_the_sufficiency_of_water_alone_for_every_animal:
  fixes kind :: "'kind"
    and needsSeed waterAlone :: "'kind \<Rightarrow> bool"
  assumes "needsSeed kind"
    "\<forall> x. waterAlone x \<longrightarrow> \<not> needsSeed x"
  shows "\<not> waterAlone kind \<and> \<not> (\<forall> x. waterAlone x)"
  using assms by blast

lemma the_sinking_of_a_body_implies_a_terrestrial_predominance_only_under_the_elements_motion_rule:
  fixes fish :: "'kind"
    and downward :: "'kind \<Rightarrow> bool"
    and earth water :: "'kind \<Rightarrow> nat"
    and namedFromWater :: "'kind \<Rightarrow> bool"
  assumes "downward fish"
    "\<forall> x. downward x \<longrightarrow> water x < earth x"
    "\<forall> x. namedFromWater x \<longrightarrow> earth x \<le> water x"
  shows "water fish < earth fish \<and> \<not> namedFromWater fish"
  using assms by (meson leD)

lemma the_air_would_be_the_birds_source_if_every_animals_medium_of_motion_were_its_material_origin:
  fixes bird fish :: "'person"
    and air water :: "'kind"
    and habitat origin :: "'person \<Rightarrow> 'kind"
  assumes "habitat bird = air \<and> habitat fish = water"
    "air \<noteq> water"
    "\<forall> x. origin x = habitat x"
  shows "(origin bird = air \<and> origin fish = water) \<and> origin bird \<noteq> origin fish"
  using assms by metis

lemma the_seal_walks_with_feet_and_thus_defeats_a_universal_reading_of_creeping_as_exclusive_locomotion:
  fixes seaCalf :: "'kind"
    and aquatic walksOnLand onlyCreeps :: "'kind \<Rightarrow> bool"
  assumes "aquatic seaCalf \<and> walksOnLand seaCalf"
    "\<forall> x. onlyCreeps x \<longrightarrow> \<not> walksOnLand x"
  shows "(aquatic seaCalf \<and> \<not> onlyCreeps seaCalf) \<and> \<not> (\<forall> x. aquatic x \<longrightarrow> onlyCreeps x)"
  using assms by blast

lemma giving_animal_rank_control_of_the_date_of_creation_would_reverse_the_narrated_order_of_the_fifth_and_sixth_days:
  fixes fish beast :: "'kind"
    and rank day :: "'kind \<Rightarrow> nat"
  assumes "rank fish < rank beast"
    "day fish = 5 \<and> day beast = 6"
  shows "day fish < day beast \<and> \<not> (\<forall> x y. rank x < rank y \<longrightarrow> day y \<le> day x)"
  proof -
  have earlier: "day fish < day beast" using assms(2) by simp
  show ?thesis using earlier assms(1) by (meson leD)
qed

lemma genesis_names_both_swimming_life_and_winged_creatures_under_the_fifth_day_boundary:
  fixes bird fish :: "'kind"
    and day :: "'kind \<Rightarrow> nat"
    and flies :: "'kind \<Rightarrow> bool"
  assumes "day bird = 5 \<and> day fish = 5"
    "flies bird \<and> \<not> flies fish"
  shows "(day bird = day fish \<and> bird \<noteq> fish) \<and> \<not> (\<forall> x y. day x = day y \<longrightarrow> (flies x \<longleftrightarrow> flies y))"
  using assms by metis

lemma the_regions_of_air_and_water_can_be_furnished_on_one_middle_day_through_two_distinct_ways_of_moving:
  fixes bird fish :: "'person"
    and air water middle :: "'kind"
    and movesIn adorns :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and belongsTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "movesIn bird air"
    "movesIn fish water"
    "belongsTo air middle"
    "belongsTo water middle"
    "\<forall> x e r. movesIn x e \<longrightarrow> belongsTo e r \<longrightarrow> adorns x r"
    "air \<noteq> water"
  shows "(adorns bird middle \<and> adorns fish middle) \<and> (\<exists> x y. belongsTo x middle \<and> belongsTo y middle \<and> x \<noteq> y)"
  proof -
  note h = swimmers_and_fliers_furnish_the_middle_region[where bird=bird and fish=fish and air=air and water=water and middle=middle and movesIn=movesIn and belongsTo=belongsTo and adorns=adorns, OF assms(1,2,3,4,5)]
  show ?thesis using h assms(3,4,6) by blast
qed

lemma the_reading_in_terms_of_productive_power_does_not_date_the_actual_appearance_of_each_bird_and_fish_to_that_same_stage:
  fixes fifth later :: "'kind"
    and power actual :: "'kind \<Rightarrow> bool"
  assumes "power fifth"
    "\<not> actual fifth"
    "actual later"
  shows "(fifth \<noteq> later \<and> \<not> (\<forall> t. power t \<longrightarrow> actual t)) \<and> actual later"
  proof -
  note h = material_origin_and_actual_appearance_have_distinct_dates[where first=fifth and later=later and potential=power and actual=actual, OF assms]
  show ?thesis using h assms(3) by blast
qed

lemma an_element_can_be_a_material_principle_of_animal_generation_while_the_ordinary_active_power_is_in_seed:
  fixes water seed word :: "'kind"
    and material ordinaryActive firstActive :: "'kind \<Rightarrow> bool"
  assumes "material water \<and> \<not> ordinaryActive water"
    "ordinaryActive seed"
    "firstActive word"
  shows "(material water \<and> ordinaryActive seed \<and> firstActive word) \<and> seed \<noteq> water \<and> \<not> (\<forall> x. material x \<longrightarrow> ordinaryActive x)"
  using assms by blast

lemma the_element_most_abundant_in_a_body_can_differ_from_the_medium_for_which_its_motion_is_fitted:
  fixes earthMatter waterMatter earthFitness waterFitness :: "nat"
  assumes "waterMatter < earthMatter"
    "earthFitness < waterFitness"
  shows "(waterMatter < earthMatter \<and> earthFitness < waterFitness) \<and> \<not> (waterMatter < earthMatter \<longrightarrow> waterFitness \<le> earthFitness)"
  using assms by arith

lemma grouping_the_birds_lower_air_with_water_allows_a_shared_origin_without_identical_habitats:
  fixes heaven air water earth :: "'kind"
    and bird fish :: "'person"
    and adorned :: "'kind \<Rightarrow> nat"
    and origin dwelling :: "'person \<Rightarrow> 'kind"
  assumes "adorned heaven = 4"
    "adorned air = 5 \<and> adorned water = 5"
    "adorned earth = 6"
    "air \<noteq> water"
    "origin bird = water \<and> origin fish = water"
    "dwelling bird = air \<and> dwelling fish = water"
  shows "(origin bird = origin fish \<and> dwelling bird \<noteq> dwelling fish) \<and> (adorned (dwelling bird) = adorned (dwelling fish)) \<and> origin bird \<noteq> dwelling bird"
  proof -
  note h = birds_and_fish_share_an_origin_and_day_without_thereby_having_the_same_region_of_habitation[where heaven=heaven and air=air and water=water and earth=earth and adorned=adorned and bird=bird and fish=fish and origin=origin and dwelling=dwelling, OF assms]
  show ?thesis using h assms(4,5,6) by metis
qed

lemma classifying_a_creature_by_its_greater_aquatic_affinity_can_include_an_intermediate_animal_that_also_walks_on_land:
  fixes seaCalf :: "'kind"
    and waterFit landFit :: "'kind \<Rightarrow> nat"
    and aquatic walks :: "'kind \<Rightarrow> bool"
  assumes "landFit seaCalf < waterFit seaCalf"
    "walks seaCalf"
    "\<forall> x. landFit x < waterFit x \<longrightarrow> aquatic x"
  shows "(aquatic seaCalf \<and> walks seaCalf) \<and> \<not> (\<forall> x. aquatic x \<longrightarrow> \<not> walks x)"
  using assms by blast

lemma the_sequence_of_furnishing_regions_can_place_an_animal_of_lesser_rank_before_one_of_greater_rank:
  fixes middle land fishDate beastDate fishRank beastRank :: "nat"
  assumes "middle < land"
    "fishDate = middle \<and> beastDate = land"
    "fishRank < beastRank"
  shows "(fishDate < beastDate \<and> fishRank < beastRank) \<and> \<not> (fishRank < beastRank \<longrightarrow> beastDate \<le> fishDate)"
  using assms by arith

end
