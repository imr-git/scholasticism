theory Aquinas_NaturalMotionAndTheMeaningOfLife
  imports Aquinas_ContraryJudgmentsAndTheirSubjects
begin

lemma aristotles_comparison_of_motion_to_life_would_make_every_natural_movable_alive_only_if_taken_literally:
  fixes natural participatesInMotion alive :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. natural x \<longrightarrow> participatesInMotion x"
    "\<forall> x. participatesInMotion x \<longrightarrow> alive x"
  shows "\<forall> x. natural x \<longrightarrow> alive x"
  using assms by auto

lemma the_priority_of_locomotion_does_not_itself_transfer_the_life_of_a_growing_plant_to_a_falling_body:
  fixes stone plant :: "'kind"
    and localPrinciple growthPrinciple lifeSource :: "'kind \<Rightarrow> bool"
  assumes "localPrinciple stone \<and> growthPrinciple plant"
    "\<forall> x. growthPrinciple x \<longrightarrow> lifeSource x"
    "\<forall> x y. localPrinciple x \<longrightarrow> lifeSource y \<longrightarrow> lifeSource x"
  shows "lifeSource stone"
  using assms by auto

lemma the_argument_from_living_water_requires_a_literal_attribution_to_the_element:
  fixes water higher :: "'kind"
    and calledLiving alive :: "'kind \<Rightarrow> bool"
    and above :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "calledLiving water"
    "above higher water"
    "\<forall> x. calledLiving x \<longrightarrow> alive x"
    "\<forall> x y. above x y \<longrightarrow> alive y \<longrightarrow> alive x"
  shows "alive higher"
  using assms by auto

lemma the_lowest_grade_of_living_participation_excludes_a_body_ranked_below_it:
  fixes plant stone :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and alive :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. alive x \<longrightarrow> rank plant \<le> rank x"
    "rank stone < rank plant"
  shows "\<not> alive stone"
  using assms by force

lemma life_is_detected_in_an_animals_capacity_for_an_operation_whose_source_is_in_the_animal:
  fixes animal corpse :: "'person"
    and operationOf intrinsic :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and alive :: "'person \<Rightarrow> bool"
  assumes "\<exists> k. operationOf k animal \<and> intrinsic k animal"
    "\<forall> x. alive x \<longleftrightarrow> (\<exists> k. operationOf k x \<and> intrinsic k x)"
    "\<forall> op. operationOf op corpse \<longrightarrow> \<not> intrinsic op corpse"
  shows "alive animal \<and> \<not> alive corpse"
  using life_and_an_intrinsic_source_of_operation[where animal=animal and operationOf=operationOf and intrinsicTo=intrinsic and alive=alive, OF assms(1,2)] assms(3) by blast

lemma the_heart_analogy_threatens_to_make_the_world_an_animal_only_after_an_intrinsic_mover_is_added:
  fixes heavens heart world :: "'kind"
    and sustainsMovement :: "'kind \<Rightarrow> bool"
    and singleLivingWhole internallyMoved alive :: "'kind \<Rightarrow> bool"
  assumes "sustainsMovement heavens \<and> sustainsMovement heart"
    "\<forall> w. singleLivingWhole w \<longrightarrow> internallyMoved w"
    "\<forall> w. internallyMoved w \<longrightarrow> alive w"
  shows "(sustainsMovement heavens \<and> sustainsMovement heart) \<and> (singleLivingWhole world \<longrightarrow> alive world)"
  using assms by auto

lemma a_plant_exercising_its_natural_powers_differs_from_a_heavy_body_returning_to_its_natural_place:
  fixes plant heavy :: "'kind"
    and inProperState moves intrinsicVitalAction :: "'kind \<Rightarrow> bool"
  assumes "inProperState plant \<and> moves plant \<and> intrinsicVitalAction plant"
    "moves heavy \<and> \<not> inProperState heavy \<and> \<not> intrinsicVitalAction heavy"
  shows "(\<exists> x. inProperState x \<and> moves x \<and> intrinsicVitalAction x) \<and> \<not> (\<forall> x. moves x \<longrightarrow> intrinsicVitalAction x)"
  using assms by auto

lemma the_flow_of_spring_water_distinguishes_a_metaphorical_name_from_an_intrinsic_principle_of_life:
  fixes spring pool :: "'kind"
    and connected flows initiatesVitalAction :: "'kind \<Rightarrow> bool"
  assumes "connected spring \<and> \<not> connected pool"
    "\<forall> x. flows x \<longleftrightarrow> connected x"
    "\<not> initiatesVitalAction spring"
  shows "flows spring \<and> \<not> flows pool \<and> \<not> (\<forall> x. flows x \<longrightarrow> initiatesVitalAction x)"
  using assms by auto

lemma a_division_by_feeding_sensing_moving_and_understanding_suggests_an_operational_genus:
  fixes feeding :: "'kind"
    and differentiatesLiving operation livingHasOperationalGenus :: "'kind \<Rightarrow> bool"
  assumes "differentiatesLiving feeding"
    "operation feeding"
    "\<forall> x. differentiatesLiving x \<longrightarrow> operation x \<longrightarrow> livingHasOperationalGenus x"
  shows "livingHasOperationalGenus feeding"
  using assms by auto

lemma different_characteristic_activities_explain_the_distinction_of_active_and_contemplative_lives:
  fixes active contemplative :: "'person"
    and primaryWork :: "'person \<Rightarrow> 'kind"
    and namesDiffer :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "primaryWork active \<noteq> primaryWork contemplative"
    "\<forall> p q. primaryWork p \<noteq> primaryWork q \<longrightarrow> namesDiffer p q"
  shows "namesDiffer active contemplative"
  using assms by auto

lemma johns_description_of_eternal_life_supplies_an_operational_use_of_the_word_life:
  fixes learner :: "'kind"
    and knowsFather knowsChrist namedEternalLife :: "'kind \<Rightarrow> bool"
  assumes "knowsFather learner \<and> knowsChrist learner"
    "\<forall> p. knowsFather p \<longrightarrow> knowsChrist p \<longrightarrow> namedEternalLife p"
  shows "namedEternalLife learner"
  using assms by auto

lemma to_be_for_a_living_thing_is_to_live_under_the_description_of_its_substantial_nature:
  fixes animal :: "'kind"
    and existsAsLivingNature lives currentlyWalks :: "'kind \<Rightarrow> bool"
  assumes "existsAsLivingNature animal \<and> \<not> currentlyWalks animal"
    "\<forall> x. existsAsLivingNature x \<longrightarrow> lives x"
  shows "lives animal \<and> \<not> currentlyWalks animal"
  using assms by auto

lemma an_animal_at_rest_retains_the_nature_from_which_its_living_operations_arise:
  fixes animal :: "'kind"
    and intrinsic capable active living :: "'kind \<Rightarrow> bool"
  assumes "intrinsic animal"
    "\<not> active animal"
    "\<forall> x. intrinsic x \<longrightarrow> capable x"
    "\<forall> x. living x \<longleftrightarrow> capable x"
  shows "living animal \<and> \<not> active animal"
  using life_denotes_the_subject_of_living_operations[where restingAnimal=animal and hasIntrinsicPrinciple=intrinsic and naturallyCapable=capable and currentlyActs=active and living=living, OF assms] .

lemma organizing_the_four_grades_by_powers_places_an_oyster_between_a_plant_and_a_moving_animal:
  fixes plant oyster bird human :: "'kind"
    and nourished senses travels understands :: "'kind \<Rightarrow> bool"
  assumes "nourished plant \<and> senses oyster \<and> \<not> travels oyster \<and> travels bird \<and> understands human"
  shows "(\<exists> x. senses x \<and> \<not> travels x) \<and> nourished plant \<and> travels bird \<and> understands human"
  using assms by auto

lemma a_habit_can_incline_someone_to_the_activity_by_which_their_life_is_described:
  fixes p :: "'person"
    and contemplation :: "'kind"
    and hasHabit inclined ordersLife namedFor :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hasHabit p contemplation \<and> ordersLife p contemplation"
    "\<forall> x a. hasHabit x a \<longrightarrow> inclined x a"
    "\<forall> x a. inclined x a \<longrightarrow> ordersLife x a \<longrightarrow> namedFor x a"
  shows "inclined p contemplation \<and> namedFor p contemplation"
  using assms by auto

end
