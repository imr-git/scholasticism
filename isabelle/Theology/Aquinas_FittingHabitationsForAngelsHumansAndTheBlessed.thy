theory Aquinas_FittingHabitationsForAngelsHumansAndTheBlessed
  imports Aquinas_ThePhysicalGardenItsFourRiversAndTheOrderOfNarration
begin

lemma sharing_a_final_dwelling_does_not_require_humans_and_angels_to_share_an_initial_dwelling:
  fixes angel human :: "'person"
    and heaven garden :: "'site"
    and initial finalPlace :: "'person \<Rightarrow> 'site"
  assumes "initial angel = heaven"
    "initial human = garden"
    "finalPlace angel = heaven \<and> finalPlace human = heaven"
    "heaven \<noteq> garden"
  shows "finalPlace angel = finalPlace human \<and> initial angel \<noteq> initial human \<and> \<not> (\<forall> p q. finalPlace p = finalPlace q \<longrightarrow> initial p = initial q)"
  using assms by metis

lemma a_condition_of_the_embodied_person_can_supply_a_fitness_not_given_by_soul_or_animal_body_considered_separately:
  fixes human animal :: "'person"
    and embodied preservation gardenFits :: "'person \<Rightarrow> bool"
  assumes "embodied human \<and> embodied animal"
    "preservation human \<and> \<not> preservation animal"
    "\<forall> p. embodied p \<longrightarrow> preservation p \<longrightarrow> gardenFits p"
  shows "gardenFits human \<and> \<not> (\<forall> x y. embodied x \<longrightarrow> embodied y \<longrightarrow> (preservation x \<longleftrightarrow> preservation y))"
  using assms by blast

lemma later_loss_of_a_dwelling_does_not_make_its_earlier_service_to_its_inhabitant_empty:
  fixes first later :: "'stage"
    and occupied served :: "'stage \<Rightarrow> bool"
  assumes "occupied first \<and> \<not> occupied later"
    "\<forall> s. occupied s \<longrightarrow> served s"
  shows "(\<exists> s. served s) \<and> first \<noteq> later \<and> \<not> (\<forall> s. \<not> occupied s \<longrightarrow> (\<forall> t. \<not> served t))"
  using assms by blast

lemma two_solar_zenith_passages_do_not_by_count_alone_determine_the_cumulative_exposure_or_temperature:
  fixes first second :: "nat"
  assumes "first < second"
  shows "first + first < second + second \<and> \<not> (first + first = second + second)"
  using assms by arith

lemma damascenes_description_of_a_dwelling_for_the_divine_image_reaches_the_human_inhabitant_by_a_premise_about_who_bears_the_image:
  fixes human other :: "'living"
    and image appointed :: "'living \<Rightarrow> bool"
  assumes "image human"
    "\<forall> p. image p \<longrightarrow> appointed p"
    "\<not> appointed other"
  shows "appointed human \<and> \<not> image other \<and> \<not> (\<forall> p. appointed p)"
  using assms by blast

lemma the_two_remedies_of_food_and_temperate_air_answer_different_sources_of_corruption_within_the_original_dispensation:
  fixes garden :: "'site"
    and food mild replenishes protects fits :: "'site \<Rightarrow> bool"
  assumes "food garden"
    "mild garden"
    "\<forall> p. food p \<longrightarrow> replenishes p"
    "\<forall> p. mild p \<longrightarrow> protects p"
    "\<forall> p. replenishes p \<longrightarrow> protects p \<longrightarrow> fits p"
  shows "fits garden \<and> replenishes garden \<and> protects garden"
  using paradise_supplies_food_and_a_temperate_environment[where garden=garden and hasPlants=food and mildAir=mild and repairsInternal=replenishes and protectsExternal=protects and suitableDwelling=fits, OF assms] assms by blast

lemma the_highest_place_can_fit_angelic_governance_at_creation_and_human_beatitude_only_at_a_later_stage:
  fixes angel human :: "'person"
    and heaven :: "'site"
    and governs :: "'person \<Rightarrow> bool"
    and initialFit finalFit :: "'person \<Rightarrow> 'site \<Rightarrow> bool"
    and signifies :: "'site \<Rightarrow> bool"
  assumes "governs angel"
    "signifies heaven"
    "\<forall> p s. governs p \<longrightarrow> signifies s \<longrightarrow> initialFit p s"
    "finalFit human heaven"
    "\<not> initialFit human heaven"
  shows "(initialFit angel heaven \<and> finalFit human heaven) \<and> \<not> (\<forall> p s. finalFit p s \<longrightarrow> initialFit p s)"
  using the_spirits_governance_can_explain_the_fitness_of_the_highest_place_independently_of_its_name[where angel=angel and summit=heaven and namedPlace=heaven and presides=governs and appropriate=initialFit and signifies=signifies, OF assms(1,2,3) refl] assms(4,5) by blast

lemma a_temporary_arrival_of_an_animal_does_not_contradict_the_claim_that_the_garden_was_not_its_dwelling:
  fixes human animal serpent :: "'living"
    and enters dwelling :: "'living \<Rightarrow> bool"
  assumes "dwelling human"
    "enters animal \<and> enters serpent"
    "\<not> dwelling animal \<and> \<not> dwelling serpent"
  shows "(dwelling human \<and> enters animal \<and> enters serpent) \<and> \<not> (\<forall> x. enters x \<longrightarrow> dwelling x)"
  using assms by blast

lemma a_gift_can_make_the_givers_kindness_and_the_recipients_loss_manifest_after_ordinary_occupancy_ceases:
  fixes place life :: "'gift"
    and offered lost showsKindness revealsLoss :: "'gift \<Rightarrow> bool"
  assumes "offered place \<and> offered life"
    "lost place \<and> lost life"
    "\<forall> g. offered g \<longrightarrow> showsKindness g"
    "\<forall> g. offered g \<longrightarrow> lost g \<longrightarrow> revealsLoss g"
  shows "(showsKindness place \<and> revealsLoss place) \<and> (showsKindness life \<and> revealsLoss life)"
  using assms by blast

lemma the_conclusion_about_a_temperate_habitation_survives_either_historical_hypothesis_about_the_equator:
  fixes equator elsewhere :: "'site"
    and mild :: "'site \<Rightarrow> bool"
  assumes "mild elsewhere"
  shows "(mild equator \<longrightarrow> (\<exists> p. mild p \<and> p = equator)) \<and> (\<not> mild equator \<longrightarrow> (\<exists> p. mild p \<and> p \<noteq> equator)) \<and> (\<exists> p. mild p)"
  using assms by blast

end
