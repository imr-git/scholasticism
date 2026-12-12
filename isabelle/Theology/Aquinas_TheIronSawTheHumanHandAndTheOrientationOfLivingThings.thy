theory Aquinas_TheIronSawTheHumanHandAndTheOrientationOfLivingThings
  imports Aquinas_ThePotencyOfTheEarthAndTheCausalOrderOfTheFirstHumanBody
begin

lemma a_dog_that_smells_better_and_a_bird_that_moves_faster_do_not_single_out_one_animal_as_best_in_both:
  fixes human dog bird :: "'animal"
    and smell speed :: "'animal \<Rightarrow> nat"
  assumes "smell human < smell dog"
    "speed human < speed bird"
  shows "(\<not> (\<forall> x. smell x \<le> smell human) \<and> \<not> (\<forall> x. speed x \<le> speed human)) \<and> human \<noteq> dog \<and> human \<noteq> bird"
  using assms by (metis less_irrefl not_less)

lemma the_lack_of_an_inborn_covering_counts_as_incapacity_for_protection_only_if_artificial_provision_is_also_excluded:
  fixes covering :: "'thing"
    and inborn canMake canObtain :: "'thing \<Rightarrow> bool"
  assumes "\<not> inborn covering"
    "canMake covering"
    "\<forall> t. canMake t \<longrightarrow> canObtain t"
  shows "(canObtain covering \<and> \<not> inborn covering) \<and> \<not> (\<forall> t. canObtain t \<longrightarrow> inborn t)"
  using assms by blast

lemma agreement_with_the_outline_of_a_plant_need_not_amount_to_agreement_in_functional_orientation:
  fixes plant human :: "'organism"
    and appearsUpright feedsAbove :: "'organism \<Rightarrow> bool"
  assumes "appearsUpright plant \<and> appearsUpright human"
    "\<not> feedsAbove plant \<and> feedsAbove human"
  shows "(appearsUpright plant \<and> appearsUpright human) \<and> \<not> (\<forall> x y. appearsUpright x \<longrightarrow> appearsUpright y \<longrightarrow> (feedsAbove x \<longleftrightarrow> feedsAbove y))"
  using assms by blast

lemma the_context_of_ecclesiastes_qualifies_uprightness_without_deciding_posture_from_the_word_alone:
  fixes actor :: "'person"
    and erect right actsBadly :: "'person \<Rightarrow> bool"
  assumes "erect actor"
    "actsBadly actor"
    "\<forall> x. actsBadly x \<longrightarrow> \<not> right x"
  shows "(erect actor \<and> \<not> right actor) \<and> \<not> (\<forall> x. erect x \<longrightarrow> right x)"
  using assms by blast

lemma a_more_beautiful_glass_saw_can_be_worse_than_an_iron_saw_for_cutting:
  fixes iron glass :: "'material"
    and beauty cutting :: "'material \<Rightarrow> nat"
  assumes "beauty iron < beauty glass"
    "cutting glass < cutting iron"
  shows "iron \<noteq> glass \<and> \<not> (\<forall> x y. beauty x < beauty y \<longrightarrow> cutting x \<le> cutting y)"
  using assms by (metis less_irrefl not_less)

lemma fitness_for_the_operations_of_a_rational_soul_does_not_require_maximizing_every_operation_of_a_bodily_organ:
  fixes human bird :: "'animal"
    and rational :: "'end"
    and proximateEnd :: "'animal \<Rightarrow> 'end"
    and fitted :: "'animal \<Rightarrow> 'end \<Rightarrow> bool"
    and wise :: "'animal \<Rightarrow> bool"
    and speed :: "'animal \<Rightarrow> nat"
  assumes "wise human"
    "proximateEnd human = rational"
    "\<forall> b. wise b \<longrightarrow> fitted b (proximateEnd b)"
    "speed human < speed bird"
  shows "fitted human rational \<and> \<not> (\<forall> x. speed x \<le> speed human)"
  using the_best_arrangement_is_relative_to_form_and_operation[where humanBody=human and rationalActivity=rational and proximateEnd=proximateEnd and fittedFor=fitted and wiselyFormed=wise, OF assms(1-3)] assms(4) by (metis not_less)

lemma a_material_condition_required_for_one_sensory_function_can_less_well_serve_another:
  fixes human :: "'body"
    and substantialBrain supportsInnerSense coolsHeart moist retainsSharpSmell :: "'body \<Rightarrow> bool"
  assumes "substantialBrain human"
    "\<forall> b. substantialBrain b \<longrightarrow> supportsInnerSense b \<and> coolsHeart b \<and> moist b"
    "\<forall> b. moist b \<longrightarrow> \<not> retainsSharpSmell b"
  shows "(supportsInnerSense human \<and> coolsHeart human \<and> \<not> retainsSharpSmell human) \<and> \<not> (\<forall> b. supportsInnerSense b \<longrightarrow> retainsSharpSmell b)"
  using assms by blast

lemma the_hands_capacity_to_prepare_further_tools_can_extend_past_any_fixed_inventory_of_inborn_protection:
  fixes upper :: "nat"
    and canMake inborn :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. canMake n"
    "\<forall> n. inborn n \<longrightarrow> n \<le> upper"
  shows "(\<exists> n. canMake n \<and> \<not> inborn n) \<and> \<not> (\<forall> n. canMake n \<longrightarrow> inborn n) \<and> canMake (upper + 1)"
  using a_hand_able_to_make_instruments_for_further_ends_need_not_come_equipped_with_one_inborn_instrument_for_every_end[where upper=upper and canMake=canMake and equipped=inborn, OF assms] assms(1) by blast

lemma seeing_what_is_above_and_below_and_supporting_internal_sensation_are_two_distinct_purposes_assigned_to_an_erect_head:
  fixes sky food :: "'object"
    and visible solelyForFood :: "'object \<Rightarrow> bool"
    and elevatedBrain innerExercise :: "bool"
  assumes "visible sky \<and> visible food"
    "\<not> solelyForFood sky"
    "elevatedBrain"
    "elevatedBrain \<longrightarrow> innerExercise"
  shows "(visible sky \<and> visible food \<and> innerExercise) \<and> \<not> (\<forall> x. visible x \<longrightarrow> solelyForFood x)"
  using assms by blast

lemma the_use_of_forelimbs_for_walking_and_of_the_mouth_for_grasping_food_has_different_consequences_for_manual_work_and_speech:
  fixes prone :: "'posture"
    and walksOnHands freeHands feedsByMouth thickLips speech :: "'posture \<Rightarrow> bool"
  assumes "walksOnHands prone"
    "\<forall> p. walksOnHands p \<longrightarrow> \<not> freeHands p"
    "\<forall> p. walksOnHands p \<longrightarrow> feedsByMouth p"
    "\<forall> p. feedsByMouth p \<longrightarrow> thickLips p"
    "\<forall> p. thickLips p \<longrightarrow> \<not> speech p"
  shows "(\<not> freeHands prone \<and> \<not> speech prone) \<and> feedsByMouth prone"
  using assms by blast

lemma shared_vertical_outline_conceals_the_opposed_location_of_the_nutritive_ends_of_trees_and_humans:
  fixes tree human beast :: "'organism"
    and root head side :: "'position"
    and intake :: "'organism \<Rightarrow> 'position"
    and vertical :: "'organism \<Rightarrow> bool"
  assumes "vertical tree \<and> vertical human"
    "intake tree = root \<and> intake human = head \<and> intake beast = side"
    "root \<noteq> head \<and> root \<noteq> side \<and> head \<noteq> side"
  shows "(intake tree \<noteq> intake human \<and> intake tree \<noteq> intake beast \<and> intake human \<noteq> intake beast) \<and> \<not> (\<forall> x y. vertical x \<longrightarrow> vertical y \<longrightarrow> intake x = intake y)"
  using assms by metis

end
