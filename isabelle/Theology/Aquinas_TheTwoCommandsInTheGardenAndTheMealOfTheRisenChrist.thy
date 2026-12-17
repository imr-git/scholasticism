theory Aquinas_TheTwoCommandsInTheGardenAndTheMealOfTheRisenChrist
  imports Aquinas_TheSensationOfAnIntactBodyAndTheDrawingOfAdamsRib
begin

lemma partial_loss_requiring_replacement_is_compatible_with_continued_life_of_the_whole:
  fixes stock loss :: "nat"
  assumes "0 < loss \<and> loss < stock"
  shows "0 < stock - loss \<and> stock - loss < stock \<and> stock - loss + loss = stock"
  using assms by arith

lemma a_nourishing_change_in_food_does_not_require_a_harmful_change_in_the_one_nourished:
  fixes food recipient :: "'entity"
    and altered harmed :: "'entity \<Rightarrow> bool"
  assumes "altered food \<and> \<not> harmed recipient"
  shows "(altered food \<and> \<not> harmed recipient) \<and> \<not> (\<forall> x y. altered x \<longrightarrow> harmed y)"
  using assms by blast

lemma preservation_on_every_obedient_course_does_not_make_food_dispensable_when_every_such_course_includes_eating:
  fixes obedient eats preserved :: "'course \<Rightarrow> bool"
    and adam :: "'course"
  assumes "obedient adam"
    "\<forall> c. obedient c \<longrightarrow> eats c"
    "\<forall> c. obedient c \<longrightarrow> preserved c"
  shows "(eats adam \<and> preserved adam) \<and> \<not> (\<exists> c. obedient c \<and> preserved c \<and> \<not> eats c)"
  using assms by blast

lemma the_presence_of_a_residue_does_not_by_itself_make_every_instance_of_nutrition_indecorous:
  fixes original :: "'course"
    and residue released indecorous :: "'course \<Rightarrow> bool"
  assumes "residue original"
    "\<forall> c. residue c \<longrightarrow> released c"
    "\<not> indecorous original"
  shows "(released original \<and> \<not> indecorous original) \<and> \<not> (\<forall> c. released c \<longrightarrow> indecorous c)"
  using assms by blast

lemma the_garden_precept_can_require_eating_from_allowed_trees_while_forbidding_the_tree_of_knowledge:
  fixes permitted forbidden :: "'tree"
    and mayEat mustAvoid :: "'tree \<Rightarrow> bool"
  assumes "mayEat permitted \<and> mustAvoid forbidden"
    "\<forall> t. mustAvoid t \<longrightarrow> \<not> mayEat t"
  shows "(mayEat permitted \<and> \<not> mayEat forbidden) \<and> permitted \<noteq> forbidden \<and> \<not> (\<forall> t. mayEat t)"
  using assms by blast

lemma original_animal_life_and_risen_life_differ_in_need_for_food_even_if_both_subjects_are_preserved:
  fixes initial finalState :: "'state"
    and animalLife spiritualLife needsFood :: "'state \<Rightarrow> bool"
  assumes "animalLife initial"
    "spiritualLife finalState"
    "\<forall> s. animalLife s \<longrightarrow> needsFood s"
    "\<forall> s. spiritualLife s \<longrightarrow> \<not> needsFood s"
  shows "(needsFood initial \<and> \<not> needsFood finalState) \<and> initial \<noteq> finalState"
  using animal_life_requires_nutrition_even_under_a_gift_of_preservation[where original=initial and risen=finalState and animalLife=animalLife and spiritualLife=spiritualLife and requiresFood=needsFood, OF assms] by blast

lemma the_risen_christs_demonstrative_meal_is_compatible_with_a_body_that_no_longer_depends_on_nourishment:
  fixes first risenChrist :: "'state"
    and innocent risen needsFood dies eats manifests :: "'state \<Rightarrow> bool"
  assumes "innocent first \<and> \<not> dies first"
    "\<forall> x. innocent x \<longrightarrow> needsFood x"
    "\<forall> x. risen x \<longrightarrow> \<not> needsFood x"
    "risen risenChrist"
    "eats risenChrist"
    "manifests risenChrist"
  shows "(needsFood first \<and> \<not> dies first) \<and> (eats risenChrist \<and> \<not> needsFood risenChrist) \<and> \<not> (\<forall> x. eats x \<longrightarrow> needsFood x)"
  using the_risen_christ_eating_to_show_his_flesh_does_not_restore_the_original_need_for_bodily_replenishment[where first=first and risenChrist=risenChrist and innocent=innocent and risen=risen and needsFood=needsFood and dies=dies and eats=eats and showsFlesh=manifests, OF assms] by blast

lemma the_need_to_replenish_a_partial_loss_follows_from_the_body_sustained_by_food_while_its_gift_of_preservation_is_external_to_its_tissues:
  fixes stock loss :: "nat"
  assumes "0 < loss \<and> loss < stock"
  shows "stock - loss < stock \<and> stock - loss + loss = stock"
  using partial_loss_requiring_replacement_is_compatible_with_continued_life_of_the_whole[where stock=stock and loss=loss, OF assms] by blast

lemma transformation_of_the_food_and_perfection_of_the_recipient_have_distinct_bearers_and_distinct_effects:
  fixes food person :: "'entity"
    and converted perfected harmed :: "'entity \<Rightarrow> bool"
  assumes "converted food \<and> perfected person"
    "\<forall> x. perfected x \<longrightarrow> \<not> harmed x"
  shows "(converted food \<and> \<not> harmed person) \<and> \<not> (\<forall> x y. converted x \<longrightarrow> harmed y)"
  using a_nourishing_change_in_food_does_not_require_a_harmful_change_in_the_one_nourished[where food=food and recipient=person and altered=converted and harmed=harmed] assms by blast

lemma omission_of_the_required_nourishment_and_eating_the_forbidden_fruit_give_two_ways_to_disobey_the_garden_precept:
  fixes fasting transgression :: "'course"
    and nourishes eatsForbidden obeys :: "'course \<Rightarrow> bool"
  assumes "\<not> nourishes fasting \<and> eatsForbidden transgression"
    "\<forall> c. obeys c \<longrightarrow> nourishes c"
    "\<forall> c. obeys c \<longrightarrow> \<not> eatsForbidden c"
  shows "\<not> obeys fasting \<and> \<not> obeys transgression \<and> \<not> (\<exists> c. obeys c \<and> \<not> nourishes c)"
  using assms by blast

lemma even_an_exact_ration_can_contain_a_part_unsuitable_for_nutrition:
  fixes needed useful residue :: "nat"
  assumes "useful = needed"
    "0 < residue"
  shows "needed < useful + residue \<and> useful + residue \<noteq> useful"
  using assms by arith

end
