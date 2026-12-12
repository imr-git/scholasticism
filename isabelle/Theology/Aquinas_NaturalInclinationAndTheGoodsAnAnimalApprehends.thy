theory Aquinas_NaturalInclinationAndTheGoodsAnAnimalApprehends
  imports Aquinas_ConscienceAsTestimonyDirectionAndJudgmentAfterAnAct
begin

lemma the_universality_of_an_end_does_not_identify_how_a_living_knower_and_an_inanimate_thing_are_directed_to_it:
  fixes fire animal :: "'person"
    and inclined knowsObject :: "'person \<Rightarrow> bool"
  assumes "inclined fire \<and> \<not> knowsObject fire"
    "inclined animal \<and> knowsObject animal"
  shows "(inclined fire \<and> inclined animal \<and> fire \<noteq> animal) \<and> \<not> (\<forall> p. inclined p \<longrightarrow> knowsObject p)"
  using assms by metis

lemma the_inference_from_one_thing_known_and_desired_to_one_power_needs_identity_to_follow_the_material_object_alone:
  fixes knowing wanting :: "'person"
    and fruit :: "'kind"
    and material aspect :: "'person \<Rightarrow> 'kind"
  assumes "material knowing = fruit \<and> material wanting = fruit"
    "aspect knowing \<noteq> aspect wanting"
  shows "(material knowing = material wanting \<and> knowing \<noteq> wanting) \<and> \<not> (\<forall> p q. material p = material q \<longrightarrow> aspect p = aspect q)"
  by (rule knowing_a_thing_and_desiring_it_can_share_their_material_object_with_different_formal_aspects[where knowledge=knowing and desire=wanting and fruit=fruit and material=material and aspect=aspect, OF assms])

lemma each_facultys_orientation_to_its_own_object_leaves_open_a_desire_for_the_good_of_the_animal_as_a_whole:
  fixes sight hearing :: "'person"
    and remedy :: "'kind"
    and fits :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and benefits :: "'kind \<Rightarrow> bool"
  assumes "benefits remedy"
    "\<not> fits sight remedy \<and> \<not> fits hearing remedy"
  shows "(\<exists> k. benefits k \<and> \<not> fits sight k \<and> \<not> fits hearing k) \<and> \<not> (\<forall> k. benefits k \<longrightarrow> fits sight k \<or> fits hearing k)"
  using assms by blast

lemma the_common_presence_of_cognition_and_desire_among_sensing_animals_does_not_identify_the_office_of_each:
  fixes sense appetite :: "'person"
    and learns tends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and pleasant :: "'kind"
  assumes "learns sense pleasant"
    "tends appetite pleasant"
    "\<not> tends sense pleasant"
  shows "(learns sense pleasant \<and> tends appetite pleasant \<and> sense \<noteq> appetite) \<and> (\<exists> k. learns sense k \<and> tends appetite k)"
  using assms by metis

lemma one_natural_form_can_fix_an_inclination_while_a_knower_receives_forms_of_things_distinct_from_itself:
  fixes knower :: "'person"
    and own other :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
    and receives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "nature knower = own"
    "receives knower other"
    "own \<noteq> other"
  shows "(receives knower other \<and> nature knower \<noteq> other) \<and> \<not> (\<forall> p k. receives p k \<longrightarrow> nature p = k)"
  using assms by blast

lemma the_knowers_reception_of_forms_and_the_divine_preexistence_of_exemplars_are_different_relations_to_one_created_thing:
  fixes human god :: "'person"
    and tree :: "'kind"
    and receives grounds :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "receives human tree"
    "grounds god tree"
    "\<not> grounds human tree"
  shows "(receives human tree \<and> grounds god tree \<and> human \<noteq> god) \<and> \<not> (\<forall> p k. receives p k \<longrightarrow> grounds p k)"
  using assms by metis

lemma the_apprehended_good_can_extend_an_animals_desire_beyond_the_natural_direction_of_its_nonknowing_powers:
  fixes animal :: "'person"
    and food :: "'kind"
    and presentedAsDesirable fixed desired :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and appetite :: "'person \<Rightarrow> bool"
  assumes "presentedAsDesirable animal food"
    "\<not> fixed animal food"
    "\<forall> p k. presentedAsDesirable p k \<longrightarrow> desired p k"
    "\<forall> p. (\<exists> k. desired p k \<and> \<not> fixed p k) \<longrightarrow> appetite p"
  shows "appetite animal \<and> \<not> (\<forall> k. desired animal k \<longrightarrow> fixed animal k)"
  proof -
  note h = apprehended_forms_ground_appetite_beyond_natural_inclination[where animal=animal and food=food and cognized=presentedAsDesirable and naturallyFixed=fixed and desired=desired, OF assms(1-3)]
  show ?thesis using h assms by blast
qed

lemma a_feature_common_to_knowers_and_nonknowers_can_take_a_mode_specific_to_knowers:
  fixes animal fire :: "'person"
    and tends knows seeksAsKnown :: "'person \<Rightarrow> bool"
  assumes "tends animal \<and> seeksAsKnown animal"
    "tends fire \<and> \<not> knows fire"
    "\<forall> p. seeksAsKnown p \<longrightarrow> knows p"
  shows "(knows animal \<and> \<not> seeksAsKnown fire) \<and> \<not> (\<forall> p. tends p \<longrightarrow> seeksAsKnown p)"
  using assms by blast

lemma one_material_subject_can_ground_two_formally_distinct_acts_under_its_intelligibility_and_its_suitability:
  fixes knowing desiring :: "'person"
    and object :: "'kind"
    and material aspect faculty :: "'person \<Rightarrow> 'kind"
  assumes "material knowing = object \<and> material desiring = object"
    "aspect knowing \<noteq> aspect desiring"
    "\<forall> a b. faculty a = faculty b \<longrightarrow> aspect a = aspect b"
  shows "material knowing = material desiring \<and> faculty knowing \<noteq> faculty desiring"
  using assms by metis

lemma an_object_can_be_desired_for_the_whole_animal_even_if_one_sensory_faculty_would_prefer_another_object:
  fixes medicine :: "'kind"
    and suitsSense suitsAnimal desired :: "'kind \<Rightarrow> bool"
  assumes "\<not> suitsSense medicine"
    "suitsAnimal medicine"
    "\<forall> x. suitsAnimal x \<longrightarrow> desired x"
  shows "(desired medicine \<and> \<not> suitsSense medicine) \<and> \<not> (\<forall> x. desired x \<longrightarrow> suitsSense x)"
  using assms by blast

end
