theory Aquinas_TheColourOfAnAppleAndThreeDegreesOfAbstraction
  imports Aquinas_TheCraftsmansKnifeAndTheDreamersIncompleteJudgment Aquinas_TheTwoTestsOfMeaningInJeromesLetterAndLombardsQuotation
begin

lemma a_false_judgment_of_separate_existence_does_not_follow_from_focusing_on_one_of_two_jointly_present_features:
  fixes colour bearing :: "'feature"
    and real considers denies :: "'feature \<Rightarrow> bool"
  assumes "real colour \<and> real bearing"
    "considers colour \<and> \<not> considers bearing"
    "\<not> denies bearing"
  shows "(real bearing \<and> \<not> considers bearing \<and> \<not> denies bearing) \<and> \<not> (\<forall> x. \<not> considers x \<longrightarrow> denies x)"
  using assms by blast

lemma the_presence_of_matter_in_a_definition_does_not_require_the_definite_matter_of_this_single_member:
  fixes one two :: "'human"
    and bone :: "'human \<Rightarrow> 'bone"
    and fleshAndBone :: "'human \<Rightarrow> bool"
  assumes "fleshAndBone one \<and> fleshAndBone two"
    "bone one \<noteq> bone two"
  shows "(\<exists> x. fleshAndBone x \<and> bone x \<noteq> bone one) \<and> \<not> (\<forall> x y. fleshAndBone x \<longrightarrow> fleshAndBone y \<longrightarrow> bone x = bone y)"
  using assms by metis

lemma a_likeness_between_two_cognitive_relations_does_not_alone_transfer_their_modes_of_impression:
  fixes sight thinking :: "'channel"
    and givesObject sharesMaterialMode :: "'channel \<Rightarrow> bool"
  assumes "givesObject sight \<and> givesObject thinking"
    "sharesMaterialMode sight \<and> \<not> sharesMaterialMode thinking"
  shows "sight \<noteq> thinking \<and> \<not> (\<forall> c. givesObject c \<longrightarrow> sharesMaterialMode c)"
  using assms by blast

lemma receiving_a_species_and_illuminating_a_phantasm_leave_open_the_further_operation_made_possible_by_illumination:
  fixes recipient agent :: "'office"
    and receives illuminates abstracts :: "'office \<Rightarrow> bool"
  assumes "receives recipient \<and> illuminates agent"
    "\<not> abstracts recipient"
    "abstracts agent"
  shows "(receives recipient \<and> \<not> abstracts recipient) \<and> \<not> (\<forall> x. illuminates x \<longrightarrow> \<not> abstracts x) \<and> recipient \<noteq> agent"
  using assms by blast

lemma thinking_a_nature_in_an_image_is_compatible_with_having_abstracted_the_species_from_that_image:
  fixes horse :: "'image"
    and sourceAtAcquisition usedAtExercise :: "'image \<Rightarrow> bool"
  assumes "sourceAtAcquisition horse"
    "usedAtExercise horse"
  shows "(sourceAtAcquisition horse \<and> usedAtExercise horse) \<and> \<not> (\<forall> i. usedAtExercise i \<longrightarrow> \<not> sourceAtAcquisition i)"
  using assms by blast

lemma the_grasp_of_a_material_feature_under_a_formal_description_can_be_shared_by_individuals_with_different_matter:
  fixes one two :: "'individual"
    and matter :: "'individual \<Rightarrow> 'matter"
    and species :: "'individual \<Rightarrow> 'species"
  assumes "species one = species two"
    "matter one \<noteq> matter two"
  shows "(\<exists> x y. species x = species y \<and> matter x \<noteq> matter y) \<and> \<not> (\<exists> determine. \<forall> x. determine (species x) = matter x)"
  using assms by metis

lemma the_three_cognitive_grades_can_be_distinguished_by_which_two_relations_the_power_bears_to_the_body:
  fixes sense human angel :: "'power"
    and usesOrgan joinedToBody :: "'power \<Rightarrow> bool"
  assumes "usesOrgan sense \<and> joinedToBody sense"
    "\<not> usesOrgan human \<and> joinedToBody human"
    "\<not> usesOrgan angel \<and> \<not> joinedToBody angel"
  shows "(sense \<noteq> human \<and> human \<noteq> angel \<and> sense \<noteq> angel) \<and> \<not> (\<forall> x. \<not> usesOrgan x \<longrightarrow> \<not> joinedToBody x)"
  using assms by blast

lemma material_particulars_can_supply_a_common_intelligible_nature_and_a_path_to_thinking_beyond_the_particular:
  fixes phantasm :: "'image"
    and stone cause :: "'content"
    and presents :: "'image \<Rightarrow> 'content \<Rightarrow> bool"
    and particular :: "'image \<Rightarrow> bool"
    and considersApart abstracted :: "'content \<Rightarrow> 'image \<Rightarrow> bool"
    and comparable :: "'content \<Rightarrow> 'content \<Rightarrow> bool"
    and canApproach :: "'content \<Rightarrow> bool"
  assumes "presents phantasm stone"
    "particular phantasm"
    "considersApart stone phantasm"
    "\<forall> i f. presents i f \<longrightarrow> particular i \<longrightarrow> considersApart f i \<longrightarrow> abstracted f i"
    "comparable stone cause"
    "\<forall> f z i. abstracted f i \<longrightarrow> comparable f z \<longrightarrow> canApproach z"
  shows "abstracted stone phantasm \<and> canApproach cause"
  proof -
  note h = abstraction_leaves_individuating_matter_out_of_consideration[where image=phantasm and nature=stone and presents=presents and individuallyConditioned=particular and understoodApart=considersApart and abstractedFrom=abstracted, OF assms(1-4)]
  show ?thesis using h assms by blast
qed

lemma the_colour_predicate_can_be_considered_independently_of_this_apple_although_a_judgment_denying_its_presence_in_the_apple_is_false:
  fixes apple cloth :: "'bearer"
    and red :: "'colour"
    and hasColour :: "'bearer \<Rightarrow> 'colour \<Rightarrow> bool"
  assumes "hasColour apple red"
    "hasColour cloth red"
    "apple \<noteq> cloth"
  shows "\<not> (\<forall> x. hasColour x red \<longrightarrow> x = apple) \<and> \<not> (\<not> hasColour apple red) \<and> (\<exists> x. x \<noteq> apple \<and> hasColour x red)"
  using assms by metis

lemma natural_mathematical_and_transcendental_considerations_leave_different_material_conditions_out_of_their_accounts:
  fixes natural mathematical metaphysical :: "'study"
    and designated sensible commonSubject :: "'condition"
    and requires :: "'study \<Rightarrow> 'condition \<Rightarrow> bool"
  assumes "\<not> requires natural designated \<and> requires natural sensible"
    "\<not> requires mathematical sensible \<and> requires mathematical commonSubject"
    "\<not> requires metaphysical commonSubject \<and> \<not> requires metaphysical sensible"
  shows "(natural \<noteq> mathematical \<and> mathematical \<noteq> metaphysical \<and> natural \<noteq> metaphysical) \<and> sensible \<noteq> commonSubject \<and> designated \<noteq> sensible"
  using assms by blast

lemma the_image_and_the_resulting_intelligible_likeness_can_agree_in_nature_without_being_one_form_moved_between_subjects:
  fixes phantasm species :: "'representation"
    and represents :: "'representation \<Rightarrow> 'content"
    and individualized :: "'representation \<Rightarrow> bool"
  assumes "represents phantasm = represents species"
    "individualized phantasm \<and> \<not> individualized species"
  shows "(represents phantasm = represents species \<and> phantasm \<noteq> species) \<and> \<not> (\<forall> x y. represents x = represents y \<longrightarrow> x = y)"
  using assms by blast

lemma the_agent_and_the_phantasm_supply_complementary_conditions_for_abstracting_a_determinate_form:
  fixes soul image :: "'person"
    and immateriality content :: "'kind"
    and actual :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actual soul immateriality \<and> \<not> actual soul content"
    "actual image content \<and> \<not> actual image immateriality"
  shows "(actual soul immateriality \<and> actual image content) \<and> (immateriality \<noteq> content \<and> soul \<noteq> image)"
  proof -
  note h = the_soul_and_the_phantasm_have_complementary_actualities_under_immateriality_and_under_determinate_content[where soul=soul and image=image and immateriality=immateriality and content=content and actual=actual, OF assms]
  show ?thesis using h assms by blast
qed

lemma abstraction_concerning_a_universal_and_an_exercise_of_thought_returning_to_its_particular_can_belong_to_one_act:
  fixes learner :: "'mind"
    and nature :: "'content"
    and understands inParticular usesImage hasAbstracted :: "'mind \<Rightarrow> 'content \<Rightarrow> bool"
  assumes "understands learner nature"
    "\<forall> x f. understands x f \<longrightarrow> inParticular x f"
    "\<forall> x f. inParticular x f \<longrightarrow> usesImage x f"
    "hasAbstracted learner nature"
  shows "(hasAbstracted learner nature \<and> usesImage learner nature) \<and> \<not> (\<forall> x f. hasAbstracted x f \<longrightarrow> \<not> usesImage x f)"
  proof -
  note h = embodied_understanding_requires_a_return_to_phantasms[where mind=learner and nature=nature and understands=understands and considersInParticular=inParticular and turnsToImage=usesImage, OF assms(1-3)]
  show ?thesis using h assms by blast
qed

end
