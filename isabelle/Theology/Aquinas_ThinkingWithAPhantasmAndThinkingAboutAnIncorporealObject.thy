theory Aquinas_ThinkingWithAPhantasmAndThinkingAboutAnIncorporealObject
  imports Aquinas_SensationImageryAndTheGroundsOfAnIntellectualJudgment
begin

lemma a_form_retained_while_attention_is_elsewhere_supplies_one_actuality_without_the_present_exercise_of_that_understanding:
  fixes music geometry :: "'kind"
    and retains cherishes considers :: "'kind \<Rightarrow> bool"
  assumes "retains music \<and> cherishes music"
    "considers geometry \<and> \<not> considers music"
  shows "(retains music \<and> \<not> considers music) \<and> \<not> (\<forall> x. retains x \<longrightarrow> considers x) \<and> music \<noteq> geometry"
  proof -
  note h = habitual_knowledge_can_remain_when_attention_moves_from_music_to_geometry[where music=music and geometry=geometry and knows=retains and loves=cherishes and attends=considers, OF assms]
  show ?thesis using h assms by blast
qed

lemma imagining_an_absent_object_removes_the_need_for_present_sensation_while_leaving_a_particular_image_available:
  fixes recall :: "'stage"
    and objectPresent hasParticularImage imagines :: "'stage \<Rightarrow> bool"
  assumes "\<not> objectPresent recall"
    "hasParticularImage recall"
    "\<forall> t. hasParticularImage t \<longrightarrow> imagines t"
  shows "(imagines recall \<and> hasParticularImage recall \<and> \<not> objectPresent recall) \<and> \<not> (\<forall> t. imagines t \<longrightarrow> objectPresent t)"
  using assms by blast

lemma cognition_of_truth_without_an_image_of_truth_refutes_a_requirement_of_direct_depiction:
  fixes truth :: "'object"
    and thinks :: "'object \<Rightarrow> bool"
    and depicts :: "'image \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "thinks truth"
    "\<forall> i. \<not> depicts i truth"
  shows "\<not> (\<forall> x. thinks x \<longrightarrow> (\<exists> i. depicts i x)) \<and> (\<exists> x. thinks x \<and> (\<forall> i. \<not> depicts i x))"
  using assms by blast

lemma the_rule_requiring_an_image_for_thought_in_the_embodied_condition_does_not_extend_unchanged_to_every_mode_of_cognition:
  fixes joined separated :: "'kind"
    and embodied thinks usesImage :: "'kind \<Rightarrow> bool"
  assumes "embodied joined \<and> thinks joined"
    "\<forall> t. embodied t \<longrightarrow> thinks t \<longrightarrow> usesImage t"
    "thinks separated \<and> \<not> usesImage separated"
  shows "(thinks joined \<and> usesImage joined) \<and> \<not> (\<forall> t. thinks t \<longrightarrow> usesImage t) \<and> joined \<noteq> separated"
  proof -
  note h = the_image_requirement_for_thought_in_union_is_compatible_with_a_different_mode_of_thinking_after_separation[where joined=joined and separated=separated and embodied=embodied and thinks=thinks and usesImage=usesImage, OF assms]
  show ?thesis using h assms by blast
qed

lemma interference_with_the_use_of_old_learning_supplies_stronger_evidence_than_a_failure_to_acquire_a_new_lesson:
  fixes healthy impaired :: "'stage"
    and retained support exercises :: "'stage \<Rightarrow> bool"
  assumes "retained healthy \<and> retained impaired"
    "exercises healthy \<and> support healthy"
    "\<not> support impaired \<and> \<not> exercises impaired"
  shows "\<not> (\<forall> t. retained t \<longrightarrow> exercises t) \<and> (retained impaired \<and> \<not> support impaired) \<and> healthy \<noteq> impaired"
  using assms by blast

lemma the_students_own_particular_image_can_realize_a_teachers_example_without_the_two_intellects_sharing_one_image:
  fixes first second :: "'learner"
    and one two :: "'image"
    and nature :: "'content"
    and forms :: "'learner \<Rightarrow> 'image \<Rightarrow> bool"
    and depicts :: "'image \<Rightarrow> 'content \<Rightarrow> bool"
    and considers :: "'learner \<Rightarrow> 'content \<Rightarrow> bool"
  assumes "forms first one \<and> forms second two"
    "depicts one nature \<and> depicts two nature"
    "one \<noteq> two"
    "\<forall> p i n. forms p i \<longrightarrow> depicts i n \<longrightarrow> considers p n"
  shows "(considers first nature \<and> considers second nature) \<and> (\<exists> i j. i \<noteq> j \<and> depicts i nature \<and> depicts j nature)"
  using assms by blast

lemma a_material_nature_known_as_existing_in_a_particular_supplies_the_middle_term_for_a_return_to_a_phantasm:
  fixes learner :: "'mind"
    and horse :: "'content"
    and understands considersInParticular turnsToImage :: "'mind \<Rightarrow> 'content \<Rightarrow> bool"
  assumes "understands learner horse"
    "\<forall> x f. understands x f \<longrightarrow> considersInParticular x f"
    "\<forall> x f. considersInParticular x f \<longrightarrow> turnsToImage x f"
  shows "(considersInParticular learner horse \<and> turnsToImage learner horse) \<and> \<not> (\<forall> f. understands learner f \<longrightarrow> \<not> turnsToImage learner f)"
  proof -
  note h = embodied_understanding_requires_a_return_to_phantasms[where mind=learner and nature=horse and understands=understands and considersInParticular=considersInParticular and turnsToImage=turnsToImage, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_preserved_species_can_be_habitually_available_both_before_and_during_its_exercise:
  fixes resting studying :: "'stage"
    and retains consultsImage considers :: "'stage \<Rightarrow> bool"
  assumes "retains resting \<and> retains studying"
    "\<not> consultsImage resting \<and> consultsImage studying"
    "\<forall> t. considers t \<longleftrightarrow> retains t \<and> consultsImage t"
  shows "(\<not> considers resting \<and> considers studying) \<and> \<not> (\<forall> t. retains t \<longrightarrow> considers t)"
  using assms by blast

lemma a_phantasm_already_presents_a_particular_which_an_intelligible_species_can_represent_only_generally:
  fixes first second :: "'individual"
    and kind :: "'species"
    and representedBy :: "'individual \<Rightarrow> 'species \<Rightarrow> bool"
    and pictured :: "'individual \<Rightarrow> bool"
  assumes "representedBy first kind \<and> representedBy second kind"
    "pictured first \<and> \<not> pictured second"
  shows "first \<noteq> second \<and> \<not> (\<forall> x y s. representedBy x s \<longrightarrow> representedBy y s \<longrightarrow> (pictured x \<longleftrightarrow> pictured y))"
  using assms by blast

lemma an_image_of_a_sensible_effect_can_support_thinking_of_its_cause_without_picturing_the_cause:
  fixes effect cause :: "'object"
    and image :: "'image"
    and depicts :: "'image \<Rightarrow> 'object \<Rightarrow> bool"
    and fromEffect :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and supports :: "'image \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "depicts image effect"
    "fromEffect effect cause"
    "\<forall> i e c. depicts i e \<longrightarrow> fromEffect e c \<longrightarrow> supports i c"
    "\<forall> i. \<not> depicts i cause"
  shows "(supports image cause \<and> \<not> depicts image cause) \<and> \<not> (\<forall> i x. supports i x \<longrightarrow> depicts i x)"
  using assms by blast

end
