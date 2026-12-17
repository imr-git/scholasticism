theory Aquinas_TheCraftsmansKnifeAndTheDreamersIncompleteJudgment
  imports Aquinas_ThinkingWithAPhantasmAndThinkingAboutAnIncorporealObject
begin

lemma ranking_an_intellectual_power_above_sense_is_compatible_with_a_judgment_that_requires_a_sensible_standard:
  fixes intellect sense :: "'faculty"
    and rank :: "'faculty \<Rightarrow> nat"
    and needs :: "'faculty \<Rightarrow> 'faculty \<Rightarrow> bool"
  assumes "rank sense < rank intellect"
    "needs intellect sense"
  shows "intellect \<noteq> sense \<and> \<not> (\<forall> x y. rank y < rank x \<longrightarrow> \<not> needs x y)"
  using assms by force

lemma a_valid_inference_in_a_dream_is_compatible_with_a_false_premise_about_the_subject_then_presented:
  fixes friend :: "'person"
    and present visits appearsPresent :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. present x \<longrightarrow> visits x"
    "appearsPresent friend \<and> \<not> present friend"
    "\<not> visits friend"
  shows "(present friend \<longrightarrow> visits friend) \<and> \<not> (\<forall> x. appearsPresent x \<longrightarrow> present x) \<and> \<not> (\<forall> x. appearsPresent x \<longrightarrow> visits x)"
  using assms by blast

lemma a_bodily_effect_of_a_dream_can_survive_the_absence_of_the_deliberate_consent_required_for_imputation:
  fixes dream awake :: "'event"
    and bodily agrees imputable :: "'event \<Rightarrow> bool"
  assumes "bodily dream \<and> bodily awake"
    "\<not> agrees dream \<and> agrees awake"
    "imputable awake"
    "\<forall> e. imputable e \<longrightarrow> agrees e"
  shows "(bodily dream \<and> \<not> imputable dream) \<and> (bodily awake \<and> imputable awake) \<and> \<not> (\<forall> e. bodily e \<longrightarrow> imputable e)"
  using assms by blast

lemma the_craftsmans_knowledge_of_a_design_is_incomplete_as_a_judgment_of_the_work_if_the_particular_knife_is_unknown:
  fixes smith :: "'inquiry"
    and design knowsWork complete :: "'inquiry \<Rightarrow> bool"
  assumes "design smith"
    "\<not> knowsWork smith"
    "\<forall> i. complete i \<longrightarrow> knowsWork i"
  shows "(design smith \<and> \<not> complete smith) \<and> \<not> (\<forall> i. design i \<longrightarrow> complete i)"
  using assms by blast

lemma the_aim_of_explaining_a_sensible_effect_makes_comparison_with_it_necessary_for_a_complete_natural_judgment:
  fixes sleeper :: "'mind"
    and full compares sensory :: "'mind \<Rightarrow> bool"
  assumes "\<forall> x. full x \<longrightarrow> compares x"
    "\<forall> x. compares x \<longrightarrow> sensory x"
    "\<not> sensory sleeper"
  shows "\<not> full sleeper \<and> \<not> (\<exists> x. full x \<and> \<not> sensory x)"
  proof -
  note h = suspension_of_sense_limits_complete_judgment[where dreamer=sleeper and perfectJudgment=full and comparesToThings=compares and sensoryAccess=sensory, OF assms]
  show ?thesis using h assms by blast
qed

lemma the_order_of_dignity_can_run_opposite_to_the_order_of_presentation_to_a_judge:
  fixes sense intellect :: "'faculty"
    and rank :: "'faculty \<Rightarrow> nat"
    and presents :: "'faculty \<Rightarrow> 'faculty \<Rightarrow> bool"
    and canJudge hasAccess :: "'faculty \<Rightarrow> bool"
  assumes "rank sense < rank intellect"
    "presents sense intellect"
    "\<forall> x y. presents x y \<longrightarrow> canJudge y \<longrightarrow> hasAccess x"
    "\<not> hasAccess sense"
  shows "(rank sense < rank intellect \<and> \<not> canJudge intellect) \<and> \<not> (\<forall> x y. rank x < rank y \<longrightarrow> canJudge y)"
  using assms by blast

lemma the_four_stages_of_the_sleep_account_differ_in_imagery_order_and_partial_discrimination:
  fixes deep confused ordered lucid :: "'stage"
    and imagery coherent distinguishes errs :: "'stage \<Rightarrow> bool"
  assumes "\<not> imagery deep"
    "imagery confused \<and> \<not> coherent confused"
    "coherent ordered \<and> \<not> distinguishes ordered"
    "distinguishes lucid \<and> errs lucid"
    "\<forall> t. coherent t \<longrightarrow> imagery t"
    "\<forall> t. distinguishes t \<longrightarrow> coherent t"
  shows "(deep \<noteq> confused \<and> confused \<noteq> ordered \<and> ordered \<noteq> lucid) \<and> (imagery lucid \<and> errs lucid) \<and> \<not> (\<forall> t. distinguishes t \<longrightarrow> \<not> errs t)"
  using assms by blast

lemma recognizing_one_dream_image_while_addressing_another_as_real_gives_a_counterexample_to_complete_dream_discrimination:
  fixes body friend :: "'appearance"
    and dreamed recognizedAsImage :: "'appearance \<Rightarrow> bool"
  assumes "dreamed body \<and> dreamed friend"
    "recognizedAsImage body \<and> \<not> recognizedAsImage friend"
  shows "(\<exists> x. dreamed x \<and> recognizedAsImage x) \<and> \<not> (\<forall> x. dreamed x \<longrightarrow> recognizedAsImage x) \<and> body \<noteq> friend"
  using assms by blast

end
