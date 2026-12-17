theory Aquinas_SensationImageryAndTheGroundsOfAnIntellectualJudgment
  imports Aquinas_TheLightOfJudgmentAndTheNaturalHistoryOfAnimals
begin

lemma the_change_of_a_sensed_body_excludes_a_permanently_fixed_measurement_without_excluding_a_stable_judgment_about_its_change:
  fixes early late :: "'time"
    and length :: "'time \<Rightarrow> nat"
  assumes "length early < length late"
  shows "\<not> (\<exists> n. \<forall> t. length t = n) \<and> (\<exists> s t. length s < length t)"
  using assms by (metis less_irrefl)

lemma the_same_sensible_appearance_in_waking_and_dreaming_cannot_by_itself_indicate_whether_the_object_is_present:
  fixes waking dream :: "'case"
    and appearance :: "'case \<Rightarrow> 'appearance"
    and present :: "'case \<Rightarrow> bool"
  assumes "appearance waking = appearance dream"
    "present waking \<and> \<not> present dream"
  shows "\<not> (\<exists> judge. \<forall> c. judge (appearance c) \<longleftrightarrow> present c)"
  using assms by metis

lemma the_spirit_forming_its_image_after_a_first_sight_does_not_entail_the_absence_of_external_notice:
  fixes seeing remembering :: "'stage"
    and objectPresent hasImage receivesNotice :: "'stage \<Rightarrow> bool"
  assumes "objectPresent seeing \<and> receivesNotice seeing"
    "\<not> objectPresent remembering \<and> hasImage remembering"
    "\<forall> s. receivesNotice s \<longrightarrow> hasImage s"
  shows "(hasImage seeing \<and> hasImage remembering) \<and> \<not> (\<forall> s. hasImage s \<longrightarrow> objectPresent s) \<and> seeing \<noteq> remembering"
  using assms by blast

lemma a_truth_about_objects_beyond_sense_refutes_the_sufficiency_of_a_purely_sensory_source_only_with_a_range_premise:
  fixes truth :: "'content"
    and understood sensed usesImage :: "'content \<Rightarrow> bool"
    and completeBySense :: "bool"
  assumes "understood truth \<and> \<not> sensed truth"
    "\<forall> x. completeBySense \<longrightarrow> understood x \<longrightarrow> sensed x"
    "usesImage truth"
  shows "\<not> completeBySense \<and> (understood truth \<and> usesImage truth)"
  using assms by blast

lemma repeated_perceptions_may_give_one_experience_while_a_further_step_forms_the_general_judgment:
  fixes callias socrates :: "'case"
    and helped remembered fitsKind :: "'case \<Rightarrow> bool"
    and hasExperience universalArt :: "bool"
  assumes "callias \<noteq> socrates"
    "helped callias \<and> helped socrates"
    "\<forall> x. helped x \<longrightarrow> remembered x"
    "remembered callias \<longrightarrow> remembered socrates \<longrightarrow> hasExperience"
    "(\<forall> x. fitsKind x \<longrightarrow> helped x) \<longrightarrow> universalArt"
  shows "hasExperience \<and> ((\<forall> x. fitsKind x \<longrightarrow> helped x) \<longrightarrow> universalArt) \<and> (\<exists> x y. x \<noteq> y \<and> remembered x \<and> remembered y)"
  using assms by blast

lemma a_thought_of_truth_itself_is_a_counterexample_to_the_universal_account_in_terms_of_an_incoming_bodily_image:
  fixes truth :: "'thought"
    and conceived :: "'thought \<Rightarrow> bool"
    and film :: "'body \<Rightarrow> 'thought \<Rightarrow> bool"
  assumes "conceived truth"
    "\<not> (\<exists> b. film b truth)"
  shows "\<not> (\<forall> t. conceived t \<longrightarrow> (\<exists> b. film b t)) \<and> (\<exists> t. conceived t \<and> (\<forall> b. \<not> film b t))"
  using assms by blast

lemma the_platonic_report_makes_the_change_of_an_organ_a_prompt_while_an_internal_power_forms_the_likeness:
  fixes body organ soul :: "'subject"
    and alters prompts forms :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes "alters body organ"
    "\<forall> x. alters x organ \<longrightarrow> prompts organ soul"
    "\<forall> x. prompts x soul \<longrightarrow> forms soul soul"
    "\<not> forms body soul"
  shows "(prompts organ soul \<and> forms soul soul) \<and> \<not> (\<forall> x. alters x organ \<longrightarrow> forms x soul)"
  using assms by blast

lemma sense_as_a_joint_act_and_understanding_as_organ_independent_give_different_direct_targets_for_the_same_sensible_cause:
  fixes sense intellect :: "'faculty"
    and usesOrgan affectedByBody :: "'faculty \<Rightarrow> bool"
  assumes "usesOrgan sense \<and> affectedByBody sense"
    "\<not> usesOrgan intellect"
    "\<forall> f. affectedByBody f \<longrightarrow> usesOrgan f"
  shows "(affectedByBody sense \<and> \<not> affectedByBody intellect) \<and> sense \<noteq> intellect"
  using assms by blast

lemma an_image_can_supply_a_determinate_content_to_abstraction_without_being_a_sufficient_cause_of_actual_understanding:
  fixes image :: "'image"
    and kind :: "'content"
    and sensible :: "'image \<Rightarrow> bool"
    and represents :: "'image \<Rightarrow> 'content \<Rightarrow> bool"
    and abstracted actual :: "'content \<Rightarrow> bool"
    and sufficient :: "'image \<Rightarrow> bool"
  assumes "sensible image"
    "represents image kind"
    "\<forall> i f. sensible i \<longrightarrow> represents i f \<longrightarrow> abstracted f"
    "\<forall> f. abstracted f \<longrightarrow> actual f"
    "\<forall> i f. represents i f \<longrightarrow> abstracted f \<longrightarrow> \<not> sufficient i"
  shows "(actual kind \<and> \<not> sufficient image) \<and> (\<exists> i. sensible i \<and> represents i kind \<and> \<not> sufficient i)"
  proof -
  note h = sensory_origin_and_intellectual_actualization_both_contribute[where image=image and nature=kind and sensible=sensible and represents=represents and abstracted=abstracted and actual=actual and sufficientAlone=sufficient, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_discriminating_intellectual_judgment_can_use_sensory_evidence_which_alone_cannot_distinguish_a_dream:
  fixes waking dream :: "'case"
    and appearance :: "'case \<Rightarrow> 'appearance"
    and verified :: "'case \<Rightarrow> bool"
  assumes "appearance waking = appearance dream"
    "verified waking \<and> \<not> verified dream"
  shows "waking \<noteq> dream \<and> \<not> (\<exists> f. \<forall> c. f (appearance c) \<longleftrightarrow> verified c)"
  proof -
  note h = the_same_sensible_appearance_in_waking_and_dreaming_cannot_by_itself_indicate_whether_the_object_is_present[where waking=waking and dream=dream and appearance=appearance and present=verified, OF assms]
  show ?thesis using h assms by blast
qed

lemma forming_a_new_combination_of_seen_parts_does_not_entail_having_previously_sensed_the_whole_compound:
  fixes gold mountain :: "'part"
    and goldenMountain :: "'image"
    and sensedPart :: "'part \<Rightarrow> bool"
    and sensedWhole formsImage :: "'image \<Rightarrow> bool"
    and combines :: "'part \<Rightarrow> 'part \<Rightarrow> 'image \<Rightarrow> bool"
  assumes "sensedPart gold \<and> sensedPart mountain"
    "combines gold mountain goldenMountain"
    "\<forall> x y i. sensedPart x \<longrightarrow> sensedPart y \<longrightarrow> combines x y i \<longrightarrow> formsImage i"
    "\<not> sensedWhole goldenMountain"
  shows "(formsImage goldenMountain \<and> \<not> sensedWhole goldenMountain) \<and> \<not> (\<forall> i. formsImage i \<longrightarrow> sensedWhole i)"
  using assms by blast

lemma the_range_of_a_contributing_sensory_power_can_be_narrower_than_the_range_of_intellectual_judgment:
  fixes sensible truth :: "'content"
    and sensed understood :: "'content \<Rightarrow> bool"
    and supports :: "'content \<Rightarrow> 'content \<Rightarrow> bool"
  assumes "sensed sensible \<and> supports sensible truth"
    "understood truth \<and> \<not> sensed truth"
  shows "(\<exists> x. sensed x \<and> supports x truth) \<and> \<not> (\<forall> x. understood x \<longrightarrow> sensed x) \<and> sensible \<noteq> truth"
  using assms by blast

end
