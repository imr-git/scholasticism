theory Aquinas_RememberingTheRichMansGoodsAndSeeingTheSameStoneMoreClearly
  imports Aquinas_PaulsPartialKnowledgeJeromesInvitationAndTheHabitThatRemains
begin

lemma denying_recollection_as_a_sensory_operation_excludes_reconsideration_only_if_every_return_to_an_earlier_object_uses_sensation:
  fixes theoremObject :: "'object"
    and retained reconsiders recallsSensation :: "'object \<Rightarrow> bool"
  assumes "retained theoremObject \<and> reconsiders theoremObject"
    "\<not> recallsSensation theoremObject"
  shows "(reconsiders theoremObject \<and> \<not> recallsSensation theoremObject) \<and> \<not> (\<forall> x. retained x \<longrightarrow> reconsiders x \<longrightarrow> recallsSensation x)"
  using assms by blast

lemma an_unchanged_received_form_can_be_exercised_under_two_different_conditions_of_its_subject:
  fixes joined apart :: "'state"
    and strength :: "'state \<Rightarrow> nat"
    and needsImage :: "'state \<Rightarrow> bool"
  assumes "strength joined = strength apart"
    "needsImage joined \<and> \<not> needsImage apart"
  shows "\<not> (\<forall> x y. strength x = strength y \<longrightarrow> (needsImage x \<longleftrightarrow> needsImage y))"
  using assms by blast

lemma similarity_of_the_acts_that_generate_and_follow_a_habit_does_not_by_itself_establish_identity_of_their_mode:
  fixes learning practiced :: "'act"
    and kindOf :: "'act \<Rightarrow> 'kind"
    and manner :: "'act \<Rightarrow> 'mode"
  assumes "kindOf learning = kindOf practiced"
    "manner learning \<noteq> manner practiced"
  shows "learning \<noteq> practiced \<and> \<not> (\<forall> x y. kindOf x = kindOf y \<longrightarrow> manner x = manner y)"
  using assms by blast

lemma abrahams_instruction_to_remember_presupposes_access_to_a_good_received_during_life:
  fixes goods :: "'item"
    and formerlyReceived commanded accessible :: "'item \<Rightarrow> bool"
  assumes "formerlyReceived goods"
    "commanded goods"
    "\<forall> x. commanded x \<longrightarrow> formerlyReceived x \<longrightarrow> accessible x"
  shows "(\<exists> x. formerlyReceived x \<and> accessible x) \<and> \<not> (\<forall> x. formerlyReceived x \<longrightarrow> \<not> accessible x)"
  using assms by blast

lemma two_acts_of_seeing_the_same_stone_can_share_their_object_and_differ_in_sharpness:
  fixes first second :: "'act"
    and stone :: "'object"
    and looksAt :: "'act \<Rightarrow> 'object"
    and sharpness :: "'act \<Rightarrow> nat"
  assumes "looksAt first = stone \<and> looksAt second = stone"
    "sharpness first < sharpness second"
  shows "looksAt first = looksAt second \<and> first \<noteq> second \<and> \<not> (\<forall> x y. looksAt x = looksAt y \<longrightarrow> sharpness x = sharpness y)"
  using assms by (metis less_irrefl)

lemma a_species_learned_during_life_can_ground_consideration_after_separation_under_a_mode_distinct_from_using_an_image:
  fixes oldForm :: "'species"
    and oldMode newMode :: "'mode"
    and retained :: "'species \<Rightarrow> bool"
    and accessible :: "'species \<Rightarrow> 'mode \<Rightarrow> bool"
    and needsImage :: "'mode \<Rightarrow> bool"
  assumes "retained oldForm"
    "\<forall> s. retained s \<longrightarrow> accessible s newMode"
    "needsImage oldMode"
    "\<not> needsImage newMode"
  shows "(retained oldForm \<and> accessible oldForm newMode) \<and> oldMode \<noteq> newMode \<and> \<not> (\<forall> m. accessible oldForm m \<longrightarrow> needsImage m)"
  proof -
  have change: "accessible oldForm newMode \<and> oldMode \<noteq> newMode" using retained_species_support_knowledge_in_a_new_mode[where species=oldForm and earlier=oldMode and later=newMode and retainedAcross=retained and knowableUnder=accessible and requiresPhantasm=needsImage, OF assms] .
  show ?thesis using change assms(1,4) by blast
qed

lemma an_unconsidered_learned_form_can_supply_intellectual_memory_when_no_sensory_recollection_occurs:
  fixes species :: "'item"
    and learned retained attended :: "'item \<Rightarrow> bool"
    and intellectualMemory sensoryRecollection :: "bool"
  assumes "learned species"
    "\<not> attended species"
    "\<forall> f. learned f \<longrightarrow> retained f"
    "(\<exists> f. retained f \<and> \<not> attended f) \<longrightarrow> intellectualMemory"
    "\<not> sensoryRecollection"
  shows "(intellectualMemory \<and> \<not> sensoryRecollection) \<and> \<not> (intellectualMemory \<longrightarrow> sensoryRecollection)"
  using intellectual_memory_as_retaining_an_unconsidered_species[where species=species and learned=learned and retained=retained and considered=attended and memoryInBroadSense=intellectualMemory, OF assms(1-4)] assms(5) by blast

lemma different_states_of_one_knower_can_explain_a_change_in_mode_at_constant_representational_strength:
  fixes joined apart :: "'state"
    and power :: "'state \<Rightarrow> nat"
    and operation dueToState :: "'state \<Rightarrow> 'mode"
  assumes "power joined = power apart"
    "\<forall> s. operation s = dueToState s"
    "dueToState joined \<noteq> dueToState apart"
  shows "operation joined \<noteq> operation apart \<and> \<not> (\<exists> f. \<forall> s. f (power s) = operation s)"
  using assms by metis

lemma doing_a_just_thing_can_precede_the_delight_that_accompanies_acting_from_a_settled_habit_of_justice:
  fixes earlier later :: "'act"
    and justInKind delights :: "'act \<Rightarrow> bool"
  assumes "justInKind earlier \<and> justInKind later"
    "\<not> delights earlier \<and> delights later"
  shows "(justInKind earlier \<and> \<not> delights earlier) \<and> (justInKind later \<and> delights later) \<and> \<not> (\<forall> a. justInKind a \<longrightarrow> delights a)"
  using assms by blast

end
