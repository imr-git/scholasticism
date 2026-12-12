theory The_River_Of_The_Heavenly_City_And_The_Joy_Of_Ones_Neighbor
  imports Moral_Gifts The_Purchase_Within_Reach_And_The_Fear_That_Remains
begin

lemma cessation_of_temptation_preserves_a_positive_operation_under_the_spirits_motion:
  fixes submits follows tempted repels perfected :: "'p \<Rightarrow> bool"
  assumes "submits p" "\<forall>x. submits x \<longrightarrow> follows x" "\<not> tempted p"
    "\<And>x. repels x \<Longrightarrow> tempted x" "\<And>x. follows x \<Longrightarrow> perfected x"
  shows "(follows p \<and> perfected p \<and> \<not> repels p) \<and> \<not> (\<forall>x. follows x \<longrightarrow> repels x)"
  using the_essence_of_a_gift_remains_in_glory[where subjectToGod=submits and followsSpirit=follows and earthlyMaterial=tempted and blessed=p, OF assms(1-3)] assms(4,5) by blast

lemma a_new_occurrence_of_an_act_is_enough_to_defeat_the_futility_objection:
  fixes exercisesGift :: "'g \<Rightarrow> 'a \<Rightarrow> bool" and earthly contemplative :: "'a \<Rightarrow> bool"
  assumes "\<And>a. earthly a \<Longrightarrow> \<not> exercisesGift gift a" "\<exists>a. contemplative a \<and> exercisesGift gift a"
  shows "(\<exists>a. exercisesGift gift a \<and> \<not> earthly a) \<and> \<not> (\<forall>a. \<not> exercisesGift gift a)"
  using assms by blast

lemma the_heavenly_spirits_in_ambroses_image_require_a_bridge_to_the_case_of_blessed_humans:
  fixes angel blessed receptive :: "'p \<Rightarrow> bool"
  assumes "\<And>p. angel p \<Longrightarrow> receptive p" "\<And>p. blessed p \<Longrightarrow> receptive p"
  shows "(\<forall>p. angel p \<or> blessed p \<longrightarrow> receptive p) \<and> (\<exists>(isAngel :: bool \<Rightarrow> bool) (isBlessed :: bool \<Rightarrow> bool) (receives :: bool \<Rightarrow> bool).
    (\<forall>p. isAngel p \<longrightarrow> receives p) \<and> (\<exists>p. isBlessed p \<and> \<not> receives p))"
proof
  show "\<forall>p. angel p \<or> blessed p \<longrightarrow> receptive p" using assms by blast
  show "\<exists>(isAngel :: bool \<Rightarrow> bool) (isBlessed :: bool \<Rightarrow> bool) (receives :: bool \<Rightarrow> bool).
      (\<forall>p. isAngel p \<longrightarrow> receives p) \<and> (\<exists>p. isBlessed p \<and> \<not> receives p)"
    by (rule exI[where x="\<lambda>p. p = False"], rule exI[where x="\<lambda>p. p = True"], rule exI[where x="\<lambda>p. p = False"], auto)
qed

lemma certainty_and_strength_can_concern_what_is_already_possessed_after_hope_ceases:
  fixes hopes possesses certain strong :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<And>x obj. hopes x obj \<Longrightarrow> \<not> possesses x obj" "possesses p g" "certain p g" "strong p g"
  shows "(certain p g \<and> strong p g \<and> \<not> hopes p g) \<and> \<not> (\<forall>obj. certain p obj \<longrightarrow> strong p obj \<longrightarrow> hopes p obj)"
  using completion_ends_a_movement_toward_its_own_term[where moving=hopes and complete=possesses and s=p and g=g] assms by blast

lemma affection_for_a_neighbor_can_issue_in_shared_joy_after_there_is_no_misery_to_relieve:
  fixes cares relieves sharesJoy :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and distressed happy :: "'p \<Rightarrow> bool"
  assumes "cares p neighbor" "\<not> distressed neighbor" "happy neighbor"
    "\<And>x y. relieves x y \<Longrightarrow> distressed y" "\<And>x y. cares x y \<Longrightarrow> happy y \<Longrightarrow> sharesJoy x y"
  shows "(cares p neighbor \<and> sharesJoy p neighbor \<and> \<not> relieves p neighbor) \<and> \<not> (\<forall>x y. cares x y \<longrightarrow> relieves x y)"
  using assms by blast

lemma loss_of_teaching_haste_danger_and_ignorance_leaves_distinct_positive_offices:
  fixes earthly perfected :: "'office \<Rightarrow> bool"
  assumes "\<not> earthly light \<and> \<not> earthly rational \<and> \<not> earthly courage \<and> \<not> earthly knowledge"
    "perfected light \<and> perfected rational \<and> perfected courage \<and> perfected knowledge"
  shows "\<forall>item. item = light \<or> item = rational \<or> item = courage \<or> item = knowledge \<longrightarrow> perfected item \<and> \<not> earthly item"
  using assms by blast

lemma even_a_gift_previously_active_can_exercise_a_contemplative_office:
  fixes actsGift :: "'g \<Rightarrow> 'a \<Rightarrow> bool" and contemplative activeMatter :: "'a \<Rightarrow> bool"
  assumes "previouslyActive g" "\<And>h. \<exists>a. actsGift h a \<and> contemplative a" "\<And>a. contemplative a \<Longrightarrow> \<not> activeMatter a"
  shows "(\<exists>a. actsGift g a \<and> \<not> activeMatter a) \<and> \<not> (\<forall>h a. previouslyActive h \<longrightarrow> actsGift h a \<longrightarrow> activeMatter a)"
  using assms by blast


lemma the_former_fast_does_not_by_itself_entail_future_fullness_of_knowledge:
  shows "\<exists>(overcomesHunger :: bool \<Rightarrow> bool) (full :: bool \<Rightarrow> bool).
    overcomesHunger False \<and> \<not> full True \<and> \<not> (\<forall>p. overcomesHunger p \<longrightarrow> full True)"
proof -
  have included: "Ex Not" by (rule exI[where x=False], simp)
  show ?thesis by (rule exI[where x="\<lambda>p. p = False"], rule exI[where x="\<lambda>_. False"], simp add: included)
qed

end
