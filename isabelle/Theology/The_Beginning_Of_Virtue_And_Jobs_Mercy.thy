theory The_Beginning_Of_Virtue_And_Jobs_Mercy
  imports Moral_Virtue_Origins The_Whole_And_Its_Part_And_The_Beginnings_Of_Virtue
begin

lemma sharing_the_rational_seed_does_not_make_jobs_disposition_to_mercy_a_universal_disposition:
  fixes rational seed pity :: "'p \<Rightarrow> bool"
  assumes "rational job \<and> rational other" "\<forall>x. rational x \<longrightarrow> seed x" "pity job" "\<not> pity other"
  shows "(seed job \<and> seed other \<and> pity job \<and> \<not> pity other) \<and> \<not> (\<forall>x. seed x \<longrightarrow> pity x)"
  using assms by blast

lemma a_gentle_temperament_and_an_inclination_to_rational_good_can_meet_in_someone_still_needing_formation:
  fixes inclines seed temperament begins needsPractice formed :: "'p \<Rightarrow> bool"
  assumes g: "inclines p" and r: "\<forall>x. inclines x \<longrightarrow> seed x" and t: "temperament p"
    and s: "\<forall>x. temperament x \<longrightarrow> begins x" and n: "needsPractice p" and m: "\<forall>x. formed x \<longrightarrow> \<not> needsPractice x"
  shows "(inclines p \<and> temperament p) \<and> seed p \<and> begins p \<and> \<not> formed p \<and> \<not> (\<forall>x. seed x \<longrightarrow> formed x)"
proof -
  have result: "seed p \<and> begins p \<and> \<not> formed p \<and> \<not> (\<forall>x. seed x \<longrightarrow> formed x)"
    by (rule the_seeds_of_virtue_and_a_gentle_temperament_can_precede_the_completed_virtue[where inclines=inclines and seed=seed and temperament=temperament and begins=begins and needsPractice=needsPractice and formed=formed and p=p, OF g r t s n m])
  show ?thesis using result g t by blast
qed

lemma a_capable_subject_and_an_actualizing_agent_can_each_be_necessary_without_either_alone_sufficing:
  fixes capacity teaching perfected :: "'c \<Rightarrow> bool"
  assumes "capacity ready \<and> \<not> teaching ready" "teaching taught \<and> \<not> capacity taught" "perfected completed"
    "\<forall>x. perfected x \<longrightarrow> capacity x" "\<forall>x. perfected x \<longrightarrow> teaching x"
  shows "(capacity completed \<and> teaching completed) \<and> \<not> (\<forall>x. capacity x \<longrightarrow> perfected x) \<and> \<not> (\<forall>x. teaching x \<longrightarrow> perfected x)"
  using assms by blast

lemma a_single_spontaneous_response_cannot_supply_the_varied_acts_of_a_complete_virtue:
  fixes appropriate :: "'c \<Rightarrow> 'a"
  assumes "appropriate calm \<noteq> appropriate crisis" "reaction = appropriate calm"
  shows "reaction \<noteq> appropriate crisis \<and> \<not> (\<exists>a. \<forall>c. a = appropriate c)"
  using assms by metis

lemma the_persistence_of_a_natural_good_can_coexist_with_the_loss_of_a_virtue:
  fixes natural virtuous :: "'s \<Rightarrow> bool"
  assumes "natural beforeState \<and> natural afterState" "virtuous beforeState \<and> \<not> virtuous afterState"
  shows "(natural afterState \<and> \<not> virtuous afterState) \<and> (virtuous beforeState \<and> natural beforeState) \<and>
    \<not> (\<forall>s. natural s \<longleftrightarrow> virtuous s)"
  using assms by blast

lemma a_natural_beginning_of_moral_virtue_does_not_make_every_virtue_a_product_of_nature:
  fixes natural fixedMode complete divine :: "'h \<Rightarrow> bool"
  assumes s: "natural apt" and d: "\<forall>x. natural x \<longrightarrow> fixedMode x" and v: "\<forall>x. complete x \<longrightarrow> \<not> fixedMode x"
    and gift_given: "divine gift \<and> \<not> natural gift"
  shows "(natural apt \<and> \<not> complete apt) \<and> (divine gift \<and> \<not> natural gift) \<and> apt \<noteq> gift"
proof -
  have first: "natural apt \<and> \<not> complete apt" by (rule natural_aptitude_leaves_variable_action_to_formation[where naturalBeginning=natural and fixedMode=fixedMode and complete=complete and h=apt, OF s d v])
  show ?thesis using first gift_given by auto
qed

end
