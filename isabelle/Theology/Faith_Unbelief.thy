theory Faith_Unbelief
  imports Faith_Knowledge
begin

lemma absence_before_preaching_does_not_imply_refusal:
  fixes heard lacksFaith resists :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<not> heard a"
    "lacksFaith a"
    "\<forall> x. resists x \<longrightarrow> heard x"
  shows "lacksFaith a \<and> \<not> resists a"
  using assms by blast

lemma dissent_has_distinguishable_proximate_and_moving_principles:
  fixes elicitsDissent movesDissent :: "'p \<Rightarrow> bool"
    and intellect will :: "'p"
  assumes "elicitsDissent intellect"
    "movesDissent will"
    "\<not> elicitsDissent will"
  shows "intellect \<noteq> will \<and> movesDissent will"
  using assms by metis

lemma loss_of_true_apprehension_increases_aversion:
  fixes losesApprehension :: "'f \<Rightarrow> bool"
    and moreAverse graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and refusal fault :: "'f"
  assumes "losesApprehension refusal"
    "\<not> losesApprehension fault"
    "\<forall> x y. losesApprehension x \<longrightarrow> \<not> losesApprehension y \<longrightarrow> moreAverse x y"
    "\<forall> x y. moreAverse x y \<longrightarrow> graver x y"
  shows "graver refusal fault"
  using assms by blast

lemma a_natural_good_deed_refutes_universal_corruption:
  fixes performed naturallyGood sinful :: "'d \<Rightarrow> bool"
    and deed :: "'d"
  assumes "performed deed"
    "naturallyGood deed"
    "\<forall> d. naturallyGood d \<longrightarrow> \<not> sinful d"
  shows "\<not> (\<forall> d. performed d \<longrightarrow> sinful d)"
  using assms by blast

lemma different_errors_can_have_the_same_relation_to_faith:
  fixes relation :: "'e \<Rightarrow> 'r"
    and first second :: "'e"
  assumes "first \<noteq> second"
    "relation first = relation second"
  shows "\<not> (\<forall> x y. relation x = relation y \<longrightarrow> x = y)"
  using assms by blast

lemma extent_of_material_error_does_not_measure_every_resistance:
  fixes professed :: "'a \<Rightarrow> bool"
    and materialTally :: "'a \<Rightarrow> 'm"
    and former uninitiated :: "'a"
  assumes "professed former"
    "\<not> professed uninitiated"
    "materialTally former = materialTally uninitiated"
  shows "\<not> (\<forall> x y. materialTally x = materialTally y \<longrightarrow> (professed x \<longleftrightarrow> professed y))"
  using assms by blast

lemma instruction_can_answer_a_doubt_already_under_discussion:
  fixes troubled helped :: "'a \<Rightarrow> 'q \<Rightarrow> bool"
    and answerable :: "'q \<Rightarrow> bool"
    and pupil :: "'a"
    and doubt :: "'q"
  assumes "troubled pupil doubt"
    "answerable doubt"
    "\<forall> a q. troubled a q \<longrightarrow> answerable q \<longrightarrow> helped a q"
  shows "\<exists> a. helped a doubt"
  using assms by blast

lemma coercion_alone_cannot_produce_an_act_of_faith:
  fixes coercedAlone voluntary believes :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "coercedAlone act"
    "\<forall> x. coercedAlone x \<longrightarrow> \<not> voluntary x"
    "\<forall> x. believes x \<longrightarrow> voluntary x"
  shows "\<not> believes act"
  using assms by blast

lemma prior_membership_limits_the_penal_argument:
  fixes member subjectToSpiritualJudgment subjectToPenalExclusion :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<not> member a"
    "\<forall> x. subjectToSpiritualJudgment x \<longrightarrow> member x"
    "\<forall> x. subjectToPenalExclusion x \<longrightarrow> subjectToSpiritualJudgment x"
  shows "\<not> subjectToPenalExclusion a"
  using assms by blast

lemma an_existing_title_can_survive_a_change_of_confession:
  fixes humanGroundAfter validAfter :: "'t \<Rightarrow> bool"
    and title :: "'t"
  assumes "humanGroundAfter title"
    "\<forall> t. humanGroundAfter t \<longrightarrow> validAfter t"
  shows "\<exists> t. validAfter t \<and> humanGroundAfter t"
  using assms by blast

lemma preventing_a_practice_can_remove_a_good_dependent_on_it:
  fixes practice testimony :: "'w \<Rightarrow> bool"
    and state :: "'w"
  assumes "\<forall> w. testimony w \<longrightarrow> practice w"
    "\<not> practice state"
  shows "\<not> testimony state"
  using assms by blast

lemma parental_care_constrains_baptism_before_the_use_of_reason:
  fixes entrusted parentWills baptismInOrder :: "'a \<Rightarrow> bool"
    and child :: "'a"
  assumes "entrusted child"
    "\<not> parentWills child"
    "\<forall> x. entrusted x \<longrightarrow> baptismInOrder x \<longrightarrow> parentWills x"
  shows "\<not> baptismInOrder child"
  using assms by blast

end
