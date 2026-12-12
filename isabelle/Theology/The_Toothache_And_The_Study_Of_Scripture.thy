theory The_Toothache_And_The_Study_Of_Scripture
  imports Moral_Sorrow_Effects Moral_Delight_Effects The_Wound_Of_The_Heart
begin

lemma a_toothache_can_interrupt_new_learning_before_it_prevents_all_recollection:
  fixes occupied attends learns recalls :: "'t \<Rightarrow> bool"
  assumes reported: "occupied toothache \<and> recalls toothache" and severe: "occupied worse"
    and diversion: "\<forall>t. occupied t \<longrightarrow> \<not> attends t" and study: "\<forall>t. learns t \<longrightarrow> attends t" and loss: "\<not> recalls worse"
  shows "(recalls toothache \<and> \<not> learns toothache) \<and> (\<not> learns worse \<and> \<not> recalls worse)"
proof -
  have first: "\<not> learns toothache" using reported diversion study
    by (intro pain_can_prevent_learning_through_attention[where absorbed=occupied and attendsToLesson=attends]) blast+
  have later: "\<not> learns worse"
    by (rule pain_can_prevent_learning_through_attention[where absorbed=occupied and attendsToLesson=attends, OF severe diversion study])
  from first later reported loss show ?thesis by blast
qed

lemma individually_possible_demands_can_exceed_the_attention_available_together:
  shows "\<exists>available pain inquiry recall :: nat.
    pain \<le> available \<and> inquiry \<le> available \<and> pain + recall \<le> available \<and> available < pain + inquiry"
  by (rule exI[where x=10], rule exI[where x=7], rule exI[where x=5], rule exI[where x=2], simp)

lemma instruction_about_a_hoped_for_remedy_can_be_received_in_moderate_affliction:
  fixes afflicted wanders hopes receptive :: "'t \<Rightarrow> bool"
  assumes "afflicted moderate \<and> \<not> wanders moderate" "hopes moderate"
    "\<And>t. \<not> wanders t \<Longrightarrow> hopes t \<Longrightarrow> receptive t" "afflicted crushing \<and> \<not> receptive crushing"
  shows "(afflicted moderate \<and> receptive moderate) \<and> \<not> (\<forall>t. afflicted t \<longrightarrow> receptive t)"
  using assms by blast

lemma ending_a_competing_pleasure_can_assist_study_only_if_attention_is_available:
  fixes stopsExcess diverted attends :: "'t \<Rightarrow> bool"
  assumes "stopsExcess calmer \<and> \<not> diverted calmer" "stopsExcess acute \<and> diverted acute"
    "\<And>t. stopsExcess t \<Longrightarrow> \<not> diverted t \<Longrightarrow> attends t" "\<And>t. diverted t \<Longrightarrow> \<not> attends t"
  shows "(attends calmer \<and> \<not> attends acute) \<and> \<not> (\<forall>t. stopsExcess t \<longrightarrow> attends t)"
  using assms by blast

lemma love_of_study_can_keep_attention_from_being_wholly_absorbed_by_pain:
  fixes painful enjoys attends helped whollyAbsorbed :: "'t \<Rightarrow> bool"
  assumes present: "painful lesson" and love: "enjoys lesson" and retains: "\<forall>t. enjoys t \<longrightarrow> attends t"
    and helps: "\<forall>t. attends t \<longrightarrow> helped t" and exclusive: "\<And>t. whollyAbsorbed t \<Longrightarrow> \<not> attends t"
  shows "(painful lesson \<and> helped lesson) \<and> \<not> whollyAbsorbed lesson"
proof -
  from proper_pleasure_supports_reason_by_attention[where enjoys=enjoys and attends=attends and aided=helped and reasoning=lesson, OF love retains helps] present exclusive love retains show ?thesis by blast
qed

lemma the_ranking_of_pains_in_the_soul_does_not_determine_which_disturbs_contemplation_more:
  fixes organic proper :: "'f \<Rightarrow> bool" and bodyInner bodyOuter inwardOuter inwardInner disturbInner disturbOuter :: nat
  assumes mind: "\<not> organic will" and touch: "organic sense" and required: "\<forall>f. proper f \<longrightarrow> organic f"
    and contact: injures and effect: "injures \<Longrightarrow> organic sense \<Longrightarrow> bodyInner < bodyOuter"
    and depth: "inwardOuter < inwardInner" and quiet: "bodyInner < bodyOuter \<Longrightarrow> disturbInner < disturbOuter"
  shows "(inwardOuter < inwardInner \<and> disturbInner < disturbOuter) \<and> \<not> (inwardOuter < inwardInner \<longrightarrow> disturbOuter < disturbInner)"
proof -
  from the_bodily_effect_of_contact_does_not_measure_the_inward_gravity_of_every_pain[where organic=organic and proper=proper and will=will and sense=sense and corruptsInContact=injures and physicalInner=bodyInner and physicalOuter=bodyOuter and inwardOuter=inwardOuter and inwardInner=inwardInner, OF mind touch required contact effect depth]
  have body: "bodyInner < bodyOuter" by blast
  have ranking: "disturbInner < disturbOuter" using quiet body by blast
  from depth ranking show ?thesis by auto
qed

lemma gregory_can_give_thanks_while_grief_interrupts_his_exposition_of_ezekiel:
  fixes grieves calm expounds givesThanks :: "'t \<Rightarrow> bool"
  assumes "grieves siege \<and> givesThanks siege" "\<not> calm siege" "\<And>t. expounds t \<Longrightarrow> calm t"
  shows "(grieves siege \<and> \<not> expounds siege \<and> givesThanks siege) \<and> \<not> (\<forall>t. grieves t \<longrightarrow> \<not> givesThanks t)"
  using assms by blast

end
