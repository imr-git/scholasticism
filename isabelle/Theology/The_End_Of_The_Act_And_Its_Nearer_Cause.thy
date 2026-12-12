theory The_End_Of_The_Act_And_Its_Nearer_Cause
  imports Moral_Hatred Action_For_An_End
begin

lemma a_chosen_action_under_an_erroneous_belief_can_still_have_a_loved_end:
  fixes acts chooses stirred :: "'p \<Rightarrow> 'a \<Rightarrow> bool" and forEnd :: "'p \<Rightarrow> 'a \<Rightarrow> 'g \<Rightarrow> bool" and loves :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes choice: "chooses person act" and performed: "\<And>p a. chooses p a \<Longrightarrow> acts p a"
    and calm: "\<not> stirred person act" and mistake: "believes act \<and> \<not> obtains act"
    and purpose: "\<forall>p a. acts p a \<longrightarrow> (\<exists>g. forEnd p a g)"
    and attractive: "\<forall>p a g. forEnd p a g \<longrightarrow> loves p g"
  shows "(\<exists>g. forEnd person act g \<and> loves person g) \<and> \<not> stirred person act \<and>
    \<not> (\<forall>a. believes a \<longrightarrow> obtains a)"
  using all_agency_has_a_loved_end[where acts=acts and forEnd=forEnd and loved=loves and p=person and a=act,
    OF performed[OF choice] purpose attractive] calm mistake by blast

lemma natural_love_of_an_end_can_be_present_without_apprehension_of_the_end_by_the_directed_agent:
  fixes orders :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool" and aims knows naturalLove :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes command: "orders director directed g" and realized: "\<And>a b x. orders a b x \<Longrightarrow> aims b x"
    and noKnowledge: "\<not> knows directed g" and inclination: "\<And>x. aims directed x \<Longrightarrow> naturalLove directed x"
  shows "(aims directed g \<and> naturalLove directed g) \<and> \<not> (\<forall>a x. naturalLove a x \<longrightarrow> knows a x)"
proof -
  have directed_end: "aims directed g \<and> \<not> (\<forall>a x. aims a x \<longrightarrow> knows a x)"
    apply (rule receiving_direction_to_an_end_can_leave_the_directors_end_unknown[where
      director=director and subject=directed and g=g and orders=orders and aims=aims and knows=knows])
    using command apply assumption
    using realized apply blast
    using noKnowledge by assumption
  from directed_end inclination noKnowledge show ?thesis by blast
qed

lemma one_persisting_love_can_move_through_desire_to_pursuit_and_through_joy_to_rest:
  assumes "\<And>t. loves t" "\<not> has False" "has True" "\<And>t. loves t \<Longrightarrow> \<not> has t \<Longrightarrow> desires t"
    "\<And>t. loves t \<Longrightarrow> has t \<Longrightarrow> rejoices t" "\<And>t. desires t \<Longrightarrow> seeks t" "\<And>t. rejoices t \<Longrightarrow> rests t"
    "\<And>t. rests t \<Longrightarrow> \<not> seeks t"
  shows "(desires False \<and> seeks False) \<and> (rejoices True \<and> rests True) \<and> \<not> (\<forall>t. loves t \<longrightarrow> seeks t)"
  using assms by blast

lemma the_avoidance_of_a_hated_obstacle_can_be_traced_to_love_of_a_different_good:
  fixes hates loves fitting avoids :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and obstructs :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes repels: "\<forall>p x. hates p x \<longrightarrow> (\<exists>g. obstructs x g \<and> fitting p g)"
    and affection: "\<forall>p g. fitting p g \<longrightarrow> loves p g" and hatred: "hates person bad"
    and avoidance: "\<And>p x. hates p x \<Longrightarrow> avoids p x" and separate: "\<And>g. \<not> obstructs g g"
  shows "avoids person bad \<and> (\<exists>g. loves person g \<and> obstructs bad g \<and> bad \<noteq> g)"
  using hatred_presupposes_a_loved_good[where hates=hates and loves=loves and fitting=fitting and
    obstructs=obstructs and p=person and bad=bad, OF repels affection hatred] avoidance hatred separate by blast

end
