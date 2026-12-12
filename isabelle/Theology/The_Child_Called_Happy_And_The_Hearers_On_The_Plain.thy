theory The_Child_Called_Happy_And_The_Hearers_On_The_Plain
  imports Moral_Beatitudes
begin

lemma attributing_an_act_to_a_gift_or_virtue_does_not_identify_the_act_with_its_principle:
  fixes act habit :: "'a \<Rightarrow> bool" and issues :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "act work" "habit gift \<and> habit virtue" "issues work gift \<and> issues work virtue" "\<And>x. act x \<Longrightarrow> \<not> habit x"
  shows "(issues work gift \<and> work \<noteq> gift) \<and> (issues work virtue \<and> work \<noteq> virtue)"
  using assms by blast

lemma two_rules_can_exhaust_rectifying_habits_without_exhausting_what_is_rightly_done:
  shows "\<exists>(habit :: nat \<Rightarrow> bool) reason divine right. (\<forall>x. habit x \<longleftrightarrow> reason x \<or> divine x) \<and> reason 0 \<and> divine 1 \<and> right 2 \<and> \<not> habit 2 \<and> \<not> (\<forall>x. right x \<longrightarrow> reason x \<or> divine x)"
  by (rule exI[where x="\<lambda>x. x = 0 \<or> x = 1"], rule exI[where x="\<lambda>x. x = 0"], rule exI[where x="\<lambda>x. x = 1"], rule exI[where x="\<lambda>x. x = 2"], auto)

lemma poverty_mourning_or_peace_suffices_to_refute_identification_of_the_whole_list_with_habits:
  fixes named virtue gift :: "'a \<Rightarrow> bool"
  assumes "named peace" "\<not> virtue peace \<and> \<not> gift peace"
  shows "\<not> (\<forall>b. named b \<longrightarrow> virtue b \<or> gift b) \<and> (\<exists>b. named b \<and> \<not> (virtue b \<or> gift b))" using assms by blast

lemma an_act_may_ground_hope_of_happiness_while_enjoyment_of_its_end_is_still_to_come:
  fixes operation advances groundsHope calledBlessed enjoys :: "'a \<Rightarrow> bool"
  assumes acts: "operation a \<and> advances a" and fitting: "\<forall>x. advances x \<longrightarrow> groundsHope x"
    and speech: "\<forall>x. groundsHope x \<longrightarrow> calledBlessed x" and unseen: "\<not> enjoys a"
  shows "(calledBlessed a \<and> \<not> enjoys a) \<and> \<not> (\<forall>x. calledBlessed x \<longrightarrow> enjoys x)"
  using beatitudes_are_acts_approaching_the_end[where operation=operation and advances=advances and groundsHope=groundsHope and blessedInHope=calledBlessed and a=a] acts fitting speech unseen by blast

lemma hoping_for_a_child_is_compatible_with_the_child_not_yet_performing_the_act:
  shows "\<exists>(hopesFor :: bool \<Rightarrow> bool \<Rightarrow> bool) (acts :: bool \<Rightarrow> bool).
    hopesFor True False \<and> \<not> acts False \<and> \<not> (\<forall>p child. hopesFor p child \<longrightarrow> acts child)"
  by (rule exI[where x="\<lambda>observer child. observer \<and> \<not> child"],rule exI[where x=id],auto)

lemma luke_can_address_disciples_in_the_presence_of_a_crowd:
  fixes present addressed disciple :: "'p \<Rightarrow> bool"
  assumes "addressed hearer \<and> disciple hearer" "\<And>p. addressed p \<Longrightarrow> present p" "present bystander \<and> \<not> disciple bystander"
  shows "(\<exists>p. present p \<and> disciple p) \<and> (\<exists>p. present p \<and> \<not> disciple p) \<and> \<not> (\<forall>p. addressed p \<longrightarrow> \<not> disciple p)"
  using assms by blast

lemma meekness_can_name_the_act_and_both_habits_can_concern_its_matter:
  fixes actOf :: "'a \<Rightarrow> 'h \<Rightarrow> bool" and matter :: "'a \<Rightarrow> 'm" and concerns :: "'h \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "actOf a virtue" "\<And>x h. actOf x h \<Longrightarrow> concerns h (matter x)" "\<And>obj. concerns virtue obj \<Longrightarrow> concerns gift obj"
  shows "concerns virtue (matter a) \<and> concerns gift (matter a)" using assms by blast
lemma acts_directed_toward_eternal_happiness_presuppose_the_readiness_for_divine_leading:
  fixes inherits led receptive rational :: "'p \<Rightarrow> bool"
  assumes heir: "inherits p" and direction: "\<forall>x. inherits x \<longrightarrow> led x" and response: "\<forall>x. led x \<longrightarrow> receptive x"
    and moral: "rational learner" and limit: "\<not> receptive learner"
  shows "receptive p \<and> (rational learner \<and> \<not> inherits learner) \<and> \<not> (\<forall>x. rational x \<longrightarrow> inherits x)"
proof -
  have need: "\<And>x. inherits x \<Longrightarrow> receptive x"
    using divine_leading_requires_receptivity_to_the_spirit[where inherits=inherits and led=led and receptive=receptive] direction response by blast
  show ?thesis using need heir moral limit by blast
qed

end
