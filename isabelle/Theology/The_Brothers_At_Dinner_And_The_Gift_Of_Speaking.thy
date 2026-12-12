theory The_Brothers_At_Dinner_And_The_Gift_Of_Speaking
  imports Moral_Gifts Ordinary_Virtue_And_Readiness_For_Great_Expenditure
begin

lemma a_distribution_of_speech_is_compatible_with_the_same_saving_gifts_in_both_speakers:
  shows "\<exists>(word :: bool \<Rightarrow> bool \<Rightarrow> bool) (saving :: bool \<Rightarrow> bool \<Rightarrow> bool).
   (word True True \<and> \<not> word True False) \<and> (word False False \<and> \<not> word False True) \<and> (\<forall>p g. saving p g)"
  by (rule exI[where x="\<lambda>p g. p = g"], rule exI[where x="\<lambda>_ _. True"], simp)

lemma a_believer_can_know_what_to_believe_without_being_able_to_defend_it:
  fixes believes knowsContent canTeach canDefend :: "'p \<Rightarrow> bool"
  assumes "believes learner" "\<And>p. believes p \<Longrightarrow> knowsContent p" "\<not> canDefend learner"
  shows "(knowsContent learner \<and> \<not> (canTeach learner \<and> canDefend learner)) \<and> \<not> (\<forall>p. knowsContent p \<longrightarrow> canDefend p)"
  using assms by blast

lemma the_feast_interpreted_as_mutual_support_needs_a_condition_on_perfect_gifts:
  fixes complete present :: "'g \<Rightarrow> bool" and serves :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<And>g h. complete g \<Longrightarrow> serves h g \<Longrightarrow> present h" "serves h g"
  shows "(complete g \<longrightarrow> present h) \<and> (\<not> present h \<longrightarrow> \<not> complete g) \<and> \<not> (complete g \<and> \<not> present h)"
  using assms by blast

lemma one_saving_gift_and_charity_have_the_same_bearers_under_the_indwelling_premises:
  fixes hasGift :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and charity dwells :: "'p \<Rightarrow> bool"
  assumes needs: "\<forall>p k. hasGift p k \<longrightarrow> charity p" and presence: "\<forall>p. charity p \<longrightarrow> dwells p" and allGifts: "\<forall>p k. dwells p \<longrightarrow> hasGift p k"
  shows "\<forall>p. (hasGift p g \<longleftrightarrow> charity p) \<and> (hasGift p g \<longrightarrow> (\<forall>h. hasGift p h))"
proof (intro allI conjI)
  fix p
  show "hasGift p g \<longleftrightarrow> charity p" using assms by blast
next
  fix p
  show "hasGift p g \<longrightarrow> (\<forall>h. hasGift p h)"
    using gifts_are_connected_through_charity[where hasGift=hasGift and charity=charity and indwelling=dwells and a=p and g=g] assms by blast
qed

lemma understanding_in_isolation_can_name_an_ability_without_naming_a_complete_gift:
  fixes grasps wise gift :: "'p \<Rightarrow> bool"
  assumes "grasps p" "\<not> wise p" "\<And>x. gift x \<Longrightarrow> wise x"
  shows "(grasps p \<and> \<not> gift p) \<and> \<not> (\<forall>x. grasps x \<longrightarrow> gift x)"
  using assms by blast

lemma a_measured_response_to_pleasure_can_survive_the_loss_of_the_just_end_required_for_perfect_virtue:
  fixes measured rightEnd perfect :: "'v \<Rightarrow> bool"
  assumes control: "measured pleasure" and injustice: "\<not> rightEnd justice"
    and rectitude: "prudence \<Longrightarrow> \<forall>v. rightEnd v" and needs: "\<And>v. perfect v \<Longrightarrow> prudence"
  shows "(measured pleasure \<and> \<not> perfect pleasure) \<and> \<not> (\<forall>v. measured v \<longrightarrow> perfect v)"
  using disorder_in_one_end_leaves_room_for_local_self_control_but_excludes_perfect_virtue[where restrained=measured and requiredEnd=rightEnd and perfect=perfect and prudent=prudence and anger=pleasure and desire=justice] control injustice rectitude needs by blast

end
