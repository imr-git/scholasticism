theory Merit_And_The_Desire_For_Happiness
  imports Natural_Power_And_Received_Glory Aquinas_TertiaRedemption Moral_Merit
begin

lemma simultaneous_divine_action_can_be_possible_while_the_appointed_order_has_preparation:
  shows "\<exists>possible appointed :: bool \<Rightarrow> bool. \<exists>dispositionAt endAt :: bool \<Rightarrow> nat.
    (\<forall>w. appointed w \<longrightarrow> possible w) \<and> (\<exists>w. possible w \<and> dispositionAt w = endAt w) \<and>
    (\<exists>w. appointed w) \<and> (\<forall>w. appointed w \<longrightarrow> dispositionAt w < endAt w)"
  by (rule exI[of _ "\<lambda>w. True"], rule exI[of _ id], rule exI[of _ "\<lambda>w. 0"],
      rule exI[of _ "\<lambda>w. if w then 1 else 0"], auto)

lemma the_assigned_counts_of_preceding_acts_distinguish_three_modes_of_attainment:
  fixes god angel human :: "'p" and natural attains :: "'p \<Rightarrow> bool" and count :: "'p \<Rightarrow> nat"
  assumes zero: "count god = 0" and one: "count angel = 1" and many: "1 < count human"
    and reaches: "attains human" and created: "\<not> natural human"
    and wisdom: "\<forall>p. attains p \<longrightarrow> \<not> (0 < count p) \<longrightarrow> natural p"
  shows "count god < count angel \<and> count angel < count human \<and> 0 < count human"
proof -
  have division: "\<forall>x. x = human \<longrightarrow> \<not> natural x" using created by simp
  have prior: "0 < count human" using preceding_action_in_the_ordained_order
    [where creature="\<lambda>p. p = human" and priorAct="\<lambda>p. 0 < count p", OF wisdom division refl reaches] .
  have ga: "count god < count angel" using zero one by simp
  have ah: "count angel < count human" using one many by simp
  show ?thesis using conjI[OF ga conjI[OF ah prior]] .
qed

lemma a_source_can_possess_from_its_beginning_the_good_it_will_communicate:
  fixes head member :: "'p" and starts :: "'p \<Rightarrow> nat" and blessed meritsEarlier :: "'p \<Rightarrow> nat \<Rightarrow> bool"
    and leads :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "blessed head (starts head)" "\<not> meritsEarlier head (starts head)" "leads head member"
  shows "(\<exists>x. blessed x (starts x) \<and> \<not> meritsEarlier x (starts x) \<and> leads x member) \<and>
    \<not> (\<forall>x. blessed x (starts x) \<longrightarrow> meritsEarlier x (starts x))" using assms by blast

lemma baptismal_membership_allows_the_heads_merit_to_benefit_a_child_without_personal_merit:
  fixes christ child :: "'p" and baptized graced personal aided :: "'p \<Rightarrow> bool"
    and headOf meritsFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes baptism: "baptized child" and membership: "\<And>x. baptized x \<Longrightarrow> headOf christ x"
    and charity: "graced christ" and ext: "\<forall>x y. headOf x y \<longrightarrow> graced x \<longrightarrow> meritsFor x y"
    and benefit: "\<And>x. meritsFor christ x \<Longrightarrow> aided x" and infant: "\<not> personal child"
  shows "meritsFor christ child \<and> aided child \<and> \<not> (\<forall>x. aided x \<longrightarrow> personal x)"
  using the_heads_work_can_merit_for_those_united_to_the_head[OF membership[OF baptism] charity ext] benefit infant by blast

lemma justification_can_begin_the_journey_in_hope_without_being_won_by_prior_merit:
  fixes g :: "'g" and first earned priorGrace givesHope :: "'g \<Rightarrow> bool"
  assumes gift: "first g" and priority: "\<forall>x. first x \<longrightarrow> \<not> priorGrace x"
    and merit: "\<forall>x. earned x \<longrightarrow> priorGrace x" and beginning: "\<And>x. first x \<Longrightarrow> givesHope x"
  shows "givesHope g \<and> \<not> earned g \<and> \<not> (\<forall>x. givesHope x \<longrightarrow> earned x)"
  using first_grace_cannot_be_the_reward_of_an_earlier_graced_work[OF gift priority merit] beginning[OF gift] by blast

lemma the_promise_to_those_who_know_and_do_does_not_make_personal_action_universal:
  shows "\<exists>knows does blessed :: bool \<Rightarrow> bool. (\<forall>x. knows x \<longrightarrow> does x \<longrightarrow> blessed x) \<and>
    (\<exists>x. knows x \<and> does x \<and> blessed x) \<and> (\<exists>y. blessed y \<and> \<not> does y)"
  by (rule exI[of _ "\<lambda>x. True"], rule exI[of _ id], rule exI[of _ "\<lambda>x. True"], simp, blast)

lemma one_can_seek_complete_fulfilment_while_failing_to_identify_its_object:
  fixes fullness happiness recognizes seeksObject :: "'p \<Rightarrow> bool"
  assumes appetite: "\<forall>p. fullness p" and common: "\<forall>p. fullness p \<longrightarrow> happiness p"
    and known: "\<forall>p. seeksObject p \<longrightarrow> recognizes p" and confused: "\<exists>p. \<not> recognizes p"
  shows "(\<forall>p. happiness p) \<and> (\<exists>p. happiness p \<and> \<not> seeksObject p)"
  using desire_under_two_descriptions[OF appetite common known confused] by blast

lemma identity_of_the_referent_does_not_make_desire_interchangeable_under_descriptions:
  shows "\<exists>referent :: bool \<Rightarrow> unit. \<exists>regardedPossible sought :: bool \<Rightarrow> bool.
    referent False = referent True \<and> (\<forall>d. sought d \<longrightarrow> regardedPossible d) \<and> sought False \<and>
      \<not> regardedPossible True \<and> \<not> sought True"
  by (rule exI[of _ "\<lambda>d. ()"], rule exI[of _ Not], rule exI[of _ Not], simp)

lemma a_common_desire_for_happiness_can_survive_a_counterexample_to_the_mimes_market_claim:
  fixes seeksHappy rejectsMisery seeksBargain :: "'p \<Rightarrow> bool"
  assumes "\<forall>p. seeksHappy p \<and> rejectsMisery p" "\<exists>p. \<not> seeksBargain p"
  shows "(\<forall>p. seeksHappy p) \<and> (\<exists>p. rejectsMisery p \<and> \<not> seeksBargain p) \<and> \<not> (\<forall>p. seeksBargain p)"
  using assms by blast

lemma fulfilment_of_an_endorsed_harmful_wish_can_obstruct_natural_fulfilment:
  fixes p :: "'p" and illGood requiredGood :: "'g" and endorses possessesGood naturallyWants :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and blessed :: "'p \<Rightarrow> bool"
  assumes "endorses p illGood" "possessesGood p illGood" "naturallyWants p requiredGood"
    "possessesGood p illGood \<Longrightarrow> \<not> possessesGood p requiredGood" "\<And>x g. blessed x \<Longrightarrow> naturallyWants x g \<Longrightarrow> possessesGood x g"
  shows "endorses p illGood \<and> possessesGood p illGood \<and> \<not> possessesGood p requiredGood \<and> \<not> blessed p" using assms by blast

lemma possession_of_every_naturally_desired_good_is_sufficient_under_the_perfect_good_premise:
  fixes p :: "'p" and naturallyWants hasGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and possessesEnd blessed :: "'p \<Rightarrow> bool"
  assumes lack: "\<And>x. \<not> possessesEnd x \<Longrightarrow> \<exists>g. naturallyWants x g \<and> \<not> hasGood x g"
    and enough: "\<And>x. possessesEnd x \<Longrightarrow> blessed x"
    and fulfils: "\<And>x g. blessed x \<Longrightarrow> naturallyWants x g \<Longrightarrow> hasGood x g"
  shows "blessed p \<longleftrightarrow> (\<forall>g. naturallyWants p g \<longrightarrow> hasGood p g)"
proof
  show "blessed p \<Longrightarrow> \<forall>g. naturallyWants p g \<longrightarrow> hasGood p g" using fulfils by blast
  assume all: "\<forall>g. naturallyWants p g \<longrightarrow> hasGood p g"
  have "possessesEnd p" using lack[of p] all by blast
  then show "blessed p" by (rule enough)
qed

end
