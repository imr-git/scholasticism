theory Providence_And_The_Measure_Of_Friendship
  imports Moral_Love_Effects Aquinas_TheGoodOfExistenceAndTheFaultOfTheSinner
begin

lemma the_lover_who_retains_command_of_himself_is_compatible_with_a_disposition_to_absorption:
  assumes "loves quiet" "loves absorbed" "attendingElsewhere quiet" "intensely absorbed"
    "\<And>e. loves e \<Longrightarrow> meditates e" "\<And>e. meditates e \<Longrightarrow> intensely e \<Longrightarrow> \<not> attendingElsewhere e"
  shows "(meditates quiet \<and> \<not> intensely quiet) \<and> (meditates absorbed \<and> \<not> attendingElsewhere absorbed) \<and>
    \<not> (\<forall>e. loves e \<longrightarrow> \<not> attendingElsewhere e)"
  using assms by blast

lemma the_same_external_good_can_be_sought_under_two_different_final_references:
  assumes "lover \<noteq> friend" "external lover g" "\<And>act. object act = g"
    "beneficiary False = lover" "beneficiary True = friend"
  shows "(\<forall>act. external lover (object act)) \<and> beneficiary False = lover \<and>
    beneficiary True \<noteq> lover \<and> beneficiary False \<noteq> beneficiary True"
  using assms by simp

lemma one_can_act_for_a_friends_own_good_without_loving_the_friend_more_than_oneself:
  fixes wills exclusive actsFor :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool" and measure :: "'p \<Rightarrow> nat"
  assumes distinct: "lover \<noteq> friend" and wish: "wills lover g friend"
    and service: "actsFor lover g friend" and equal: "measure friend = measure lover"
    and onlySelf: "\<forall>p a q. exclusive p a q \<longrightarrow> wills p a q \<longrightarrow> p = q"
  shows "(wills lover g friend \<and> actsFor lover g friend \<and> \<not> exclusive lover g friend) \<and>
    \<not> (measure lover < measure friend)"
  using friendship_goes_beyond_self_interest[where wishesFor=wills and seeksOnlyForSelf=exclusive
    and p=lover and q=friend and good=g, OF wish distinct onlySelf] service wish equal by simp

lemma the_dionysian_providence_can_reach_the_creature_with_undiminished_power:
  fixes will care moved reaches :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and power :: "bool \<Rightarrow> 'm"
  assumes love: "will god creature" and provide: "\<forall>a b. will a b \<longrightarrow> care a b"
    and outward: "\<forall>a b. care a b \<longrightarrow> reaches a b" and stable: "\<not> moved god creature"
    and full: "power False = power True"
  shows "(reaches god creature \<and> \<not> moved god creature) \<and> \<not> (reaches god creature \<longrightarrow> power False \<noteq> power True)"
  using providential_action_for_the_beloved_is_the_relevant_sense_of_going_outside_oneself
    [where god=god and other=creature and willsGoodFor=will and givesCareTo=care and
      changesPlaceFor=moved and reachesAnother=reaches, OF love provide outward stable] full by blast

end
