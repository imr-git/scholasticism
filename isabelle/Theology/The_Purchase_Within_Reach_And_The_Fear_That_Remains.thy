theory The_Purchase_Within_Reach_And_The_Fear_That_Remains
  imports Moral_Virtues_In_Glory The_Four_Conditions_Of_A_Hoped_For_Good
begin

lemma ordering_appetite_toward_a_possessed_good_can_remain_when_hope_terminates:
  assumes fruition: "enjoys p g" and possession: "\<forall>x obj. enjoys x obj \<longrightarrow> possesses x obj"
    and future: "\<forall>x obj. hopes x obj \<longrightarrow> \<not> possesses x obj" and order: "ordered p"
  shows "(ordered p \<and> possesses p g) \<and> \<not> hopes p g"
proof -
  have "\<not> hopes p g" by (rule attainment_of_the_hoped_for_end_terminates_hope[where hopes=hopes and possesses=possesses and enjoys=enjoys and a=p and g=g, OF fruition possession future])
  with assms show ?thesis by blast
qed

lemma completion_ends_a_movement_toward_its_own_term:
  assumes "\<And>a b. moving a b \<Longrightarrow> \<not> complete a b" "complete s g"
  shows "\<not> moving s g \<and> \<not> (\<forall>x. complete s x \<longrightarrow> moving s x)"
  using assms by blast

lemma reverence_can_remain_without_servile_fear_or_fear_of_separation:
  assumes "reveres" "\<not> penaltyPossible \<and> \<not> separationPossible"
    "fearsPenalty \<Longrightarrow> penaltyPossible" "fearsSeparation \<Longrightarrow> separationPossible"
  shows "(reveres \<and> \<not> fearsPenalty \<and> \<not> fearsSeparation) \<and> \<not> (reveres \<longrightarrow> fearsSeparation)"
  using assms by blast

lemma expecting_a_later_penalty_is_weaker_than_fearing_with_hope_of_escape:
  assumes "after later now" "penalty later" "\<And>t. after t now \<Longrightarrow> penalty t \<Longrightarrow> expects t"
    "strictFear \<Longrightarrow> hopeOfEscape" "\<not> hopeOfEscape"
  shows "(\<exists>t. after t now \<and> expects t) \<and> \<not> strictFear"
  using assms by blast

lemma desire_for_bodily_glory_needs_neither_kind_of_hope:
  assumes "body \<noteq> god" "desires body" "secured body" "\<And>x. theological x \<Longrightarrow> x = god"
    "\<And>x. ordinary x \<Longrightarrow> difficult x" "\<And>x. secured x \<Longrightarrow> \<not> difficult x"
  shows "desires body \<and> \<not> theological body \<and> \<not> ordinary body"
  using assms by blast

lemma an_available_purchase_refutes_the_conversion_of_future_desire_into_hope:
  assumes hope: "hoped prize" and buy: "wanted purchase" and ready: "futureGood purchase \<and> \<not> difficult purchase"
    and marks: "\<forall>x. hoped x \<longrightarrow> futureGood x \<and> difficult x \<and> possible x"
    and prior: "\<And>x. hoped x \<Longrightarrow> wanted x"
  shows "(wanted purchase \<and> \<not> hoped purchase) \<and> \<not> (\<forall>x. wanted x \<longrightarrow> futureGood x \<longrightarrow> hoped x)"
proof -
  have "wanted purchase \<and> \<not> hoped purchase"
    using desire_and_hope_can_share_a_prize_while_only_desire_reaches_the_easy_good[where desired=wanted and hoped=hoped and difficult=difficult and futureGood=futureGood and possible=possible and prize=prize and easy=purchase, OF hope buy ready marks prior] by blast
  with ready show ?thesis by blast
qed

lemma an_enjoyed_good_can_be_welcomed_continually_without_remaining_future:
  fixes good :: "'g"
  shows "\<exists>(welcomes :: nat \<Rightarrow> 'g \<Rightarrow> bool) (possesses :: nat \<Rightarrow> 'g \<Rightarrow> bool).
    (\<forall>t. welcomes t good \<and> possesses t good) \<and> \<not> (\<forall>t g. welcomes t g \<longrightarrow> \<not> possesses t g)"
  by (rule exI[where x="\<lambda>_ g. g = good"], rule exI[where x="\<lambda>_ g. g = good"], simp)

end
