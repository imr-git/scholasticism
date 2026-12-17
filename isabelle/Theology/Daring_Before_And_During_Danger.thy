theory Daring_Before_And_During_Danger
  imports Moral_Anger The_Unequal_Signs_Of_Fear
begin

lemma an_unforeseen_obstacle_can_reverse_the_initial_appearance_of_readiness:
  fixes missed considered surprised persists quick :: "'p \<Rightarrow> bool"
  assumes unseen: "missed hasty" and examined: "considered steady" and start: "quick hasty \<and> \<not> quick steady"
    and unexpected: "\<forall>p. missed p \<longrightarrow> surprised p" and anticipated: "\<forall>p. considered p \<longrightarrow> \<not> surprised p"
    and holds: "\<forall>p. considered p \<longrightarrow> persists p" and retreat: "surprised hasty \<longrightarrow> \<not> persists hasty"
  shows "(quick hasty \<and> \<not> persists hasty) \<and> (\<not> quick steady \<and> persists steady) \<and> \<not> (\<forall>p. quick p \<longrightarrow> persists p)"
proof -
  note result = surprise_distinguishes_rashness_from_fortitude[where overlooked=missed and considered=considered and surprised=surprised and persists=persists and rash=hasty and steady=steady, OF unseen examined unexpected anticipated holds]
  show ?thesis using result start retreat by blast
qed

lemma the_good_of_virtue_can_supply_a_reason_to_persist_after_expectations_change:
  fixes expects willsGood hastyActs steadyActs :: "'t \<Rightarrow> bool"
  assumes "expects early" "\<not> expects late" "\<forall>t. willsGood t" "\<forall>t. hastyActs t \<longleftrightarrow> expects t"
    "\<forall>t. willsGood t \<longrightarrow> steadyActs t"
  shows "(hastyActs early \<and> steadyActs early) \<and> (\<not> hastyActs late \<and> steadyActs late) \<and> early \<noteq> late"
  using assms by blast

lemma an_initial_tremor_can_be_shared_by_the_bold_and_the_fearful:
  fixes towardHeart towardLower shakes :: "'p \<Rightarrow> bool"
  assumes first: "towardHeart bold \<and> \<not> towardLower bold" and other: "towardLower fearful \<and> \<not> towardHeart fearful"
    and heartRoute: "\<forall>p. towardHeart p \<longrightarrow> shakes p" and lowerRoute: "\<forall>p. towardLower p \<longrightarrow> shakes p"
  shows "(shakes bold \<and> shakes fearful) \<and> \<not> (\<forall>p. shakes p \<longrightarrow> towardHeart p) \<and> \<not> (\<forall>p. shakes p \<longrightarrow> towardLower p)"
proof -
  note sign = alternative_causes_of_a_bodily_sign_preclude_an_inference_to_one_route_from_the_sign_alone[where heat=towardHeart and tightening=towardLower and sign=shakes and a=bold and b=fearful, OF first[THEN conjunct1] other heartRoute lowerRoute]
  show ?thesis using sign first by blast
qed

definition measure_of_daring :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "measure_of_daring lim difficulty = (if difficulty \<le> lim then difficulty else 0)"

lemma a_more_difficult_object_can_measure_greater_daring_where_daring_still_occurs:
  fixes lim :: nat
  assumes positive: "0 < lim"
  shows "(\<forall>a b. a < b \<longrightarrow> b \<le> lim \<longrightarrow> measure_of_daring lim a < measure_of_daring lim b) \<and>
    (0 < measure_of_daring lim lim \<and> measure_of_daring lim (lim + 1) = 0) \<and>
    \<not> (\<forall>a b. a < b \<longrightarrow> measure_of_daring lim a \<le> measure_of_daring lim b)"
proof -
  have before: "measure_of_daring lim lim = lim" by (simp add: measure_of_daring_def)
  have after: "measure_of_daring lim (lim + 1) = 0" by (simp add: measure_of_daring_def)
  have within: "\<forall>a b. a < b \<longrightarrow> b \<le> lim \<longrightarrow> measure_of_daring lim a < measure_of_daring lim b"
    by (auto simp add: measure_of_daring_def)
  have counterexample: "\<not> measure_of_daring lim lim \<le> measure_of_daring lim (lim + 1)" using before after positive by simp
  have step: "lim < lim + 1" by simp
  have no: "\<not> (\<forall>a b. a < b \<longrightarrow> measure_of_daring lim a \<le> measure_of_daring lim b)"
  proof
    assume all: "\<forall>a b. a < b \<longrightarrow> measure_of_daring lim a \<le> measure_of_daring lim b"
    have relation: "measure_of_daring lim lim \<le> measure_of_daring lim (lim + 1)" using all[rule_format, OF step] .
    show False using relation counterexample by blast
  qed
  have atlim: "0 < measure_of_daring lim lim" using before positive by simp
  show ?thesis using within atlim after no by blast
qed

lemma a_wound_can_arouse_grief_without_the_anger_that_would_increase_daring:
  fixes hurt grieves angry hopes raised :: "'p \<Rightarrow> bool"
  assumes injury: "hurt one \<and> hurt other" and response: "angry one"
    and grief: "\<forall>p. hurt p \<longrightarrow> grieves p" and needs: "\<forall>p. angry p \<longrightarrow> hopes p"
    and lost: "\<not> hopes other" and effect: "\<forall>p. angry p \<longrightarrow> raised p"
  shows "(hurt one \<and> hopes one \<and> raised one) \<and> (grieves other \<and> \<not> angry other) \<and> \<not> (\<forall>p. hurt p \<longrightarrow> angry p)"
proof -
  note exclusion = anger_requires_grief_and_prospective_redress[where injured=hurt and sorrowful=grieves and angry=angry and expectsRedress=hopes and p=other, OF injury[THEN conjunct2] grief needs lost]
  show ?thesis using exclusion injury response needs effect by blast
qed

end
