theory The_Borrowed_Counsel_And_The_Truth_Of_Practical_Judgment
  imports Moral_Intellectual_Virtues Prudence_In_Action
begin

lemma the_due_deed_done_by_impulse_does_not_meet_the_conditions_for_a_life_of_right_choice:
  fixes living choosing endRight meansRight prudent due :: "'a \<Rightarrow> bool"
  assumes goodLife: "living wise" and election: "\<forall>a. living a \<longrightarrow> choosing a"
    and parts: "\<forall>a. choosing a \<longrightarrow> endRight a \<and> meansRight a" and reason: "\<forall>a. meansRight a \<longrightarrow> prudent a"
    and appearance: "due impulsive" and impulse: "\<not> choosing impulsive"
  shows "(endRight wise \<and> meansRight wise \<and> prudent wise) \<and> (due impulsive \<and> \<not> living impulsive) \<and> \<not> (\<forall>a. due a \<longrightarrow> living a)"
proof -
  have result: "endRight wise \<and> prudent wise"
    by (rule living_well_requires_prudence[where livesWell=living and choosesWell=choosing and rightEnd=endRight and rightMeans=meansRight and prudent=prudent and p=wise, OF goodLife election parts reason])
  then show ?thesis using goodLife election parts appearance impulse by blast
qed

lemma a_finished_tool_can_still_function_after_its_making_without_substituting_for_its_users_choice:
  fixes making cuts directs actsWell :: "'t \<Rightarrow> bool"
  assumes product: "\<not> making finished \<and> cuts finished" and unused: "\<not> directs finished"
    and good: "actsWell current" and exercise_rule: "\<forall>t. actsWell t \<longrightarrow> directs t"
  shows "(cuts finished \<and> \<not> making finished) \<and> \<not> actsWell finished \<and> finished \<noteq> current \<and> \<not> (\<forall>t. cuts t \<longrightarrow> actsWell t)"
  using product unused good exercise_rule by blast

lemma receiving_advice_is_compatible_with_ones_own_judgment_but_mere_compliance_does_not_supply_it:
  fixes advised judges wills perfect outward :: "'p \<Rightarrow> bool"
  assumes received: "advised learner \<and> advised follower" and understands: "judges learner"
    and sameWork: "outward learner \<and> outward follower" and without: "\<not> judges follower"
    and full: "\<forall>p. perfect p \<longrightarrow> judges p \<and> wills p"
  shows "\<not> (\<forall>p. advised p \<longrightarrow> \<not> judges p) \<and> (outward follower \<and> \<not> perfect follower) \<and>
    learner \<noteq> follower \<and> \<not> (\<forall>p. advised p \<longrightarrow> outward p \<longrightarrow> perfect p)"
proof -
  have advice: "advised learner" using received by simp
  have engaged: "\<not> (\<forall>p. advised p \<longrightarrow> \<not> judges p)"
    by (rule being_governed_does_not_remove_an_agents_own_practical_judgment[where governed=advised and exercisesJudgment=judges and citizen=learner, OF advice understands])
  then show ?thesis using received understands sameWork without full by blast
qed

lemma the_same_fitting_choice_can_face_two_outcomes_without_an_infallible_forecast:
  fixes fitting forecastSucceeds :: "bool \<Rightarrow> bool"
  defines fit: "fitting \<equiv> (\<lambda>e. True)" and forecast: "forecastSucceeds \<equiv> (\<lambda>e. e = True)"
  shows "(fitting True \<and> fitting False) \<and> (forecastSucceeds True \<and> \<not> forecastSucceeds False) \<and>
    \<not> (\<forall>e. fitting e \<longrightarrow> forecastSucceeds e)"
proof -
  have witness: "fitting False \<and> \<not> forecastSucceeds False" unfolding fit forecast by simp
  hence counter: "\<not> (\<forall>e. fitting e \<longrightarrow> forecastSucceeds e)" by blast
  show ?thesis using counter unfolding fit forecast by simp
qed

lemma being_among_the_most_useful_gifts_does_not_by_itself_supply_the_necessity_premise:
  fixes rank :: "bool \<Rightarrow> nat" and necessary :: "bool \<Rightarrow> bool"
  defines ranking: "rank \<equiv> (\<lambda>g. 1)" and needs: "necessary \<equiv> (\<lambda>g. g = True)"
  shows "(\<forall>g. rank g \<le> rank False) \<and> rank False = rank True \<and> \<not> necessary False \<and>
    \<not> (\<forall>g. (\<forall>k. rank k \<le> rank g) \<longrightarrow> necessary g)"
proof -
  have witness: "(\<forall>k. rank k \<le> rank False) \<and> \<not> necessary False" unfolding ranking needs by simp
  hence counter: "\<not> (\<forall>g. (\<forall>k. rank k \<le> rank g) \<longrightarrow> necessary g)" by blast
  show ?thesis using counter unfolding ranking needs by simp
qed

end
