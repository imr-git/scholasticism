theory Creation_And_Angelic_Time
  imports Lombard_Angelic_Creation Lombard_Creative_Goodness
begin

lemma the_free_communication_of_beatitude_can_leave_the_giver_undiminished:
  assumes "good before = good after" "participates after" "\<not> participates before"
  shows "good before = good after \<and> participates after \<and> \<not> (\<forall>s t. good s = good t \<longrightarrow> (participates s \<longleftrightarrow> participates t))"
  using assms by blast

lemma rational_enjoyment_requires_understanding_and_can_be_reached_through_ordered_love:
  assumes "\<And>p. enjoys p \<Longrightarrow> understands p" "\<And>p. ordered p \<Longrightarrow> understands p \<Longrightarrow> loves p"
    "\<And>p. ordered p \<Longrightarrow> loves p \<Longrightarrow> possesses p" "\<And>p. ordered p \<Longrightarrow> possesses p \<Longrightarrow> enjoys p"
  shows "\<forall>p. ordered p \<longrightarrow> (enjoys p \<longleftrightarrow> understands p)" using assms by blast

lemma ministry_for_another_need_not_confer_dominion_on_the_beneficiary:
  assumes "master \<noteq> servant" "benefits thing servant" "owns master thing" "\<And>a b x. owns a x \<Longrightarrow> owns b x \<Longrightarrow> a = b"
  shows "benefits thing servant \<and> \<not> owns servant thing" using assms by blast

lemma created_goodness_insofar_as_one_exists_leaves_open_a_defect_in_conduct:
  assumes "created p" "\<And>x. created x \<Longrightarrow> exists_as x" "\<And>x. exists_as x \<Longrightarrow> good_as_being x" "\<not> good_in_conduct p"
  shows "good_as_being p \<and> \<not> (\<forall>x. good_as_being x \<longrightarrow> good_in_conduct x)" using assms by blast

lemma being_lord_when_time_begins_entails_no_preceding_time_without_lordship:
  assumes initial: "\<And>t. \<not> earlier t first" and spirit: "angel = first" and body: "matter = first" and augustine: "lord_of_time first"
  shows "lord_of_time angel \<and> \<not> (\<exists>t. earlier t matter \<and> \<not> lord_of_time t)"
proof -
  have start: "angel = matter \<and> (\<forall>t. \<not> earlier t angel \<and> \<not> earlier t matter)"
    by (rule angel_and_matter_have_no_precreation_interval[where first=first and earlier=earlier])
       (use initial spirit body in auto)
  from start spirit augustine show ?thesis by auto
qed

lemma transmitting_an_opinion_does_not_entail_the_transmitters_assent:
  "\<exists>(reports :: bool \<Rightarrow> unit \<Rightarrow> bool) (endorses :: bool \<Rightarrow> unit \<Rightarrow> bool).
    reports False () \<and> endorses True () \<and> \<not> endorses False ()"
  by (rule exI[of _ "\<lambda>_ _. True"], rule exI[of _ "\<lambda>p _. p"]) simp

lemma the_heaven_at_the_beginning_is_distinct_from_the_second_day_firmament:
  assumes "first \<noteq> second" "begins empyrean = first" "begins firmament = second"
  shows "empyrean \<noteq> firmament" using assms by auto

lemma the_praise_in_job_requires_an_angelic_witness_at_the_foundation:
  assumes "\<exists>x. morning_star x \<and> praises x foundation" "\<And>x. morning_star x \<Longrightarrow> angel x" "\<And>x t. praises x t \<Longrightarrow> exists_at x t"
  shows "\<exists>x. angel x \<and> exists_at x foundation" using assms by blast

lemma one_angel_falling_from_heaven_does_not_prove_every_angel_previously_dwelt_there:
  "\<exists>(falls :: bool \<Rightarrow> bool) (was_there :: bool \<Rightarrow> bool).
    falls True \<and> (\<forall>x. falls x \<longrightarrow> was_there x) \<and> (\<exists>x. was_there x) \<and> \<not> (\<forall>x. was_there x)"
  by (rule exI[of _ id], rule exI[of _ id]) (auto simp: ex_bool_eq)

lemma two_exclusive_temporal_readings_of_first_conflict:
  assumes "created angel" "created heaven_earth" "heaven_earth \<noteq> angel"
    "\<And>x. created x \<Longrightarrow> x \<noteq> angel \<Longrightarrow> earlier angel x"
  shows "\<not> (\<forall>x. created x \<longrightarrow> \<not> earlier x heaven_earth)" using assms by blast

end
