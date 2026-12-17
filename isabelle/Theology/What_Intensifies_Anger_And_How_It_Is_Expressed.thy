theory What_Intensifies_Anger_And_How_It_Is_Expressed
  imports The_Duration_Of_Anger_And_Its_Two_Kinds_Of_Causal_Priority_Disputed
begin

datatype ground_of_increase = EaseOfArousal | RememberedSorrow | RefusalToRestBeforeRedress

fun intensifier :: "transmitted_description \<Rightarrow> ground_of_increase" where
  "intensifier GallDescription = EaseOfArousal" |
  "intensifier SettledDescription = RememberedSorrow" |
  "intensifier RancorDescription = RefusalToRestBeforeRedress"

lemma the_three_characterizations_preserve_the_distinction_between_onset_memory_and_resolution:
  shows "(intensifier (anger_counterpart QuickDisposition) = EaseOfArousal \<and>
    intensifier (anger_counterpart BitterDisposition) = RememberedSorrow \<and>
    intensifier (anger_counterpart ObstinateDisposition) = RefusalToRestBeforeRedress) \<and>
    (\<forall>a b. anger_counterpart a = anger_counterpart b \<longrightarrow> a = b)"
proof -
  have inverse: "\<forall>a. recover_anger_disposition (anger_counterpart a) = a"
    using the_three_labels_attributed_to_gregory_correspond_to_aristotles_three_descriptions_via_their_characteristic_features by (rule conjunct1)
  have injective: "\<forall>a b. anger_counterpart a = anger_counterpart b \<longrightarrow> a = b"
    using inverse by metis
  show ?thesis using injective by simp
qed

lemma even_equal_duration_can_leave_unsettled_whether_memory_or_intended_redress_sustains_anger:
  assumes sameTime: "duration bitter = duration obstinate" and memory: "cause bitter = RememberedSorrow"
    and aim: "cause obstinate = RefusalToRestBeforeRedress"
  shows "bitter \<noteq> obstinate \<and> \<not> (\<forall>a b. duration a = duration b \<longrightarrow> cause a = cause b)"
proof -
  have different: "cause bitter \<noteq> cause obstinate" using memory aim by simp
  have counter: "\<not> (\<forall>a b. duration a = duration b \<longrightarrow> cause a = cause b)"
    using duration_alone_cannot_distinguish_retained_sorrow_from_unyielding_insistence_on_redress[where duration=duration and causeOf=cause and bitter=bitter and obstinate=obstinate, OF sameTime different] .
  show ?thesis using different counter by auto
qed

lemma a_name_covering_swift_arousal_and_fixed_resolution_need_not_give_them_the_same_extension:
  shows "let named = (\<lambda>quick fixed :: bool. quick \<or> fixed) in
    (named True False \<and> named False True \<and> named True True) \<and>
    \<not> (\<forall>q f. named q f \<longrightarrow> f) \<and> \<not> (\<forall>q f. named q f \<longrightarrow> q)"
  by (simp add: Let_def all_bool_eq)

lemma the_completed_insult_includes_two_earlier_stages_without_making_every_inward_anger_an_insult:
  assumes expression: "\<forall>a. expressive a \<longrightarrow> inward a" and injurious: "\<forall>a. insult a \<longrightarrow> expressive a"
    and unspoken: "inward silent \<and> \<not> expressive silent" and completed: "insult finished"
  shows "(inward finished \<and> expressive finished \<and> insult finished) \<and> (inward silent \<and> \<not> insult silent) \<and>
    \<not> (\<forall>a. inward a \<longrightarrow> insult a)"
proof -
  have stages: "inward finished \<and> expressive finished"
    using the_third_matthean_stage_of_anger_includes_the_inward_and_expressive_stages_in_aquinass_interpretation[OF expression injurious, rule_format, OF completed] .
  show ?thesis using stages unspoken injurious completed by blast
qed

lemma one_object_of_redress_is_compatible_with_distinct_subject_side_differences:
  fixes redress :: "'g"
  shows "\<exists>object :: transmitted_description \<Rightarrow> 'g. (\<forall>d. object d = redress) \<and>
    \<not> (\<exists>f. \<forall>d. f (object d) = intensifier d)"
proof -
  have distinct: "intensifier GallDescription \<noteq> intensifier SettledDescription" by simp
  show ?thesis
  proof (rule exI[of _ "\<lambda>d::transmitted_description. redress"], rule conjI)
    show "\<forall>d::transmitted_description. redress = redress" by simp
    show "\<not> (\<exists>f. \<forall>d. f redress = intensifier d)" using distinct by metis
  qed
qed

lemma the_same_outward_manifestation_can_accompany_two_inwardly_different_episodes:
  assumes same: "stage first = stage second" and ca: "disposition first = RememberedSorrow"
    and cb: "disposition second = RefusalToRestBeforeRedress"
  shows "\<not> (\<exists>interpret. \<forall>a. interpret (stage a) = disposition a)"
proof -
  have different: "disposition first \<noteq> disposition second" using ca cb by simp
  have incompatible: "\<not> (\<forall>a b. stage a = stage b \<longrightarrow> disposition a = disposition b)"
    using classifying_two_episodes_by_their_stage_need_not_classify_them_by_the_disposition_that_explains_their_persistence[where stage=stage and disposition=disposition and flare=first and grudge=second, OF same different] .
  show ?thesis using incompatible by metis
qed

end
