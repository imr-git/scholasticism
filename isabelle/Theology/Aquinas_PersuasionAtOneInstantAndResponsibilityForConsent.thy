theory Aquinas_PersuasionAtOneInstantAndResponsibilityForConsent
  imports Aquinas_TheNaturalRankOfTheRebelAndTheEvidenceForTwoOpinions
begin

lemma a_common_time_excludes_another_acts_causality_only_if_causal_priority_is_always_a_strict_priority_in_time:
  fixes exhort assent :: "'kind"
    and time :: "'kind \<Rightarrow> nat"
    and causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "time exhort = time assent"
    "\<forall> a b. causes a b \<longrightarrow> time a < time b"
  shows "\<not> causes exhort assent"
  using assms less_irrefl by metis

lemma pride_would_exclude_submitting_to_a_lesser_lord_if_preferring_the_higher_lord_held_regardless_of_the_promised_advantage:
  fixes god chief follower :: "'person"
    and higher :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and assents :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and proud :: "'person \<Rightarrow> bool"
  assumes "higher god chief"
    "proud follower"
    "\<forall> p a b. proud p \<longrightarrow> higher a b \<longrightarrow> \<not> assents p b"
  shows "\<not> assents follower chief \<and> (proud follower \<and> higher god chief)"
  using assms by blast

lemma ranking_the_followers_above_the_instigator_in_malice_contradicts_the_received_ranking_if_consent_to_submission_always_has_the_weaker_motive:
  fixes leader follower :: "'person"
    and malice :: "'person \<Rightarrow> nat"
    and weakMotive :: "'person \<Rightarrow> bool"
    and joins :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "malice follower < malice leader"
    "joins follower leader \<longrightarrow> weakMotive follower"
    "weakMotive follower \<longrightarrow> malice leader < malice follower"
  shows "\<not> joins follower leader"
  using assms less_asym by metis

lemma the_single_dragon_and_the_distinct_stars_he_draws_provide_an_image_of_a_leader_and_of_others_who_join_him:
  fixes leader follower :: "'person"
    and claimedPower imitation :: "'kind"
    and aim :: "'person \<Rightarrow> 'kind"
    and falls :: "'person \<Rightarrow> bool"
    and assents :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "follower \<noteq> leader"
    "falls leader"
    "assents follower leader"
    "\<forall> p. assents p leader \<longrightarrow> falls p"
    "aim leader = claimedPower"
    "claimedPower \<noteq> imitation"
  shows "(\<exists> p. p \<noteq> leader \<and> falls p \<and> assents p leader) \<and> \<not> (\<forall> p. falls p \<longrightarrow> p = leader)"
  using a_single_leading_spirit_in_the_dragon_image_does_not_make_the_fall_solitary[where leader=leader and follower=follower and equalPower=claimedPower and imitation=imitation and aim=aim and falls=falls and assentsTo=assents, OF assms] by blast

lemma a_suggestion_received_by_free_consent_can_make_the_follower_culpable_and_explain_his_subsequent_subjection:
  fixes leader follower :: "'person"
    and urges agrees subjectTo forced :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and culpable :: "'person \<Rightarrow> bool"
  assumes "urges leader follower"
    "agrees follower leader"
    "\<not> forced leader follower"
    "\<forall> p q. urges p q \<longrightarrow> agrees q p \<longrightarrow> culpable q"
    "\<forall> p q. culpable p \<longrightarrow> agrees p q \<longrightarrow> subjectTo p q"
  shows "(culpable follower \<and> subjectTo follower leader) \<and> \<not> forced leader follower"
  using suggestion_and_free_consent_in_the_fall[where chief=leader and follower=follower and suggests=urges and consentsTo=agrees and subjectTo=subjectTo and culpable=culpable, OF assms(1,2,4,5)] assms(3) by blast

lemma penal_subjection_is_a_consequence_of_consent_under_the_stated_rule_and_does_not_alone_reconstruct_every_cause_of_that_subjection:
  fixes consenting other :: "'person"
    and accepts punishedUnder :: "'person \<Rightarrow> bool"
  assumes "accepts consenting"
    "\<forall> p. accepts p \<longrightarrow> punishedUnder p"
    "punishedUnder other \<and> \<not> accepts other"
  shows "(punishedUnder consenting \<and> punishedUnder other) \<and> \<not> (\<forall> p. punishedUnder p \<longrightarrow> accepts p)"
  using assms by blast

lemma a_hearer_can_assent_at_the_completion_of_speech_and_an_intelligible_exhortation_can_therefore_be_modelled_without_a_second_time_of_consent:
  fixes conception speechStart speechEnd humanAssent angelSpeech angelAssent :: "nat"
    and influence :: "bool"
  assumes "conception = speechStart"
    "speechEnd = humanAssent"
    "angelSpeech = angelAssent"
    "influence"
  shows "(conception = speechStart \<and> speechEnd = humanAssent) \<and> (influence \<and> \<not> (angelSpeech < angelAssent))"
  using assms by auto

lemma a_subordinate_can_choose_a_lower_lord_for_a_greater_claimed_benefit_under_that_lord:
  fixes god leader :: "'person"
    and rank gain :: "'person \<Rightarrow> nat"
    and preferred :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "rank leader < rank god"
    "gain god < gain leader"
    "\<forall> x y. gain y < gain x \<longrightarrow> preferred x y"
  shows "(rank leader < rank god \<and> preferred leader god) \<and> \<not> (\<forall> x y. preferred x y \<longrightarrow> rank y \<le> rank x)"
  using assms by (metis not_le)

lemma when_each_angel_acts_with_its_whole_natural_power_a_stronger_instigator_can_exceed_the_followers_in_the_intensity_of_fault:
  fixes leader follower :: "'person"
    and power intensity malice :: "'person \<Rightarrow> nat"
  assumes "power follower < power leader"
    "\<forall> p. intensity p = power p"
    "\<forall> p q. intensity p < intensity q \<longrightarrow> malice p < malice q"
  shows "intensity follower < intensity leader \<and> malice follower < malice leader"
  using assms by auto

end
