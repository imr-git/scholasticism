theory Sources_Of_Prophecy
  imports Nature_Of_Prophecy
begin

lemma natural_observation_cannot_guarantee_a_contingent_outcome_when_the_causes_underdescribe_it:
  assumes "cause first = cause second" "outcome first \<noteq> outcome second"
  shows "\<not> determined_by cause outcome"
  using assms by (rule one_unchanged_observation_cannot_determine_two_opposite_futures)

lemma angelic_mediation_preserves_the_divine_source_of_prophecy:
  fixes divine prophetic :: "'g \<Rightarrow> bool"
    and transmits :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "prophetic gift"
    "\<forall> g. prophetic g \<longrightarrow> divine g"
    "\<forall> g. divine g \<longrightarrow> (\<exists> a. transmits a g)"
  shows "divine gift \<and> (\<exists> a. transmits a gift)"
  using assms by blast

lemma a_disposition_given_together_with_a_gift_need_not_preexist_it:
  fixes preparedEarlier disposedOnReception receivesGift :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "\<not> preparedEarlier recipient"
    "disposedOnReception recipient"
    "receivesGift recipient"
  shows "\<exists> p. receivesGift p \<and> disposedOnReception p \<and> \<not> preparedEarlier p"
  using assms by blast

lemma a_prophetic_charism_can_serve_the_community_without_sanctifying_its_recipient:
  fixes hasProphecy charity sanctifyingGrace :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "hasProphecy speaker"
    "\<not> charity speaker"
    "\<forall> p. sanctifyingGrace p \<longrightarrow> charity p"
  shows "\<not> (\<forall> p. hasProphecy p \<longrightarrow> sanctifyingGrace p)"
  using assms by blast

lemma relative_superiority_of_knowledge_does_not_establish_divine_revelation:
  fixes hiddenFromHumans communicatedByCreatedSpirit directlyAuthorized :: "'p \<Rightarrow> bool"
    and report :: "'p"
  assumes "hiddenFromHumans report"
    "communicatedByCreatedSpirit report"
    "\<not> directlyAuthorized report"
  shows "\<exists> p. hiddenFromHumans p \<and> communicatedByCreatedSpirit p \<and> \<not> directlyAuthorized p"
  using assms by blast

lemma truth_in_one_statement_does_not_establish_the_truth_of_a_whole_teaching:
  fixes teaches trueOf :: "'p \<Rightarrow> bool"
    and accurate falsehood :: "'p"
  assumes "teaches accurate"
    "trueOf accurate"
    "teaches falsehood"
    "\<not> trueOf falsehood"
  shows "(\<exists> p. teaches p \<and> trueOf p) \<and> \<not> (\<forall> p. teaches p \<longrightarrow> trueOf p)"
  using assms by blast

end
