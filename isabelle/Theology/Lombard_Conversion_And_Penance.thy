theory Lombard_Conversion_And_Penance
  imports Lombard_Baptism_And_Table
begin

lemma persistence_excludes_change_of_sensible_form:
  fixes before after :: "'state"
    and sensible :: "'state \<Rightarrow> 'form"
    and formalChange :: "'state \<Rightarrow> 'state \<Rightarrow> bool"
  assumes visible: "sensible before = sensible after"
    and criterion: "\<forall>a b. formalChange a b \<longrightarrow> sensible a \<noteq> sensible b"
  shows "\<not> formalChange before after"
  using assms by metis

lemma whole_presence_is_shared_by_distinct_portions:
  fixes left right :: "'portion"
    and christ :: "'body"
    and wholeAt :: "'portion \<Rightarrow> 'body"
  assumes partition: "left \<noteq> right"
    and first: "wholeAt left = christ"
    and second: "wholeAt right = christ"
  shows "\<exists>a b. a \<noteq> b \<and> wholeAt a = wholeAt b"
  using assms by metis

lemma distinct_memorials_can_commemorate_one_oblation:
  fixes yesterday today :: "'rite"
    and passion :: "'event"
    and commemorates :: "'rite \<Rightarrow> 'event"
  assumes recurrence: "yesterday \<noteq> today"
    and yesterdayRef: "commemorates yesterday = passion"
    and todayRef: "commemorates today = passion"
  shows "\<not> (\<forall>a b. commemorates a = commemorates b \<longrightarrow> a = b)"
  using assms by metis

lemma davids_two_pardons_refute_a_once_only_rule:
  fixes first census :: "'occasion"
    and pardonedDavid :: "'occasion \<Rightarrow> bool"
  assumes distinct: "first \<noteq> census"
    and former: "pardonedDavid first"
    and latter: "pardonedDavid census"
  shows "\<not> (\<forall>a b. pardonedDavid a \<longrightarrow> pardonedDavid b \<longrightarrow> a = b)"
  using assms by metis

lemma retention_when_restitution_is_possible_defeats_penance:
  fixes debt :: "'good"
    and wronglyHeld canReturn restored :: "'good \<Rightarrow> bool"
    and genuine :: "bool"
  assumes held: "wronglyHeld debt"
    and possible: "canReturn debt"
    and refusal: "\<not> restored debt"
    and restitution: "genuine \<longrightarrow> (\<forall>g. wronglyHeld g \<longrightarrow> canReturn g \<longrightarrow> restored g)"
  shows "\<not> genuine"
  using assms by metis

lemma outward_performance_with_hatred_fails_satisfaction:
  fixes penitent :: "'person"
    and performs retainsHatred satisfied :: "'person \<Rightarrow> bool"
  assumes appearance: "performs penitent"
    and hatred: "retainsHatred penitent"
    and amendment: "\<forall>p. satisfied p \<longrightarrow> \<not> retainsHatred p"
  shows "\<exists>p. performs p \<and> \<not> satisfied p"
  using assms by metis

lemma lepers_cleansed_before_inspection_limit_temporal_necessity:
  fixes journey :: "'occasion"
    and cleansed seeking inspected :: "'occasion \<Rightarrow> bool"
  assumes cure: "cleansed journey"
    and command: "seeking journey"
    and enRoute: "\<not> inspected journey"
  shows "(\<exists>t. seeking t \<and> cleansed t) \<and> \<not> (\<forall>t. cleansed t \<longrightarrow> inspected t)"
  using assms by metis

lemma mistaken_human_binding_does_not_determine_divine_judgment:
  fixes penitent :: "'person"
    and humanBound divinelyBound trulyBound :: "'person \<Rightarrow> bool"
  assumes sentence: "humanBound penitent"
    and truth: "\<not> trulyBound penitent"
    and justJudge: "\<forall>p. divinelyBound p \<longrightarrow> trulyBound p"
  shows "\<not> (\<forall>p. humanBound p \<longrightarrow> divinelyBound p)"
  using assms by metis

lemma caiaphas_refutes_inference_from_gift_to_merit:
  fixes caiaphas :: "'person"
    and prophesies goodLife highPriest :: "'person \<Rightarrow> bool"
  assumes office: "highPriest caiaphas"
    and utterance: "prophesies caiaphas"
    and life: "\<not> goodLife caiaphas"
  shows "\<not> (\<forall>p. highPriest p \<longrightarrow> prophesies p \<longrightarrow> goodLife p)"
  using assms by metis

lemma sufficient_contrition_excludes_further_purgation_for_that_debt:
  fixes dying :: "'person"
    and outwardComplete contritionSuffices debtRemains furtherPenalty :: "'person \<Rightarrow> bool"
  assumes death: "\<not> outwardComplete dying"
    and sorrow: "contritionSuffices dying"
    and satisfaction: "\<forall>p. contritionSuffices p \<longrightarrow> \<not> debtRemains p"
    and penalty: "\<forall>p. furtherPenalty p \<longrightarrow> debtRemains p"
  shows "\<exists>p. \<not> outwardComplete p \<and> \<not> furtherPenalty p"
  using assms by metis

lemma following_a_new_false_opinion_for_advantage_satisfies_the_quoted_definition_without_inventing_it:
  fixes disciple :: "'person"
    and invents follows falseNew seeksGain underDefinition :: "'person \<Rightarrow> bool"
  assumes criterion: "\<forall>p. underDefinition p \<longleftrightarrow> falseNew p \<and> seeksGain p \<and> (invents p \<or> follows p)"
    and opinion: "falseNew disciple"
    and motive: "seeksGain disciple"
    and adherence: "follows disciple"
    and otherAuthor: "\<not> invents disciple"
  shows "underDefinition disciple \<and> \<not> (\<forall>p. underDefinition p \<longrightarrow> invents p)"
  using assms by metis

end
