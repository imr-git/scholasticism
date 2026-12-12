theory The_Soft_Answer_And_The_Injury_Done_By_A_Friend
  imports Moral_Anger_Causes The_Measure_Of_Redress_And_The_Persistence_Of_Hatred
begin

lemma a_soft_answer_can_mitigate_anger_while_the_offense_remains_an_acknowledged_fact:
  fixes admits respect lessContempt calms spokeSoftly offended :: "'p \<Rightarrow> bool"
  assumes confession: "admits penitent" and past: "offended penitent" and humble: "spokeSoftly penitent"
    and honors: "\<forall>x. admits x \<longrightarrow> respect x" and sign0: "\<forall>x. respect x \<longrightarrow> lessContempt x"
    and remedy: "\<forall>x. lessContempt x \<longrightarrow> calms x" and toneAlone: "spokeSoftly quiet \<and> \<not> respect quiet"
  shows "(offended penitent \<and> spokeSoftly penitent \<and> calms penitent) \<and> \<not> (\<forall>x. spokeSoftly x \<longrightarrow> respect x)"
  using acknowledgment_can_mitigate_anger[where acknowledges=admits and signalsRespect=respect
    and lessContempt=lessContempt and mitigated=calms, OF confession honors sign0 remedy] past humble toneAlone by blast

lemma the_same_lower_standing_can_accompany_an_affront_or_a_request_for_pardon:
  fixes lower slight supplicates seemsUnfitting seemsRespectful disposedToAnger :: "'p \<Rightarrow> bool"
  assumes cases0: "(lower offender \<and> slight offender) \<and> (lower suppliant \<and> supplicates suppliant)"
    and appraisal: "\<forall>x. lower x \<longrightarrow> slight x \<longrightarrow> seemsUnfitting x"
    and raises: "\<forall>x. seemsUnfitting x \<longrightarrow> disposedToAnger x"
    and esteem: "\<forall>x. supplicates x \<longrightarrow> seemsRespectful x" and calm: "\<forall>x. seemsRespectful x \<longrightarrow> \<not> disposedToAnger x"
  shows "seemsUnfitting offender \<and> seemsRespectful suppliant \<and>
    (disposedToAnger offender \<and> \<not> disposedToAnger suppliant) \<and> \<not> (\<forall>x. lower x \<longrightarrow> disposedToAnger x)"
  using assms by blast

lemma sparing_the_seated_person_can_illustrate_appeasement_without_attributing_penitence_to_the_dog:
  fixes seated spared confession :: "'e \<Rightarrow> bool"
  assumes posture: "seated encounter" and response: "\<forall>e. seated e \<longrightarrow> spared e" and wordless: "\<not> confession encounter"
  shows "spared encounter \<and> \<not> (\<forall>e. spared e \<longrightarrow> confession e)"
  using assms by blast

lemma death_and_an_excess_of_prior_suffering_can_each_remove_a_ground_for_further_redress:
  fixes dead canFeel canMakeFeel :: "'p \<Rightarrow> bool" and suffered :: "'p \<Rightarrow> nat" and due :: nat
  assumes death: "dead deceased" and insensible: "\<forall>p. dead p \<longrightarrow> \<not> canFeel p"
    and condition: "\<forall>p. canMakeFeel p \<longrightarrow> canFeel p" and living: "canFeel survivor" and excess: "due < suffered survivor"
  shows "\<not> canMakeFeel deceased \<and> \<not> dead survivor \<and> \<not> suffered survivor \<le> due \<and>
    \<not> (\<forall>p. \<not> suffered p \<le> due \<longrightarrow> dead p)"
proof -
  have bounds: "\<forall>n. due < n \<longrightarrow> \<not> n \<le> due"
    using judged_recompense_has_a_limit_that_unqualified_pursuit_of_harm_need_not_have[of due]
    by (simp only: Let_def; blast)
  then show ?thesis using assms by blast
qed

lemma a_friends_harm_or_failure_to_help_can_appear_unfitting_without_any_lower_rank:
  fixes friend hurts withholds helpExpected treatsAsSlight lower :: "'e \<Rightarrow> bool"
  assumes active_case: "friend active \<and> hurts active"
    and omission: "friend omitted \<and> withholds omitted \<and> \<not> hurts omitted \<and> \<not> lower omitted"
    and bond: "\<forall>e. friend e \<longrightarrow> helpExpected e"
    and treachery: "\<forall>e. friend e \<longrightarrow> hurts e \<longrightarrow> treatsAsSlight e"
    and failure: "\<forall>e. helpExpected e \<longrightarrow> withholds e \<longrightarrow> treatsAsSlight e"
  shows "treatsAsSlight active \<and> treatsAsSlight omitted \<and>
    \<not> (\<forall>e. treatsAsSlight e \<longrightarrow> hurts e) \<and> \<not> (\<forall>e. treatsAsSlight e \<longrightarrow> lower e)"
  using assms by blast

lemma the_same_reproach_can_be_easier_to_bear_from_an_open_enemy_than_from_a_former_companion:
  fixes words :: "'e \<Rightarrow> 'w" and expected betrayed :: "'e \<Rightarrow> bool" and burden :: "'e \<Rightarrow> nat"
  assumes same: "words enemy = words companion" and publicHostility: "expected enemy \<and> \<not> betrayed enemy"
    and breach: "\<not> expected companion \<and> betrayed companion"
    and weight: "\<forall>a b. words a = words b \<longrightarrow> expected a \<longrightarrow> \<not> betrayed a \<longrightarrow> \<not> expected b \<longrightarrow> betrayed b \<longrightarrow> burden a < burden b"
  shows "burden enemy < burden companion \<and> \<not> (\<forall>a b. words a = words b \<longrightarrow> burden a = burden b)"
  using assms by (metis less_irrefl)

lemma once_the_greatest_penalty_has_been_suffered_no_strict_increase_can_still_be_due:
  fixes already due :: nat
  assumes terminal: "due \<le> already"
  shows "\<not> (\<exists>n. already < n \<and> n \<le> due) \<and> (due < already \<longrightarrow> \<not> already \<le> due)"
  using terminal by auto

end
