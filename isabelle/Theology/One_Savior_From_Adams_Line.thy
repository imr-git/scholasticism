theory One_Savior_From_Adams_Line
  imports Assumable_Nature Lombard_Creation_And_Impeccability_Arguments
begin

lemma suitability_on_the_side_of_nature_is_not_an_essential_property_of_every_bearer:
  fixes word :: "'subject"
  assumes plural: "\<exists>a b. human a \<and> human b \<and> a \<noteq> b" and one: "\<And>p. taken p \<Longrightarrow> p = word"
    and eligible: "\<And>p. human p \<Longrightarrow> apt p"
  shows "(\<forall>s. human s \<longrightarrow> apt s) \<and> \<not> (\<forall>s. human s \<longrightarrow> taken s)"
proof -
  from distinct_human_subjects_exclude_universal_personal_assumption[OF plural one] eligible
  show ?thesis by blast
qed

lemma dying_for_another_presupposes_a_distinction_universal_personal_assumption_removes:
  fixes son other :: "'subject"
  assumes human: "human other" and gift: "diesFor son other"
    and distinct: "\<And>a b. diesFor a b \<Longrightarrow> a \<noteq> b" and one: "\<And>p. assumed p \<Longrightarrow> p = son"
  shows "diesFor son other \<and> \<not> (\<forall>p. human p \<longrightarrow> assumed p)"
  using assms by metis

lemma the_precedence_of_the_firstborn_is_incompatible_with_universal_equality_in_that_dignity:
  fixes rank :: "'subject \<Rightarrow> nat"
  assumes "human first" "human brother" "rank brother < rank first"
  shows "first \<noteq> brother \<and> \<not> (\<forall>x y. human x \<longrightarrow> human y \<longrightarrow> rank x = rank y)"
  using assms by force

lemma a_single_sufficient_mediator_leaves_no_recipient_uncovered:
  fixes son extra :: "'mediator" and reaches :: "'mediator \<Rightarrow> 'recipient \<Rightarrow> bool"
  assumes distinct: "son \<noteq> extra" and suffices: "\<And>r. reaches son r"
  shows "(\<forall>r. (reaches son r \<or> reaches extra r) = reaches son r) \<and>
    (\<exists>m. (m = son \<or> m = extra) \<and> m \<noteq> son)"
  using assms by auto

lemma victory_in_the_defeated_stock_can_be_fitting_while_another_origin_remains_possible:
  fixes chosen other :: "'origin"
  assumes ancestry: "ofAdam chosen" and outside: "\<not> ofAdam other" and alternative: "possible other"
    and fact: "actual chosen" and line: "\<forall>n. actual n \<longrightarrow> ofAdam n" and wins: "victory chosen"
  shows "(actual chosen \<and> ofAdam chosen \<and> victory chosen) \<and>
    (\<exists>n. possible n \<and> \<not> actual n) \<and> \<not> (ofAdam other \<and> victory other)"
proof -
  from an_alternative_lineage_does_not_undo_the_fittingness_of_restoring_adams_own_line[where chosen=chosen and other=other and inAdam=ofAdam and assumable=possible and actual=actual, OF ancestry outside alternative fact line]
    wins outside show ?thesis by blast
qed

lemma adams_need_for_cleansing_excludes_him_as_its_independent_source:
  assumes received: "cleanses christ adam" and patient: "\<And>a b. cleanses a b \<Longrightarrow> needs b"
    and source: "\<not> needs christ"
  shows "needs adam \<and> adam \<noteq> christ \<and> \<not> cleanses adam christ"
  using assms by blast

lemma a_covenant_sign_can_distinguish_an_ancestry_without_transferring_guilt_or_virtue:
  "\<exists>(adamic :: bool \<Rightarrow> bool \<Rightarrow> bool) (signedLine :: bool \<Rightarrow> bool \<Rightarrow> bool) (guilty :: bool \<Rightarrow> bool \<Rightarrow> bool).
    (\<forall>l p. adamic l p) \<and> (\<forall>p. signedLine True p) \<and> (\<forall>p. \<not> signedLine False p) \<and>
    guilty True False \<and> \<not> guilty True True \<and> guilty False False"
  by (intro exI[of _ "\<lambda>l p. True"] exI[of _ "\<lambda>l p. l"] exI[of _ "\<lambda>l p. \<not> p"]; simp)

lemma matching_a_single_assuming_subject_selects_one_of_two_possible_counts:
  "\<exists>possible :: nat \<Rightarrow> bool. possible 1 \<and> possible 2 \<and>
    (\<exists>n. possible n \<and> n = 1) \<and> (\<exists>n. possible n \<and> n \<noteq> 1)"
proof -
  let ?possible = "\<lambda>n :: nat. n = 1 \<or> n = 2"
  have one: "\<exists>n. ?possible n \<and> n = 1" by (rule exI[of _ 1]; simp)
  have two: "\<exists>n. ?possible n \<and> n \<noteq> 1" by (rule exI[of _ 2]; simp)
  show ?thesis by (rule exI[of _ ?possible]; use one two in simp)
qed

lemma reparation_by_the_injured_stock_and_the_elevation_of_weakness_have_three_grounds:
  fixes injured victorious :: "'stock"
  assumes "victorious = injured" "pays victorious" "wins victorious" "wasWeak injured" "raised victorious"
    "\<And>s. pays s \<Longrightarrow> just s" "\<And>s. wins s \<Longrightarrow> honored s" "\<And>s. wasWeak s \<Longrightarrow> raised s \<Longrightarrow> showsPower s"
  shows "just injured \<and> honored injured \<and> showsPower injured"
  using assms by blast

end
