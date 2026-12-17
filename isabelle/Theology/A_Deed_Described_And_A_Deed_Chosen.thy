theory A_Deed_Described_And_A_Deed_Chosen
  imports Moral_Goodness
begin

lemma lifting_a_straw_can_have_natural_goodness_while_its_object_leaves_moral_rank_open:
  fixes straw alms taking :: "'kind"
    and naturalGood includesDue includesDisorder goodKind evilKind :: "'kind \<Rightarrow> bool"
  assumes physical: "naturalGood straw"
    and openDescription: "\<not> includesDue straw \<and> \<not> includesDisorder straw"
    and specificGood: "(\<forall> k. goodKind k \<longrightarrow> includesDue k)"
    and specificBad: "(\<forall> k. evilKind k \<longrightarrow> includesDisorder k)"
    and positive: "includesDue alms"
    and opposition: "includesDisorder taking"
  shows "(naturalGood straw \<and> \<not> goodKind straw \<and> \<not> evilKind straw) \<and> (straw \<noteq> alms \<and> straw \<noteq> taking)"
proof -
  have h: "\<not> goodKind straw \<and> \<not> evilKind straw" by (rule neutral_in_species[where liftingStraw=straw and containsDue=includesDue and containsDisorder=includesDisorder and goodInSpecies=goodKind and evilInSpecies=evilKind, OF openDescription specificGood specificBad])
  show ?thesis using h physical positive opposition openDescription by metis
qed

lemma incomplete_health_can_retain_something_where_total_loss_retains_nothing:
  "\<exists>remaining full :: nat. 0 < remaining \<and> remaining < full \<and> \<not> (remaining = 0 \<or> remaining = full)"
  by (rule exI[of _ 1], rule exI[of _ 2]) simp

lemma the_visible_kind_of_food_does_not_settle_the_eaters_intention:
  fixes temperate indulgent :: "'act"
    and outward :: "'act \<Rightarrow> 'kind"
    and upright :: "'act \<Rightarrow> bool"
  assumes same: "outward temperate = outward indulgent"
    and temperance: "upright temperate"
    and contrary: "\<not> upright indulgent"
  shows "\<not> ((\<forall> x y. outward x = outward y \<longrightarrow> (upright x \<longleftrightarrow> upright y)))"
using assms by blast

lemma a_deliberate_instance_of_an_open_kind_acquires_a_determination_in_its_actual_circumstances:
  fixes a :: "'act"
    and deliberate openKind dueEnd dueCirc good evil :: "'act \<Rightarrow> bool"
  assumes chosen: "deliberate a"
    and neutral: "openKind a"
    and ordered: "(\<forall> x. openKind x \<longrightarrow> dueCirc x \<longrightarrow> dueEnd x \<longrightarrow> good x)"
    and defect: "(\<forall> x. deliberate x \<longrightarrow> \<not> dueCirc x \<longrightarrow> evil x)"
    and misdirection: "(\<forall> x. deliberate x \<longrightarrow> \<not> dueEnd x \<longrightarrow> evil x)"
  shows "(good a \<or> evil a) \<and> \<not> ((\<forall> x. openKind x \<longrightarrow> \<not> good x \<and> \<not> evil x))"
proof -
  have h: "good a \<or> evil a" by (rule individual_deliberate_act_is_not_neutral[where a=a and deliberated=deliberate and neutralInKind=openKind and dueEnd=dueEnd and dueCircumstances=dueCirc and individuallyGood=good and individuallyEvil=evil, OF chosen neutral ordered defect misdirection])
  then show ?thesis using neutral by blast
qed

lemma an_unconsidered_movement_can_fall_outside_the_domain_of_deliberate_moral_acts:
  fixes movement :: "'movement"
    and isHumanMotion deliberated moralAct :: "'movement \<Rightarrow> bool"
  assumes occurred: "isHumanMotion movement"
    and unconsidered: "\<not> deliberated movement"
    and condition: "(\<forall> x. moralAct x \<longrightarrow> deliberated x)"
  shows "isHumanMotion movement \<and> \<not> moralAct movement \<and> \<not> ((\<forall> x. isHumanMotion x \<longrightarrow> moralAct x))"
using assms by blast

lemma a_fault_can_be_against_reason_while_the_agent_harms_only_himself:
  fixes prodigal :: "'deed"
    and harmsNeighbor harmsSelf contraryToReason morallyBad :: "'deed \<Rightarrow> bool"
  assumes selfHarm: "harmsSelf prodigal"
    and noOther: "\<not> harmsNeighbor prodigal"
    and disorder: "contraryToReason prodigal"
    and standard: "(\<forall> a. contraryToReason a \<longrightarrow> morallyBad a)"
  shows "harmsSelf prodigal \<and> morallyBad prodigal \<and> \<not> ((\<forall> a. morallyBad a \<longrightarrow> harmsNeighbor a))"
using assms by blast

lemma a_deliberate_choice_of_rest_can_be_ordered_to_virtue_through_the_bodys_end:
  fixes rest bodilyLife virtue :: "'goal"
    and orderedToward :: "'goal \<Rightarrow> 'goal \<Rightarrow> bool"
  assumes restores: "orderedToward rest bodilyLife"
    and higher: "orderedToward bodilyLife virtue"
    and subordination: "(\<forall> x y z. orderedToward x y \<longrightarrow> orderedToward y z \<longrightarrow> orderedToward x z)"
  shows "orderedToward rest virtue"
using assms by blast

lemma the_argument_from_idle_speech_divides_utterances_by_the_purpose_served:
  fixes words :: "'word"
    and justNeed piousUse goodInPurpose idle accountable :: "'word \<Rightarrow> bool"
  assumes gregory: "(\<forall> w. \<not> (justNeed w \<or> piousUse w) \<longrightarrow> idle w)"
    and matthew: "(\<forall> w. idle w \<longrightarrow> accountable w)"
    and dueUse: "(\<forall> w. justNeed w \<or> piousUse w \<longrightarrow> goodInPurpose w)"
  shows "goodInPurpose words \<or> (idle words \<and> accountable words)"
using assms by blast

lemma a_rule_for_idle_words_needs_an_additional_premise_to_govern_other_deliberate_actions:
  shows "\<exists>speech deliberate assessed :: bool \<Rightarrow> bool. (\<forall>w. speech w \<longrightarrow> assessed w) \<and> (\<exists>w. speech w) \<and> (\<exists>a. deliberate a \<and> \<not> assessed a)"
proof -
  have "\<forall>w::bool. w = True \<longrightarrow> w = True" by simp
  moreover have "\<exists>w::bool. w = True" by blast
  moreover have "\<exists>a::bool. True \<and> a \<noteq> True" by blast
  ultimately show ?thesis by (intro exI[of _ "\<lambda>w::bool. w = True"] exI[of _ "\<lambda>_::bool. True"] exI[of _ "\<lambda>a::bool. a = True"]) simp
qed

end
