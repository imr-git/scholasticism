theory Aquinas_TheAssentOfFaithAndRevealedSigns
  imports Aquinas_PropheticSightAndKnowledgeFromEffects
begin

lemma a_shared_limit_on_knowledge_of_the_essence_compares_two_modes_only_if_that_limit_fixes_all_their_contents:
  fixes grace nature :: "'kind"
    and essenceUnknown :: "'kind \<Rightarrow> bool"
    and extent :: "'kind \<Rightarrow> nat"
  assumes "essenceUnknown grace \<and> essenceUnknown nature"
    "\<forall> x y. essenceUnknown x \<longrightarrow> essenceUnknown y \<longrightarrow> extent x = extent y"
  shows "extent grace = extent nature"
  using assms(1) assms(2)[rule_format, where x=grace and y=nature] by blast

lemma use_of_phantasms_in_both_modes_implies_equal_knowledge_only_if_the_mode_of_illumination_is_irrelevant:
  fixes natural revealed :: "'kind"
    and usesImage :: "'kind \<Rightarrow> bool"
    and depth :: "'kind \<Rightarrow> nat"
  assumes "usesImage natural \<and> usesImage revealed"
    "\<forall> x y. usesImage x \<longrightarrow> usesImage y \<longrightarrow> depth x = depth y"
  shows "depth natural = depth revealed"
  using assms(1) assms(2)[rule_format, where x=natural and y=revealed] by blast

lemma gregorys_exclusion_of_sight_from_faith_would_exclude_knowledge_only_on_a_visual_criterion:
  fixes article :: "'kind"
    and believed seen cognized :: "'kind \<Rightarrow> bool"
  assumes "believed article"
    "\<forall> k. believed k \<longrightarrow> \<not> seen k"
    "\<forall> k. cognized k \<longrightarrow> seen k"
  shows "\<not> cognized article"
  using assms by auto

lemma pauls_distinction_between_disclosed_wisdom_and_the_princes_ignorance_gives_a_witness_of_unequal_knowledge:
  fixes wisdom :: "'kind"
    and spiritReveals apostleKnows princesKnow :: "'kind \<Rightarrow> bool"
  assumes "spiritReveals wisdom \<and> \<not> princesKnow wisdom"
    "\<forall> k. spiritReveals k \<longrightarrow> apostleKnows k"
  shows "\<exists> k. apostleKnows k \<and> \<not> princesKnow k"
  using assms by auto

lemma a_divinely_formed_sign_and_its_explanatory_disclosure_extend_the_ordinary_range:
  fixes sign :: "'person"
    and truth :: "'kind"
    and natural grace :: "'kind \<Rightarrow> bool"
    and revealed :: "'person \<Rightarrow> bool"
    and signifies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. natural k \<longrightarrow> grace k"
    "revealed sign \<and> signifies sign truth \<and> \<not> natural truth"
    "\<forall> f k. revealed f \<longrightarrow> signifies f k \<longrightarrow> grace k"
  shows "(\<forall> k. natural k \<longrightarrow> grace k) \<and> (\<exists> k. grace k \<and> \<not> natural k)"
  using revealed_signs_extend_what_is_known[where naturallyKnown=natural and knownByGrace=grace and signOf=signifies and revealedSign=revealed, OF assms(1) _ assms(3)] assms(2) by blast

lemma a_trinitarian_truth_can_be_known_by_revelation_without_quidditative_knowledge_of_god:
  fixes trinity :: "'kind"
    and naturallyKnown revealedKnown :: "'kind \<Rightarrow> bool"
    and knowsEssence :: "bool"
  assumes "revealedKnown trinity"
    "\<not> naturallyKnown trinity"
    "\<not> knowsEssence"
  shows "\<not> knowsEssence \<and> \<not> (\<forall> k. revealedKnown k \<longrightarrow> naturallyKnown k)"
  using assms by auto

lemma greater_light_can_yield_greater_understanding_even_if_a_phantasm_is_common:
  fixes first second :: "'person"
    and image :: "'kind"
    and uses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and light understanding :: "'person \<Rightarrow> nat"
  assumes "uses first image \<and> uses second image"
    "light first < light second"
    "\<forall> x y. uses x image \<longrightarrow> uses y image \<longrightarrow> light x < light y \<longrightarrow> understanding x < understanding y"
  shows "(uses first image \<and> uses second image) \<and> understanding first < understanding second"
  using assms(1,2) assms(3)[rule_format, where x=first and y=second] by blast

lemma the_witnesses_vision_can_explain_determinate_faith_without_conferring_the_believers_own_science:
  fixes witness believer :: "'person"
    and article :: "'kind"
    and sees assents knowsScientifically :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and trusts :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "sees witness article \<and> trusts believer witness"
    "\<forall> p q k. trusts p q \<longrightarrow> sees q k \<longrightarrow> assents p k"
    "\<not> sees believer article"
    "\<forall> p k. knowsScientifically p k \<longrightarrow> sees p k"
  shows "assents believer article \<and> \<not> knowsScientifically believer article"
  using assms by auto

end
