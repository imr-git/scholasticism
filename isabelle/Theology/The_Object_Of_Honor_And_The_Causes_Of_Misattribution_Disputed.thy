theory The_Object_Of_Honor_And_The_Causes_Of_Misattribution_Disputed
  imports Visible_Signs_And_The_Prototype_Of_Religious_Honor_Disputed
begin

lemma ranking_interior_and_exterior_worship_settles_the_ranking_of_faults_only_under_a_rule_about_their_opposites:
  fixes higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and opposes :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and interior exterior :: "'g"
    and internalFault outwardFault :: "'a"
  assumes "higher interior exterior"
    "opposes internalFault interior"
    "opposes outwardFault exterior"
    "\<forall> a b x y. opposes a x \<longrightarrow> opposes b y \<longrightarrow> higher x y \<longrightarrow> graver a b"
  shows "graver internalFault outwardFault"
  using assms by blast

lemma the_comparison_with_blasphemy_requires_a_measure_of_directness_and_an_order_preserved_by_that_measure:
  fixes moreDirect graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and blasphemy misplacedHonor :: "'a"
  assumes "moreDirect blasphemy misplacedHonor"
    "\<forall> a b. moreDirect a b \<longrightarrow> graver a b"
  shows "graver blasphemy misplacedHonor"
  using assms by blast

lemma the_argument_from_a_punishment_in_romans_one_requires_every_punitive_consequence_to_be_graver:
  fixes punitiveConsequenceOf graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and later earlier :: "'a"
  assumes "punitiveConsequenceOf later earlier"
    "\<forall> a b. punitiveConsequenceOf a b \<longrightarrow> graver a b"
  shows "graver later earlier"
  using assms by blast

lemma a_comparison_of_two_particular_doctrines_does_not_order_every_instance_of_their_general_kinds:
  fixes doctrinalError misplacedCult :: "'a \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and particularError otherError practice :: "'a"
  assumes "graver particularError practice"
    "doctrinalError otherError"
    "misplacedCult practice"
    "\<not> graver otherError practice"
  shows "graver particularError practice \<and> \<not> (\<forall> a b. doctrinalError a \<longrightarrow> misplacedCult b \<longrightarrow> graver a b)"
  using assms by blast

lemma the_glosss_near_equality_in_galatians_does_not_require_exact_equality:
  fixes nearInRank equalInRank :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and observedRite idolatrousRite :: "'a"
  assumes "nearInRank observedRite idolatrousRite"
    "\<not> equalInRank observedRite idolatrousRite"
  shows "\<not> (\<forall> a b. nearInRank a b \<longrightarrow> equalInRank a b)"
  using assms by blast

lemma the_gloss_distinguishes_a_spiritual_ranking_from_the_material_circumstance_in_leviticus:
  fixes moralFault measuredByGloss :: "'a \<Rightarrow> bool"
    and idolatry :: "'a"
  assumes "moralFault idolatry"
    "\<forall> a. moralFault a \<longrightarrow> measuredByGloss a"
  shows "\<exists> a. moralFault a \<and> measuredByGloss a"
  using assms by blast

lemma outward_cult_can_add_an_act_to_interior_assent_or_make_a_false_profession_when_that_assent_is_absent:
  fixes exteriorCult inwardlyAssents falseProfession :: "'a \<Rightarrow> bool"
    and sincere simulated :: "'a"
  assumes "exteriorCult sincere"
    "inwardlyAssents sincere"
    "exteriorCult simulated"
    "\<not> inwardlyAssents simulated"
    "\<forall> a. exteriorCult a \<longrightarrow> \<not> inwardlyAssents a \<longrightarrow> falseProfession a"
  shows "(exteriorCult sincere \<and> inwardlyAssents sincere) \<and> (falseProfession simulated \<and> sincere \<noteq> simulated)"
  using assms by auto

lemma an_outward_act_may_itself_contest_the_claim_that_divine_dominion_is_unique:
  fixes divertsExclusiveHonor practicallyContradicts exclusiveClaimContested :: "'a \<Rightarrow> bool"
    and rite :: "'a"
  assumes "divertsExclusiveHonor rite"
    "\<forall> a. divertsExclusiveHonor a \<longrightarrow> practicallyContradicts a"
    "\<forall> a. practicallyContradicts a \<longrightarrow> exclusiveClaimContested a"
  shows "exclusiveClaimContested rite"
  using assms by blast

lemma comparative_visibility_of_a_punishment_does_not_establish_its_comparative_gravity:
  fixes moreManifest graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and consequence earlier :: "'a"
  assumes "moreManifest consequence earlier"
    "\<not> graver consequence earlier"
  shows "\<not> (\<forall> a b. moreManifest a b \<longrightarrow> graver a b)"
  using assms by blast

lemma the_specific_dualism_in_augustines_comparison_blocks_a_universal_ranking_of_all_other_doctrinal_errors:
  fixes doctrinalError claimsTwoOpposedDeities :: "'a \<Rightarrow> bool"
    and otherCreed :: "'a"
  assumes "doctrinalError otherCreed"
    "\<not> claimsTwoOpposedDeities otherCreed"
  shows "\<not> (\<forall> a. doctrinalError a \<longrightarrow> claimsTwoOpposedDeities a)"
  using assms by blast

lemma placing_two_acts_under_a_common_genus_does_not_identify_their_particular_species:
  fixes genus :: "'a \<Rightarrow> 'g"
    and species :: "'a \<Rightarrow> 's"
    and one two :: "'a"
  assumes "genus one = genus two"
    "species one \<noteq> species two"
  shows "\<not> (\<forall> a b. genus a = genus b \<longrightarrow> species a = species b)"
  using assms by blast

lemma the_objection_by_elimination_needs_all_three_proposed_human_grounds_to_be_excluded:
  fixes hasHumanCause fromNature fromVirtue fromFault :: "'a \<Rightarrow> bool"
    and cult :: "'a"
  assumes "\<forall> a. hasHumanCause a \<longrightarrow> fromNature a \<or> fromVirtue a \<or> fromFault a"
    "\<not> fromNature cult"
    "\<not> fromVirtue cult"
    "\<not> fromFault cult"
  shows "\<not> hasHumanCause cult"
  using assms by blast

lemma the_historical_objection_moves_from_human_causation_to_presence_in_every_age:
  fixes presentIn :: "'e \<Rightarrow> bool"
    and early :: "'e"
    and hasHumanCause :: "bool"
  assumes "\<not> presentIn early"
    "hasHumanCause \<longrightarrow> (\<forall> e. presentIn e)"
  shows "\<not> hasHumanCause"
  using assms by blast

lemma attributing_a_completing_cause_to_another_agent_leaves_the_question_of_human_preparation_open:
  fixes prepares completes :: "'c \<Rightarrow> bool"
    and humanAttachment allegedAgency :: "'c"
  assumes "prepares humanAttachment"
    "\<not> completes humanAttachment"
    "completes allegedAgency"
  shows "\<exists> c d. prepares c \<and> completes d \<and> c \<noteq> d"
  using assms by (rule disposition_and_completion_need_not_be_the_same_causal_contribution)

lemma wisdom_fourteen_attributes_a_role_to_human_invention_in_the_genesis_of_the_practice:
  fixes humanContributes sufficientOnItsOwn :: "'c \<Rightarrow> bool"
    and invention :: "'c"
  assumes "humanContributes invention"
    "\<not> sufficientOnItsOwn invention"
  shows "\<exists> c. humanContributes c \<and> \<not> sufficientOnItsOwn c"
  using assms by blast

lemma an_earlier_fault_can_dispose_to_a_practice_which_later_occasions_further_faults:
  fixes precedes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and earlierFault practice laterFault :: "'a"
  assumes "precedes earlierFault practice"
    "precedes practice laterFault"
    "\<forall> a b c. precedes a b \<longrightarrow> precedes b c \<longrightarrow> precedes a c"
    "\<forall> a. \<not> precedes a a"
  shows "precedes earlierFault laterFault \<and> earlierFault \<noteq> laterFault"
  using assms by metis

lemma theological_reasons_assigned_to_different_ages_are_consistent_with_a_human_disposition_that_does_not_always_issue_in_the_same_act:
  fixes vulnerableToError practiceOccurs :: "'e \<Rightarrow> bool"
    and early :: "'e"
  assumes "vulnerableToError early"
    "\<not> practiceOccurs early"
  shows "\<not> (\<forall> e. vulnerableToError e \<longrightarrow> practiceOccurs e)"
  using assms by blast

lemma the_reply_to_augustines_authority_limits_its_explanatory_work_to_the_completing_cause:
  fixes prepares completes :: "'c \<Rightarrow> bool"
    and disposition completingAgency :: "'c"
  assumes "prepares disposition"
    "\<not> completes disposition"
    "completes completingAgency"
  shows "\<exists> c d. prepares c \<and> completes d \<and> c \<noteq> d"
  using assms by (rule attributing_a_completing_cause_to_another_agent_leaves_the_question_of_human_preparation_open)

end
