theory Perfect_Consent_The_Difficulty_Of_Detection_And_Two_Orders_Of_Gravity_Disputed
  imports The_Arduous_Good_Gregorys_Four_Species_And_Bernards_Twelve_Degrees_Disputed
begin

lemma the_psalm_gloss_would_make_every_fault_grave_only_if_every_fault_had_fully_formed_pride:
  fixes fault completePride grave :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fault a \<longrightarrow> completePride a"
    "\<forall> a. completePride a \<longrightarrow> grave a"
  shows "\<forall> a. fault a \<longrightarrow> grave a"
  using assms by blast

lemma a_desirable_excellence_can_benefit_a_neighbor_even_when_the_mode_of_seeking_it_opposes_divine_order:
  fixes benefitsNeighbor refusesRule accordsWithDivineLove :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "benefitsNeighbor act"
    "refusesRule act"
    "\<forall> a. accordsWithDivineLove a \<longrightarrow> \<not> refusesRule a"
  shows "\<exists> a. benefitsNeighbor a \<and> \<not> accordsWithDivineLove a"
  using assms by blast

lemma the_fact_that_a_good_work_can_become_an_occasion_for_pride_does_not_make_pride_an_effect_proper_to_virtue:
  fixes good occasion proud :: "'a \<Rightarrow> bool"
    and modest proudOfGood :: "'a"
  assumes "good modest \<and> \<not> proud modest"
    "good proudOfGood \<and> occasion proudOfGood \<and> proud proudOfGood"
  shows "(\<exists> a. good a \<and> occasion a \<and> proud a) \<and> \<not> (\<forall> a. good a \<longrightarrow> proud a)"
  using assms by blast

lemma gregorys_language_of_a_sign_supports_gravity_when_the_case_is_attributed_to_pride_itself:
  fixes condemnedFor merelyVenial :: "'a \<Rightarrow> bool"
    and pride :: "'a"
  assumes "condemnedFor pride"
    "\<forall> a. merelyVenial a \<longrightarrow> \<not> condemnedFor a"
  shows "\<not> merelyVenial pride"
  using assms by blast

lemma possible_influence_over_each_kind_is_compatible_with_a_nonproud_occasion:
  "\<exists>prideIn::bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>k. \<exists>t. prideIn k t) \<and> \<not> (\<forall>k t. prideIn k t)"
  by (rule possible_pride_in_every_kind_does_not_make_every_instance_proud)

lemma a_refusal_of_divine_rule_and_injury_to_a_neighbor_have_different_conditions:
  fixes completePride refusesRule outranksNeighbor :: "'a \<Rightarrow> bool"
    and hiddenAct publicAct :: "'a"
  assumes "completePride hiddenAct \<and> \<not> outranksNeighbor hiddenAct"
    "completePride publicAct \<and> outranksNeighbor publicAct"
    "\<forall> a. completePride a \<longrightarrow> refusesRule a"
  shows "(\<exists> a. refusesRule a \<and> \<not> outranksNeighbor a) \<and> (\<exists> b. refusesRule b \<and> outranksNeighbor b)"
  using assms by blast

lemma one_persons_pride_in_humility_can_be_an_incidental_consequence_without_humility_as_its_proper_cause:
  fixes good occasion proud :: "'a \<Rightarrow> bool"
    and modest ostentatious :: "'a"
  assumes "good modest \<and> \<not> proud modest"
    "good ostentatious \<and> occasion ostentatious \<and> proud ostentatious"
  shows "(\<exists> a. good a \<and> occasion a \<and> proud a) \<and> \<not> (\<forall> a. good a \<longrightarrow> proud a)"
  by (rule the_fact_that_a_good_work_can_become_an_occasion_for_pride_does_not_make_pride_an_effect_proper_to_virtue[where good=good and occasion=occasion and proud=proud and modest=modest and proudOfGood=ostentatious, OF assms])

lemma difficulty_of_noticing_pride_in_a_good_work_does_not_show_an_overpowering_impulse:
  fixes hardToNotice intense :: "'a \<Rightarrow> bool"
    and motive :: "'a"
  assumes "hardToNotice motive"
    "\<not> intense motive"
  shows "\<not> (\<forall> a. hardToNotice a \<longrightarrow> intense a)"
  using assms by blast

lemma ranking_faults_by_their_opposed_virtues_requires_the_same_measure_as_the_comparison_of_gravity:
  fixes greaterByObject greaterByAversion :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and other pride :: "'v"
  assumes "greaterByObject other pride"
  shows "(\<forall> x y. greaterByObject x y \<longrightarrow> greaterByAversion x y) \<longrightarrow> greaterByAversion other pride"
  using assms by blast

lemma the_inference_from_punishment_to_a_graver_subsequent_fault_requires_a_rule_about_relative_gravity:
  fixes permittedAfter atLeastAsGrave :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first later :: "'a"
  assumes "permittedAfter later first"
  shows "(\<forall> a b. permittedAfter a b \<longrightarrow> atLeastAsGrave a b) \<longrightarrow> atLeastAsGrave later first"
  using assms by blast

lemma the_glosss_ranking_of_pride_is_compatible_with_reserving_it_to_the_formal_measure_of_aversion:
  fixes directAversion formallyGrave :: "'a \<Rightarrow> bool"
    and pride :: "'a"
  assumes "directAversion pride"
    "\<forall> a. directAversion a \<longrightarrow> formallyGrave a"
  shows "\<exists> a. directAversion a \<and> formallyGrave a"
  by (rule the_rank_assigned_to_pride_depends_on_aversion_as_a_formal_principle[where directAversion=directAversion and formallyGrave=formallyGrave and pride=pride, OF assms])

lemma a_movement_hidden_before_discernment_lacks_deliberate_contempt_when_rational_consent_is_absent:
  fixes movement consent contempt :: "'a \<Rightarrow> bool"
    and impulse :: "'a"
  assumes "movement impulse"
    "\<not> consent impulse"
    "\<forall> a. contempt a \<longrightarrow> consent a"
  shows "\<exists> a. movement a \<and> \<not> contempt a"
  by (rule an_unconsented_proud_movement_lacks_a_condition_of_deliberate_contempt[where proudMovement=movement and rationalConsent=consent and deliberateContempt=contempt and impulse=impulse, OF assms])

lemma cases_of_the_same_material_offense_can_differ_in_gravity_when_one_proceeds_from_contempt:
  fixes material :: "'a \<Rightarrow> 'm"
    and contempt ignorant :: "'a"
    and greaterAversion :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "material contempt = material ignorant"
    "greaterAversion contempt ignorant"
    "\<forall> x. \<not> greaterAversion x x"
  shows "\<exists> a b. a \<noteq> b \<and> material a = material b \<and> greaterAversion a b"
  using assms by metis

lemma a_later_fault_can_be_less_grave_yet_more_manifest_than_the_pride_it_exposes:
  "\<exists>gravity::bool \<Rightarrow> nat. \<exists>visibility::bool \<Rightarrow> nat. gravity False < gravity True \<and> visibility True < visibility False"
  apply (rule exI[where x="\<lambda>p::bool. if p then (2::nat) else 1"])
  apply (rule exI[where x="\<lambda>p::bool. if p then (1::nat) else 2"])
  by simp

end
