theory Aquinas_TheDignityOfTheGiverAndTheRecipient
  imports Aquinas_AnOrderOfOriginWithoutAnEarlierPerson
begin

lemma the_inference_from_scriptural_subjection_to_lesser_divine_greatness_requires_a_single_unqualified_respect:
  fixes son father :: "'person"
    and spoken divine :: "'kind"
    and lesser subjectTo :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "lesser son father spoken"
    "subjectTo son father spoken"
    "\<forall> p q r. lesser p q r \<longrightarrow> lesser p q divine"
  shows "lesser son father divine \<and> subjectTo son father spoken"
  using assms by blast

lemma personal_paternity_would_make_the_son_inferior_if_possession_of_every_paternal_note_were_required_for_equal_dignity:
  fixes father son :: "'person"
    and paternity :: "'kind"
    and dignity :: "'kind \<Rightarrow> bool"
    and possesses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and equallyGreat :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "possesses father paternity \<and> \<not> possesses son paternity"
    "dignity paternity"
    "\<forall> a b x. equallyGreat a b \<longrightarrow> dignity x \<longrightarrow> possesses a x \<longrightarrow> possesses b x"
  shows "\<not> equallyGreat father son"
  using assms by blast

lemma different_counts_of_notions_would_imply_different_greatness_under_the_additive_model:
  fixes father son :: "'person"
    and count greatness :: "'person \<Rightarrow> nat"
  assumes "count father = 3 \<and> count son = 2"
    "\<forall> p q. count p < count q \<longrightarrow> greatness p < greatness q"
  shows "greatness son < greatness father \<and> greatness son \<noteq> greatness father"
  proof -
    have less: "count son < count father" using assms(1) by simp
    have g: "greatness son < greatness father" using assms(2) less by blast
    then show ?thesis by simp
  qed

lemma pauls_denial_of_usurpation_is_used_as_testimony_to_equality_in_the_form_of_god:
  fixes son father :: "'person"
    and divine servant :: "'kind"
    and equal :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and less :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and humbled :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "equal son father divine"
    "\<forall> a b k. equal a b k \<longrightarrow> \<not> less a b k"
    "humbled son servant"
  shows "(equal son father divine \<and> \<not> less son father divine) \<and> humbled son servant"
  using assms by blast

lemma the_two_created_causes_of_incomplete_filial_perfection_are_absent_in_divine_generation:
  fixes lessThanFather defectiveSource developing :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. lessThanFather t \<longrightarrow> defectiveSource t \<or> developing t"
    "\<forall> t. \<not> defectiveSource t"
    "\<forall> t. \<not> developing t"
  shows "(\<forall> t. \<not> lessThanFather t) \<and> \<not> (\<exists> t. lessThanFather t)"
  using assms by blast

lemma the_adam_and_seth_analogy_transmits_natural_likeness_without_transmitting_the_conditions_of_bodily_birth:
  fixes adam seth father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and bodily :: "'person \<Rightarrow> bool"
    and bornOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "bornOf seth adam \<and> bornOf son father"
    "\<forall> x y. bornOf x y \<longrightarrow> nature x = nature y"
    "bodily seth \<and> \<not> bodily son"
  shows "(nature seth = nature adam \<and> nature son = nature father) \<and> \<not> (\<forall> x y. bornOf x y \<longrightarrow> bodily x)"
  using assms by blast

lemma the_same_person_can_be_lesser_in_the_assumed_nature_and_equal_in_divinity_without_a_contradiction:
  fixes son father :: "'person"
    and human divine :: "'kind"
    and lower equal :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "lower son father human"
    "equal son father divine"
    "\<forall> p q k. equal p q k \<longrightarrow> \<not> lower p q k"
  shows "(lower son father human \<and> \<not> lower son father divine) \<and> human \<noteq> divine"
  using assms by metis

lemma hilarys_authority_of_the_giver_and_the_sons_acknowledgment_of_it_do_not_make_the_received_glory_lesser:
  fixes father son :: "'person"
    and glory :: "'person \<Rightarrow> 'kind"
    and givesTo lessInGlory :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "givesTo father son"
    "glory son = glory father"
    "\<forall> p q. lessInGlory p q \<longrightarrow> glory p \<noteq> glory q"
  shows "givesTo father son \<and> \<not> lessInGlory son father \<and> \<not> (\<forall> p q. givesTo p q \<longrightarrow> lessInGlory q p)"
  using the_fathers_authority_of_giving_the_sons_equal_glory_does_not_entail_inferiority_in_glory[where father=father and son=son and glory=glory and givesTo=givesTo and lessInGlory=lessInGlory] assms by blast

lemma equal_essential_dignity_is_compatible_with_unequal_distribution_of_the_personal_title_paternity:
  fixes father son :: "'person"
    and receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and dignity :: "'person \<Rightarrow> 'kind"
    and paternal :: "'person \<Rightarrow> bool"
  assumes "receivesFrom son father"
    "\<not> receivesFrom father son"
    "dignity son = dignity father"
    "paternal father \<and> \<not> paternal son"
  shows "(dignity father = dignity son \<and> \<not> paternal son) \<and> \<not> (\<forall> a b. receivesFrom a b \<longrightarrow> dignity a \<noteq> dignity b)"
  using asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin[where father=father and son=son and receivesFrom=receivesFrom and degree=dignity, OF assms(1,2,3)] assms(3,4) by auto

lemma the_group_and_each_person_share_the_same_ground_of_greatness_so_adding_persons_does_not_add_divine_greatness:
  fixes single :: "'person"
    and divineTruth groupTruth :: "'kind"
    and among :: "'person \<Rightarrow> bool"
    and truthOf :: "'person \<Rightarrow> 'kind"
    and greatness :: "'kind \<Rightarrow> nat"
  assumes "\<exists> p. among p"
    "\<forall> p. truthOf p = divineTruth"
    "\<forall> p. among p \<longrightarrow> truthOf p = groupTruth"
  shows "groupTruth = truthOf single \<and> \<not> (greatness (truthOf single) < greatness groupTruth)"
  using the_shared_truth_of_persons_considered_together_gives_the_greatness_of_each[where single=single and divineTruth=divineTruth and groupTruth=groupTruth and among=among and truthOf=truthOf and greatness=greatness] assms by (metis less_irrefl)

end
