theory Aquinas_HeavenlyGoodsMercyAndTheComparisonOfPersons
  imports Aquinas_OneActOfLoveAndUnequalGifts
begin

lemma giving_the_son_for_humanity_would_rank_humanity_above_him_only_if_a_gift_for_another_determined_overall_preference:
  fixes christ humanity :: "'kind"
    and givenFor lovedMore better :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "givenFor christ humanity"
    "better christ humanity"
    "\<forall> x y. givenFor x y \<longrightarrow> lovedMore y x"
  shows "better christ humanity \<and> lovedMore humanity christ"
  using assms by auto

lemma the_inference_from_help_given_to_abrahams_descendants_to_their_higher_rank_requires_an_additional_rule:
  fixes angel human :: "'kind"
    and ranksAbove :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and natureAssumed :: "'kind \<Rightarrow> bool"
    and preferred :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "ranksAbove angel human"
    "natureAssumed human \<and> \<not> natureAssumed angel"
    "\<forall> x y. natureAssumed x \<longrightarrow> \<not> natureAssumed y \<longrightarrow> preferred x y"
  shows "ranksAbove angel human \<and> preferred human angel"
  using assms by auto

lemma the_peter_and_john_objection_uses_two_independent_comparisons_of_love_in_opposite_directions:
  fixes peter john :: "'kind"
    and lovesMoreChrist moreLovedByChrist better :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "lovesMoreChrist peter john \<and> moreLovedByChrist john peter"
    "\<forall> x y. lovesMoreChrist x y \<longrightarrow> better x y"
    "\<forall> x y. moreLovedByChrist x y \<longrightarrow> better x y"
    "\<forall> x y. better x y \<longrightarrow> \<not> better y x"
  shows "False"
  using assms(2)[rule_format,of peter john] assms(3)[rule_format,of john peter] assms(4)[rule_format,of peter john] assms(1) by blast

lemma greater_joy_at_repentance_would_invert_the_rank_of_innocence_only_if_joy_measured_intrinsic_worth_alone:
  fixes innocent penitent :: "'kind"
    and moreExcellent greaterJoy lovedMore :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "moreExcellent innocent penitent"
    "greaterJoy penitent innocent"
    "\<forall> x y. greaterJoy x y \<longrightarrow> lovedMore x y"
  shows "moreExcellent innocent penitent \<and> lovedMore penitent innocent"
  using assms by auto

lemma judging_from_present_rectitude_alone_can_reverse_the_comparison_based_on_the_final_good_given:
  fixes justNow sinner :: "'kind"
    and presentlyBetter greaterFinalGift :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "presentlyBetter justNow sinner"
    "greaterFinalGift sinner justNow"
    "\<forall> x y. greaterFinalGift x y \<longrightarrow> \<not> greaterFinalGift y x"
  shows "\<not> (\<forall> x y. presentlyBetter x y \<longrightarrow> greaterFinalGift x y)"
  using assms(3)[rule_format,of sinner justNow] assms(1,2) by blast

lemma the_appeal_to_likeness_requires_a_comparative_principle_beyond_the_proverb_in_sirach:
  fixes better moreLikeGod moreLoved :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x y. better x y \<longrightarrow> moreLikeGod x y"
    "\<forall> x y. moreLikeGod x y \<longrightarrow> moreLoved x y"
  shows "\<forall> x y. better x y \<longrightarrow> moreLoved x y"
  using assms by auto

lemma the_greater_good_received_yields_greater_love_in_the_sense_established_by_the_previous_article:
  fixes given intended :: "'person \<Rightarrow> 'kind"
    and greater :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and lovedMore :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. intended x = given x"
    "\<forall> x y. greater (intended x) (intended y) \<longrightarrow> lovedMore x y"
  shows "\<forall> x y. greater (given x) (given y) \<longrightarrow> lovedMore x y"
  using greater_good_entails_greater_love_as_to_effect[where given=given and intended=intended and exceeds=greater and lovedMore=lovedMore, OF assms] .

lemma the_honor_conferred_on_christ_and_his_victory_survive_his_being_given_for_others:
  fixes christ rest :: "'kind"
    and given intended :: "'kind \<Rightarrow> nat"
    and lovedMore :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and givenFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. intended x = given x"
    "\<forall> x y. intended y < intended x \<longrightarrow> lovedMore x y"
    "given rest < given christ"
    "givenFor christ rest"
  shows "lovedMore christ rest \<and> givenFor christ rest"
  using the_greater_good_received_yields_greater_love_in_the_sense_established_by_the_previous_article[where given=given and intended=intended and greater="%a b. b < a" and lovedMore=lovedMore, OF assms(1,2)] assms(3,4) by blast

lemma angelic_superiority_in_nature_does_not_impose_a_uniform_ranking_in_grace_and_glory:
  fixes angel human higherHuman lowerAngel :: "'kind"
    and angelic humanKind :: "'kind \<Rightarrow> bool"
    and glory :: "'kind \<Rightarrow> nat"
  assumes "angelic angel \<and> humanKind human \<and> humanKind higherHuman \<and> angelic lowerAngel"
    "glory human < glory angel"
    "glory lowerAngel < glory higherHuman"
  shows "\<not> (\<forall> a h. angelic a \<longrightarrow> humanKind h \<longrightarrow> glory h \<le> glory a) \<and> \<not> (\<forall> a h. angelic a \<longrightarrow> humanKind h \<longrightarrow> glory a \<le> glory h)"
  proof (intro conjI notI)
  assume h: "\<forall> a h. angelic a \<longrightarrow> humanKind h \<longrightarrow> glory h \<le> glory a"
  have l: "glory higherHuman \<le> glory lowerAngel" using h[rule_format,of lowerAngel higherHuman] assms(1) by blast
  show False using l assms(3) by simp
next
  assume h: "\<forall> a h. angelic a \<longrightarrow> humanKind h \<longrightarrow> glory a \<le> glory h"
  have l: "glory angel \<le> glory human" using h[rule_format,of angel human] assms(1) by blast
  show False using l assms(2) by simp
qed

lemma greater_treatment_given_to_the_sick_servant_does_not_measure_greater_dignity_than_the_healthy_son:
  fixes servant son :: "'kind"
    and remedyCost antecedentRank :: "'kind \<Rightarrow> nat"
  assumes "remedyCost son < remedyCost servant"
    "antecedentRank servant \<le> antecedentRank son"
  shows "\<not> (\<forall> x y. remedyCost y < remedyCost x \<longrightarrow> antecedentRank y < antecedentRank x)"
  proof
  assume h: "\<forall> x y. remedyCost y < remedyCost x \<longrightarrow> antecedentRank y < antecedentRank x"
  have inv: "antecedentRank son < antecedentRank servant" by (rule h[THEN spec[where x=servant], THEN spec[where x=son], THEN mp, OF assms(1)])
  show False using inv assms(2) by presburger
qed

lemma augustines_comparison_of_the_human_remedy_and_the_holy_angels_distinguishes_three_orders:
  fixes human angel :: "'kind"
    and remedy need byNature promised :: "'kind \<Rightarrow> nat"
  assumes "remedy angel < remedy human"
    "need angel < need human"
    "byNature human < byNature angel"
    "promised human = promised angel"
  shows "need angel < need human \<and> \<not> (promised angel < promised human) \<and> \<not> (\<forall> x y. remedy x < remedy y \<longrightarrow> byNature x < byNature y)"
  using receiving_a_greater_remedy_can_manifest_greater_need_without_entailing_superiority_to_the_holy_angels[where human=human and holyAngel=angel and remedy=remedy and need=need and naturalRank=byNature and finalBlessing=promised, OF assms] by blast

lemma peter_and_john_as_figures_of_two_lives_supply_different_respects_for_greater_love:
  fixes action contemplation :: "'kind"
    and longing duration :: "'kind \<Rightarrow> nat"
  assumes "longing contemplation < longing action"
    "duration action < duration contemplation"
  shows "\<not> (\<forall> x y. longing y < longing x \<longrightarrow> duration y < duration x)"
  proof
  assume h: "\<forall> x y. longing y < longing x \<longrightarrow> duration y < duration x"
  have inv: "duration contemplation < duration action" by (rule h[THEN spec[where x=action], THEN spec[where x=contemplation], THEN mp, OF assms(1)])
  show False using inv assms(2) by presburger
qed

lemma pastoral_charge_and_personal_intimacy_can_support_opposite_comparisons_without_opposite_judgments_of_charity:
  fixes peter john :: "'kind"
    and members personal :: "'kind \<Rightarrow> nat"
  assumes "members john < members peter"
    "personal peter < personal john"
  shows "\<not> (\<forall> x y. members y < members x \<longrightarrow> personal y < personal x)"
  proof
  assume h: "\<forall> x y. members y < members x \<longrightarrow> personal y < personal x"
  have inv: "personal john < personal peter" by (rule h[THEN spec[where x=peter], THEN spec[where x=john], THEN mp, OF assms(1)])
  show False using inv assms(2) by presburger
qed

lemma visible_fervor_and_familiarity_do_not_determine_hidden_charity_without_a_further_comparison:
  fixes first second :: "'kind"
    and outward inward :: "'kind \<Rightarrow> nat"
  assumes "outward first = outward second"
    "inward first \<noteq> inward second"
  shows "\<not> (\<forall> p q. outward p = outward q \<longrightarrow> inward p = inward q)"
  proof
  assume h: "\<forall> p q. outward p = outward q \<longrightarrow> inward p = inward q"
  show False using h[rule_format,of first second] assms by blast
qed

lemma greater_joy_at_a_recovery_can_follow_greater_renewed_fervor_while_equal_grace_leaves_innocence_preferable:
  fixes vigorous other innocent :: "'kind"
    and penitent :: "'kind \<Rightarrow> bool"
    and grace :: "'kind \<Rightarrow> nat"
  assumes "penitent vigorous \<and> penitent other"
    "grace innocent < grace vigorous"
    "grace other \<le> grace innocent"
  shows "(\<exists> p. penitent p \<and> grace innocent < grace p) \<and> \<not> (\<forall> p. penitent p \<longrightarrow> grace innocent < grace p)"
  using assms by force

lemma the_same_hundred_marks_form_a_greater_relative_gift_against_a_smaller_stock:
  fixes poor king :: "nat"
  assumes "0 < poor"
    "poor < king"
  shows "0 < king \<and> 100 * poor < 100 * king"
  using less_trans[OF assms] assms(2) by simp

lemma present_and_future_goodness_must_be_compared_at_the_dates_when_their_goods_are_given:
  fixes now later :: "'kind"
    and justPerson sinner :: "'kind \<Rightarrow> nat"
  assumes "sinner now < justPerson now"
    "justPerson later < sinner later"
  shows "now \<noteq> later \<and> \<not> (\<forall> t. sinner t \<le> justPerson t)"
  proof (intro conjI notI)
  assume e: "now = later"
  have inv: "sinner later < justPerson later" using assms(1) by (simp only: e)
  show False using inv assms(2) by presburger
next
  assume h: "\<forall> t. sinner t \<le> justPerson t"
  show False using h[THEN spec,of later] assms(2) by presburger
qed

end
