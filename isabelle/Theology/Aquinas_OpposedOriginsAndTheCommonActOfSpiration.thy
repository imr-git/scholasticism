theory Aquinas_OpposedOriginsAndTheCommonActOfSpiration
  imports Aquinas_CountingSubsistentRelationsWithoutDividingTheDivinity
begin

lemma four_relations_would_require_four_personal_bearers_on_an_injective_assignment:
  fixes paternity filiation spiration procession :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and personal :: "'person \<Rightarrow> bool"
  assumes "(paternity \<noteq> filiation \<and> paternity \<noteq> spiration \<and> paternity \<noteq> procession) \<and> (filiation \<noteq> spiration \<and> filiation \<noteq> procession \<and> spiration \<noteq> procession)"
    "\<forall> r. personal (bearer r)"
    "\<forall> r s. bearer r = bearer s \<longrightarrow> r = s"
  shows "(personal (bearer paternity) \<and> personal (bearer filiation) \<and> personal (bearer spiration) \<and> personal (bearer procession)) \<and> ((bearer paternity \<noteq> bearer filiation \<and> bearer paternity \<noteq> bearer spiration \<and> bearer paternity \<noteq> bearer procession) \<and> (bearer filiation \<noteq> bearer spiration \<and> bearer filiation \<noteq> bearer procession \<and> bearer spiration \<noteq> bearer procession))"
  using assms by meson

lemma a_person_for_each_distinct_description_of_origin_would_split_word_from_son:
  fixes intellect natureMode :: "'kind"
    and termOf :: "'kind \<Rightarrow> 'person"
  assumes "intellect \<noteq> natureMode"
    "\<forall> a c. termOf a = termOf c \<longrightarrow> a = c"
  shows "termOf intellect \<noteq> termOf natureMode"
  using assms by auto

lemma passing_every_finite_bound_on_personal_modes_requires_an_unbounded_rule_from_excellence_to_number:
  fixes atGrade :: "nat \<Rightarrow> 'kind"
    and personalMode :: "'kind \<Rightarrow> bool"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "\<forall> n. personalMode (atGrade n) \<and> n \<le> rank (atGrade n)"
  shows "\<not> (\<exists> ceiling. \<forall> x. personalMode x \<longrightarrow> rank x \<le> ceiling)"
  proof
  assume "\<exists> ceiling. \<forall> x. personalMode x \<longrightarrow> rank x \<le> ceiling"
  then obtain bound where upper: "\<forall> x. personalMode x \<longrightarrow> rank x \<le> bound" by blast
  have higherBound: "personalMode (atGrade (bound+1)) \<and> bound+1 \<le> rank (atGrade (bound+1))" using assms(1)[rule_format, of "bound+1"] by blast
  have "rank (atGrade (bound+1)) \<le> bound" using upper higherBound by blast
  with higherBound show False by arith
qed

lemma the_proposed_regress_requires_fresh_personal_productions_after_every_recipient_of_goodness:
  fixes atStep :: "nat \<Rightarrow> 'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and endless :: "nat \<Rightarrow> bool"
  assumes "endless 1"
    "\<forall> n. endless n \<longrightarrow> endless (n+1)"
    "\<forall> n. endless n \<longrightarrow> n \<le> rank (atStep n)"
  shows "\<not> (\<exists> bound. \<forall> p. rank p \<le> bound)"
  proof
  assume "\<exists> bound. \<forall> p. rank p \<le> bound"
  then obtain bound where cap: "\<forall> p. rank p \<le> bound" by blast
  have bounded: "\<forall> n. endless n \<longrightarrow> n \<le> bound" using cap assms(3) by (meson order_trans)
  show False by (rule a_repeated_successor_rule_is_the_premise_needed_to_turn_two_processions_into_an_unbounded_series[where attained=endless and ceiling=bound, OF assms(1,2) bounded])
qed

lemma a_determinate_count_of_the_persons_would_violate_immensity_if_counting_measured_each_persons_magnitude:
  fixes father :: "'kind"
    and counted finiteMagnitude :: "'kind \<Rightarrow> bool"
    and definiteCount :: "bool"
  assumes "counted father \<and> \<not> finiteMagnitude father"
    "definiteCount \<longrightarrow> (\<forall> p. counted p \<longrightarrow> finiteMagnitude p)"
  shows "\<not> definiteCount"
  using assms by auto

lemma the_three_heavenly_witnesses_give_an_exact_personal_count_only_on_an_exhaustive_reading:
  fixes father word spirit :: "'kind"
    and witness personal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. witness x \<longleftrightarrow> x = father \<or> x = word \<or> x = spirit"
    "\<forall> x. personal x \<longrightarrow> witness x"
    "personal father \<and> personal word \<and> personal spirit"
    "father \<noteq> word \<and> father \<noteq> spirit \<and> word \<noteq> spirit"
  shows "(personal father \<and> personal word \<and> personal spirit \<and> father \<noteq> word \<and> father \<noteq> spirit \<and> word \<noteq> spirit) \<and> \<not> (\<exists> x. personal x \<and> x \<noteq> father \<and> x \<noteq> word \<and> x \<noteq> spirit)"
  using assms by blast

lemma the_order_word_before_love_excludes_passive_procession_as_the_relation_of_father_or_son:
  fixes father son :: "'person"
    and wordOrigin loveOrigin :: "'kind"
    and precedes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and receivesOrigin active :: "'person \<Rightarrow> bool"
  assumes "precedes wordOrigin loveOrigin"
    "\<forall> p q. precedes p q \<longrightarrow> \<not> precedes q p"
    "receivesOrigin father \<or> receivesOrigin son \<longrightarrow> precedes loveOrigin wordOrigin"
    "(receivesOrigin father \<or> active father) \<and> (receivesOrigin son \<or> active son)"
  shows "(\<not> receivesOrigin father \<and> \<not> receivesOrigin son) \<and> (active father \<and> active son)"
  using assms by blast

lemma the_exhaustion_by_four_relations_with_common_spiration_leaves_no_fourth_person:
  fixes father son spirit :: "'kind"
    and personal paternal filial active receivesOrigin :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. personal p \<longrightarrow> paternal p \<or> filial p \<or> active p \<or> receivesOrigin p"
    "\<forall> p. paternal p \<longrightarrow> p = father"
    "\<forall> p. filial p \<longrightarrow> p = son"
    "\<forall> p. active p \<longrightarrow> p = father \<or> p = son"
    "\<forall> p. receivesOrigin p \<longrightarrow> p = spirit"
    "personal father \<and> personal son \<and> personal spirit"
    "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "(\<forall> p. personal p \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit) \<and> (father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit)"
  proof -
  note h = three_persons_from_the_opposed_origins[where father=father and son=son and spirit=spirit and personal=personal and paternity=paternal and filiation=filial and spirates=active and proceeds=receivesOrigin, OF assms]
  show ?thesis using h by blast
qed

lemma common_spiration_differs_from_the_two_private_properties_without_constituting_a_fourth_person:
  fixes father son :: "'person"
    and spiration paternity filiation :: "'kind"
    and bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and constitutive :: "'kind \<Rightarrow> bool"
  assumes "bears father spiration"
    "bears son spiration"
    "\<not> bears son paternity"
    "\<not> bears father filiation"
    "father \<noteq> son"
    "\<forall> r p q. constitutive r \<longrightarrow> bears p r \<longrightarrow> bears q r \<longrightarrow> p = q"
  shows "(spiration \<noteq> paternity \<and> spiration \<noteq> filiation) \<and> \<not> constitutive spiration"
  using common_spiration_excludes_two_private_notions[where father=father and son=son and spiration=spiration and paternity=paternity and filiation=filiation and bears=bears, OF assms(1-4)] assms(1,2,5,6) by blast

lemma the_origin_of_the_word_counts_as_generation_while_loves_mode_does_not:
  fixes word love :: "'kind"
    and livingFrom likeness sameNature asInclination generated :: "'kind \<Rightarrow> bool"
  assumes "livingFrom word"
    "likeness word"
    "sameNature word"
    "\<forall> x. livingFrom x \<longrightarrow> likeness x \<longrightarrow> sameNature x \<longrightarrow> generated x"
    "asInclination love"
    "\<forall> x. asInclination x \<longrightarrow> \<not> likeness x"
    "\<forall> x. generated x \<longrightarrow> likeness x"
  shows "(generated word \<and> \<not> generated love) \<and> word \<noteq> love"
  proof -
  have g: "generated word" by (rule the_word_proceeds_by_generation[where word=word and livingFrom=livingFrom and likeness=likeness and sharesNature=sameNature and generation=generated, OF assms(1-4)])
  have n: "\<not> generated love" by (rule procession_of_love_is_not_generation[where love=love and asLikeness=likeness and asInclination=asInclination and generated=generated, OF assms(5-7)])
  show ?thesis using g n by auto
qed

lemma angelic_simplicity_blocks_a_uniform_increase_in_distinct_internal_powers_with_perfection:
  fixes angel human imagination sensation :: "'kind"
    and morePerfect hasPower :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "morePerfect angel human"
    "hasPower human imagination \<and> hasPower human sensation"
    "\<not> hasPower angel imagination \<and> \<not> hasPower angel sensation"
  shows "(\<exists> p. hasPower human p \<and> \<not> hasPower angel p) \<and> \<not> (\<forall> a b p. morePerfect a b \<longrightarrow> hasPower b p \<longrightarrow> hasPower a p)"
  using assms by blast

lemma one_goodness_can_be_communicated_and_received_without_assigning_to_every_recipient_the_role_of_origin:
  fixes father spirit :: "'person"
    and goodness :: "'person \<Rightarrow> 'kind"
    and proceedsAsLove originates :: "'person \<Rightarrow> bool"
  assumes "goodness father = goodness spirit"
    "originates father \<and> proceedsAsLove spirit"
    "\<forall> p. proceedsAsLove p \<longrightarrow> \<not> originates p"
  shows "\<not> originates spirit \<and> \<not> (\<forall> p q. goodness p = goodness q \<longrightarrow> originates p \<longrightarrow> originates q)"
  using assms by blast

lemma enumeration_of_persons_can_coexist_with_equal_divine_magnitude_in_each:
  fixes father son :: "'person"
    and position :: "'person \<Rightarrow> nat"
    and greatness :: "'person \<Rightarrow> 'kind"
  assumes "position father \<noteq> position son"
    "greatness father = greatness son"
  shows "(\<exists> p q. position p \<noteq> position q \<and> greatness p = greatness q) \<and> \<not> (\<forall> p q. position p \<noteq> position q \<longrightarrow> greatness p \<noteq> greatness q)"
  using assms by blast

end
