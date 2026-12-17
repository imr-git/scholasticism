theory Aquinas_AWholeOrderItsOfficesAndTheirDegrees
  imports Aquinas_OneRulerAndSeveralModesOfReceivingAnOrder
begin

lemma the_number_of_subordinate_ranks_does_not_determine_the_number_of_the_arrangements_that_contain_them:
  fixes first second :: "'rank"
    and society :: "'rank \<Rightarrow> 'whole"
  assumes "first \<noteq> second"
    "society first = society second"
  shows "(\<exists> a b. a \<noteq> b \<and> society a = society b) \<and> \<not> (\<forall> a b. society a = society b \<longrightarrow> a = b)"
  using assms by blast

lemma sharing_every_kind_of_gift_does_not_prevent_two_recipients_from_communicating_one_of_those_gifts_in_unequal_measure:
  fixes first second :: "'angel"
    and light :: "'gift"
    and has :: "'angel \<Rightarrow> 'gift \<Rightarrow> bool"
    and teaches :: "'angel \<Rightarrow> 'gift \<Rightarrow> nat"
  assumes "\<forall> a g. has a g"
    "teaches first light < teaches second light"
  shows "(has first light \<and> has second light) \<and> \<not> (\<forall> a b g. has a g \<longrightarrow> has b g \<longrightarrow> teaches a g = teaches b g)"
  using assms by (metis less_irrefl)

lemma dionysiuss_priest_and_hierarch_share_lower_functions_while_higher_functions_distinguish_their_offices:
  fixes priest hierarch :: "'minister"
    and purges teaches consecrates :: "'minister \<Rightarrow> bool"
  assumes "purges priest \<and> purges hierarch \<and> teaches priest \<and> teaches hierarch"
    "consecrates hierarch \<and> \<not> consecrates priest"
  shows "priest \<noteq> hierarch \<and> \<not> (\<forall> a b. purges a \<longrightarrow> purges b \<longrightarrow> teaches a \<longrightarrow> teaches b \<longrightarrow> (consecrates a \<longleftrightarrow> consecrates b))"
  using assms by metis

lemma christs_exaltation_above_every_power_in_ephesians_is_compatible_with_different_orders_in_one_angelic_hierarchy:
  fixes first second :: "'order"
    and group :: "'order \<Rightarrow> 'hierarchy"
    and underChrist :: "'order \<Rightarrow> bool"
  assumes "\<forall> ordr. underChrist ordr"
    "first \<noteq> second"
    "group first = group second"
  shows "(\<exists> a b. a \<noteq> b \<and> group a = group b \<and> underChrist a \<and> underChrist b) \<and> \<not> (\<forall> a b. group a = group b \<longrightarrow> a = b)"
  using assms by blast

lemma the_distinct_acts_of_judge_and_fighter_can_mark_two_orders_of_office_in_a_single_city:
  fixes judge fighter :: "'member"
    and civic :: "'member \<Rightarrow> bool"
    and work officeKind :: "'member \<Rightarrow> 'task"
    and orderOf :: "'member \<Rightarrow> 'member"
  assumes "civic judge \<and> civic fighter"
    "work judge \<noteq> work fighter"
    "\<forall> x. work x = officeKind (orderOf x)"
  shows "(civic judge \<and> civic fighter) \<and> orderOf judge \<noteq> orderOf fighter"
  using the_orders_of_a_hierarchy_are_distinguished_by_office[where director=judge and executor=fighter and office=work and orderOf=orderOf and officeKind=officeKind, OF assms(2-3)] assms(1) by blast

lemma reducing_many_offices_to_three_grades_also_requires_a_middle_grade_and_exhaustion_by_the_three:
  fixes upper intermediate lower :: "'grade"
    and a b c :: "'office"
    and degree :: "'office \<Rightarrow> 'grade"
  assumes "upper \<noteq> intermediate \<and> upper \<noteq> lower \<and> intermediate \<noteq> lower"
    "degree a = upper \<and> degree b = intermediate \<and> degree c = lower"
    "\<forall> ordr. degree ordr = upper \<or> degree ordr = intermediate \<or> degree ordr = lower"
  shows "(a \<noteq> b \<and> a \<noteq> c \<and> b \<noteq> c) \<and> (\<forall> g. (\<exists> ordr. degree ordr = g) \<longleftrightarrow> (g = upper \<or> g = intermediate \<or> g = lower))"
  using assms by metis

lemma the_order_that_comprehends_several_grades_can_be_one_although_two_of_its_grades_are_distinct:
  fixes senior junior :: "'grade"
    and contains :: "'hierarchy \<Rightarrow> 'grade \<Rightarrow> bool"
    and whole :: "'hierarchy"
  assumes "senior \<noteq> junior"
    "contains whole senior \<and> contains whole junior"
  shows "(\<exists> h. contains h senior \<and> contains h junior) \<and> \<not> (\<forall> h a b. contains h a \<longrightarrow> contains h b \<longrightarrow> a = b)"
  using assms by blast

lemma two_knowers_can_possess_the_same_gift_while_only_one_can_communicate_what_is_known:
  fixes master pupil :: "'person"
    and knows teaches :: "'person \<Rightarrow> bool"
  assumes "knows master \<and> knows pupil"
    "teaches master \<and> \<not> teaches pupil"
  shows "(knows pupil \<and> \<not> teaches pupil) \<and> master \<noteq> pupil \<and> \<not> (\<forall> a. knows a \<longrightarrow> teaches a)"
  using assms by metis

lemma taking_the_least_in_the_kingdom_as_an_angel_requires_an_identification_beyond_the_comparison_of_john_with_one_greater:
  fixes angel christ :: "'person"
    and compared :: "'person \<Rightarrow> bool"
    and isAngelicCreature :: "'person \<Rightarrow> bool"
  assumes "compared angel \<and> compared christ"
    "isAngelicCreature angel \<and> \<not> isAngelicCreature christ"
  shows "(\<exists> p. compared p \<and> isAngelicCreature p) \<and> (\<exists> p. compared p \<and> \<not> isAngelicCreature p) \<and> \<not> (\<forall> p. compared p \<longrightarrow> isAngelicCreature p)"
  using assms by blast

lemma if_even_the_least_angel_can_perform_the_three_acts_their_bare_possession_cannot_distinguish_two_heavenly_orders:
  fixes bishop low high :: "'minister"
    and angel purges illuminates perfects :: "'minister \<Rightarrow> bool"
    and office :: "'minister \<Rightarrow> 'office"
  assumes "purges bishop \<and> illuminates bishop \<and> perfects bishop"
    "\<forall> x. angel x \<longrightarrow> (purges bishop \<longrightarrow> purges x) \<and> (illuminates bishop \<longrightarrow> illuminates x) \<and> (perfects bishop \<longrightarrow> perfects x)"
    "angel low \<and> angel high"
    "office low \<noteq> office high"
  shows "(\<forall> x. angel x \<longrightarrow> purges x \<and> illuminates x \<and> perfects x) \<and> (purges low \<and> illuminates high) \<and> office low \<noteq> office high"
  using assms by blast

end
