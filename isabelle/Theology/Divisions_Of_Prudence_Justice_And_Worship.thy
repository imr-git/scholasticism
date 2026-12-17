theory Divisions_Of_Prudence_Justice_And_Worship
  imports The_Objects_Of_Opposition_And_The_Works_Of_Charity
begin

lemma an_apparent_resemblance_to_a_virtue_and_an_open_contrary_can_be_distinct_ways_of_falling_short:
  fixes seems genuine :: "'a \<Rightarrow> bool"
    and sound crafty rash :: "'a"
  assumes "seems sound \<and> genuine sound"
    "seems crafty \<and> \<not> genuine crafty"
    "\<not> seems rash \<and> \<not> genuine rash"
  shows "((\<exists> a. seems a \<and> genuine a) \<and> \<not> (\<forall> a. seems a \<longrightarrow> genuine a)) \<and> (\<exists> a. \<not> seems a \<and> \<not> genuine a)"
  using assms by blast

lemma the_word_part_can_name_a_species_of_justice_or_a_distinct_relation_to_the_whole:
  fixes species associated genuinePart :: "'d \<Rightarrow> bool"
    and distribution annexed :: "'d"
  assumes "species distribution"
    "associated annexed \<and> \<not> species annexed"
    "\<forall> d. species d \<longrightarrow> genuinePart d"
    "\<forall> d. associated d \<longrightarrow> genuinePart d"
  shows "genuinePart distribution \<and> genuinePart annexed \<and> \<not> (\<forall> d. genuinePart d \<longrightarrow> species d)"
  using assms by blast

lemma acceptance_of_persons_is_classified_by_the_distribution_which_it_distorts:
  fixes relation :: "'a \<Rightarrow> 'r"
    and distribution exchange :: "'r"
    and favoritism :: "'a"
  assumes "relation favoritism = distribution"
    "distribution \<noteq> exchange"
  shows "relation favoritism = distribution \<and> relation favoritism \<noteq> exchange"
  using assms by auto

lemma harm_to_possessions_can_be_an_involuntary_injury_to_the_neighbor_who_holds_them:
  fixes harmsGoods harmsPerson againstWill harmsNeighbor involuntary :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "harmsGoods deed \<and> \<not> harmsPerson deed"
    "againstWill deed"
    "\<forall> a. harmsGoods a \<longrightarrow> harmsNeighbor a"
    "\<forall> a. harmsNeighbor a \<longrightarrow> againstWill a \<longrightarrow> involuntary a"
  shows "(harmsNeighbor deed \<and> involuntary deed) \<and> \<not> (\<forall> a. harmsNeighbor a \<longrightarrow> harmsPerson a)"
  using assms by blast

lemma verbal_injury_can_occur_inside_and_outside_a_judicial_proceeding:
  fixes harmsBySpeech inCourt :: "'a \<Rightarrow> bool"
    and testimony insult :: "'a"
  assumes "harmsBySpeech testimony \<and> inCourt testimony"
    "harmsBySpeech insult \<and> \<not> inCourt insult"
  shows "(\<exists> a. harmsBySpeech a \<and> inCourt a) \<and> \<not> (\<forall> a. harmsBySpeech a \<longrightarrow> inCourt a)"
  using assms by blast

lemma abstention_from_an_injury_leaves_open_whether_a_person_has_rendered_a_good_that_is_due:
  fixes refrains renders fulfills :: "'p \<Rightarrow> bool"
    and debtor :: "'p"
  assumes "refrains debtor"
    "\<not> renders debtor"
    "\<forall> p. fulfills p \<longleftrightarrow> refrains p \<and> renders p"
  shows "\<not> fulfills debtor \<and> \<not> (\<forall> p. refrains p \<longrightarrow> fulfills p)"
  using assms by blast

lemma a_promise_can_refer_to_a_future_offering_while_delivery_at_the_time_of_the_promise_is_absent:
  fixes promises delivers :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
    and now later :: "'t"
    and gift :: "'g"
  assumes "promises now gift"
    "\<not> delivers now gift"
    "delivers later gift"
  shows "(\<exists> t. delivers t gift) \<and> now \<noteq> later \<and> \<not> (\<forall> t g. promises t g \<longrightarrow> delivers t g)"
  using assms by auto

lemma speech_using_the_divine_name_has_distinct_purposes_in_oath_adjuration_and_invocation:
  fixes usesName :: "'a \<Rightarrow> bool"
    and purpose :: "'a \<Rightarrow> 'e"
    and oath appeal :: "'a"
    and confirms induces :: "'e"
  assumes "usesName oath \<and> purpose oath = confirms"
    "usesName appeal \<and> purpose appeal = induces"
    "confirms \<noteq> induces"
  shows "usesName oath \<and> usesName appeal \<and> purpose oath \<noteq> purpose appeal"
  using assms by auto

lemma a_superstitious_act_can_have_the_appearance_of_worship_while_contempt_can_oppose_worship_openly:
  fixes presentsWorship rightlyWorships :: "'a \<Rightarrow> bool"
    and genuine superstitious contemptuous :: "'a"
  assumes "presentsWorship genuine \<and> rightlyWorships genuine"
    "presentsWorship superstitious \<and> \<not> rightlyWorships superstitious"
    "\<not> presentsWorship contemptuous \<and> \<not> rightlyWorships contemptuous"
  shows "((\<exists> a. presentsWorship a \<and> rightlyWorships a) \<and> \<not> (\<forall> a. presentsWorship a \<longrightarrow> rightlyWorships a)) \<and> (\<exists> a. \<not> presentsWorship a \<and> \<not> rightlyWorships a)"
  by (rule an_apparent_resemblance_to_a_virtue_and_an_open_contrary_can_be_distinct_ways_of_falling_short[where seems=presentsWorship and genuine=rightlyWorships and sound=genuine and crafty=superstitious and rash=contemptuous, OF assms])

end
