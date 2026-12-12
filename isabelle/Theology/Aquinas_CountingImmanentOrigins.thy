theory Aquinas_CountingImmanentOrigins
  imports Forms_And_Ends Aquinas_TheLikenessConceivedAndTheInclinationOfLove
begin

lemma three_attributes_supply_three_processions_only_under_an_injective_assignment_from_attributes:
  fixes knowledge will power :: "'kind"
    and assigns :: "'kind \<Rightarrow> 'kind"
    and inward :: "'kind \<Rightarrow> bool"
  assumes "power \<noteq> knowledge \<and> power \<noteq> will"
    "inward (assigns power)"
    "\<forall> a c. assigns a = assigns c \<longrightarrow> a = c"
  shows "inward (assigns power) \<and> assigns power \<noteq> assigns knowledge \<and> assigns power \<noteq> assigns will"
  using assms by auto

lemma diffusion_by_an_end_can_be_exemplified_without_the_end_being_a_distinct_productive_agent:
  fixes endGood agent effect :: "'kind"
    and moves produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "moves endGood agent"
    "produces agent effect"
    "endGood \<noteq> agent"
  shows "(\<exists> p. moves endGood p \<and> produces p effect \<and> endGood \<noteq> p) \<and> \<not> (\<forall> p. moves endGood p \<longrightarrow> produces p effect \<longrightarrow> endGood = p)"
  using goodness_can_move_an_agent_to_communicate_a_good_without_being_that_agent[where end_good=endGood and agent=agent and effect=effect and moves=moves and produces=produces, OF assms] by blast

lemma created_fecundity_in_a_chain_of_words_would_transfer_to_god_only_if_greater_fecundity_preserves_that_chain:
  fixes first second :: "'kind"
    and image :: "'kind \<Rightarrow> 'kind"
    and humanNext divineNext :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "humanNext first second"
    "first \<noteq> second"
    "\<forall> x y. humanNext x y \<longrightarrow> divineNext (image x) (image y)"
    "\<forall> x y. image x = image y \<longrightarrow> x = y"
  shows "\<exists> x y. divineNext x y \<and> x \<noteq> y"
  using assms by metis

lemma the_two_proceeding_persons_bound_the_number_of_processions_given_one_origin_for_each_personal_terminus:
  fixes son spirit :: "'person"
    and word love :: "'kind"
    and terminus :: "'kind \<Rightarrow> 'person"
    and procession :: "'kind \<Rightarrow> bool"
  assumes "procession word \<and> procession love"
    "terminus word = son \<and> terminus love = spirit"
    "son \<noteq> spirit"
    "\<forall> p. procession p \<longrightarrow> terminus p = son \<or> terminus p = spirit"
    "\<forall> p q. procession p \<longrightarrow> procession q \<longrightarrow> terminus p = terminus q \<longrightarrow> p = q"
  shows "word \<noteq> love \<and> (\<forall> p. procession p \<longrightarrow> p = word \<or> p = love)"
  proof -
  have w: "procession word" and l: "procession love" and s: "terminus word = son" and t: "terminus love = spirit" using assms(1,2) by auto
  have d: "procession word \<and> procession love \<and> word \<noteq> love" by (rule two_distinct_processions_from_distinct_termini[where son=son and spirit=spirit and verbal=word and loving=love and terminus=terminus and procession=procession, OF w l s t assms(3)])
  have ex: "\<forall> p. procession p \<longrightarrow> p = word \<or> p = love" using assms(4,5) w l s t by metis
  show ?thesis using d ex by blast
qed

lemma sensation_requires_exterior_reception_and_therefore_cannot_add_a_third_divine_immanent_operation:
  fixes word love :: "'kind"
    and procession knows wills senses receives :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. procession p \<longrightarrow> knows p \<or> wills p \<or> senses p"
    "\<forall> p. senses p \<longrightarrow> receives p"
    "\<forall> p. procession p \<longrightarrow> \<not> receives p"
    "\<forall> p. knows p \<longrightarrow> p = word"
    "\<forall> p. wills p \<longrightarrow> p = love"
    "word \<noteq> love"
    "procession word \<and> procession love"
  shows "(procession word \<and> procession love \<and> word \<noteq> love) \<and> (\<forall> p. procession p \<longrightarrow> p = word \<or> p = love)"
  proof -
  have bi: "\<forall> p. procession p \<longrightarrow> knows p \<or> wills p" using assms(1-3) by blast
  have h: "word \<noteq> love \<and> (\<forall> p. procession p \<longrightarrow> p = word \<or> p = love)" by (rule only_word_and_love_as_immanent_origins[where word=word and love=love and procession=procession and intellectual=knows and voluntary=wills, OF bi assms(4-6)])
  show ?thesis using h assms(7) by blast
qed

lemma a_created_terminus_falls_within_active_power_without_becoming_an_immanent_personal_origin:
  fixes work :: "'kind"
    and withinPower produced created immanent :: "'kind \<Rightarrow> bool"
  assumes "withinPower work \<and> produced work"
    "\<forall> p. produced p \<longrightarrow> created p"
    "\<forall> p. immanent p \<longrightarrow> \<not> created p"
  shows "(withinPower work \<and> created work) \<and> \<not> immanent work \<and> \<not> (\<forall> p. withinPower p \<longrightarrow> immanent p)"
  using assms by auto

lemma goodness_as_object_of_an_act_does_not_add_another_kind_of_act_to_knowing_and_loving:
  fixes knowledge love goodness :: "'kind"
    and directed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and operation :: "'kind \<Rightarrow> bool"
  assumes "operation knowledge \<and> operation love"
    "directed knowledge goodness \<and> directed love goodness"
    "\<not> operation goodness"
  shows "(\<exists> a. operation a \<and> directed a goodness) \<and> \<not> (\<forall> a g. operation a \<longrightarrow> directed a g \<longrightarrow> operation g)"
  using assms by auto

lemma two_distinct_objects_of_one_perfect_act_supply_no_new_word_or_love_by_their_multiplicity:
  fixes x y goodness :: "'kind"
    and reasonFor actFor expression :: "'kind \<Rightarrow> 'kind"
  assumes "reasonFor x = goodness \<and> reasonFor y = goodness"
    "\<forall> p. actFor p = actFor (reasonFor p)"
    "x \<noteq> y"
  shows "x \<noteq> y \<and> expression (actFor x) = expression (actFor y) \<and> \<not> (\<forall> p q. expression (actFor p) = expression (actFor q) \<longrightarrow> p = q)"
  using two_willed_objects_can_terminate_one_volition_when_the_same_goodness_is_their_formal_reason[where x=x and y=y and goodness=goodness and reasonFor=reasonFor and actFor=actFor, OF assms] by metis

end
