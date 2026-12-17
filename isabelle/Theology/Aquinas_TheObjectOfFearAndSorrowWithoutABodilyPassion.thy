theory Aquinas_TheObjectOfFearAndSorrowWithoutABodilyPassion
  imports Aquinas_ChoiceBeforeAdhesionAndThePermanenceOfTheAngelicEnd Faith_Blasphemy
begin

lemma joy_in_a_dominion_excludes_every_sorrow_only_if_opposed_affects_cannot_concern_different_objects:
  fixes dominion :: "'kind"
    and joys grieves :: "'kind \<Rightarrow> bool"
  assumes "joys dominion"
    "\<forall> x y. joys x \<longrightarrow> \<not> grieves y"
  shows "(\<exists> x. joys x) \<and> \<not> (\<exists> y. grieves y)"
  using assms by blast

lemma a_universal_denial_of_fear_excludes_grief_only_if_every_present_object_of_grief_is_one_that_would_be_feared_in_prospect:
  fixes grieves fears :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. grieves x \<longrightarrow> fears x"
    "\<forall> x. \<not> fears x"
  shows "\<not> (\<exists> x. grieves x) \<and> \<not> (\<exists> x. fears x)"
  using assms by blast

lemma the_inability_to_act_well_would_exclude_every_grief_at_fault_only_if_every_reason_for_grieving_over_it_were_good:
  fixes overFault goodAct :: "'kind \<Rightarrow> bool"
  assumes "\<forall> a. overFault a \<longrightarrow> goodAct a"
    "\<forall> a. \<not> goodAct a"
  shows "\<not> (\<exists> a. overFault a)"
  using assms by blast

lemma a_proportional_retribution_for_self_glorification_requires_positive_grief_for_the_more_grievous_fault:
  fixes human devil :: "'person"
    and gravity grief :: "'person \<Rightarrow> nat"
  assumes "gravity human < gravity devil"
    "0 < grief human"
    "\<forall> x y. gravity x < gravity y \<longrightarrow> grief x \<le> grief y"
  shows "0 < grief devil \<and> grief human \<le> grief devil"
  using assms by (metis less_le_trans)

lemma a_frustrated_will_can_undergo_rational_sorrow_although_the_absence_of_bodily_organs_excludes_sensory_passion:
  fixes demon :: "'person"
    and saved :: "'kind"
    and wantsLost :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and delivered :: "'kind \<Rightarrow> bool"
    and frustrated sorrow passion embodied :: "'person \<Rightarrow> bool"
  assumes "wantsLost demon saved"
    "delivered saved"
    "\<forall> p f. wantsLost p f \<longrightarrow> delivered f \<longrightarrow> frustrated p"
    "\<forall> p. frustrated p \<longrightarrow> sorrow p"
    "\<forall> p. passion p \<longrightarrow> embodied p"
    "\<not> embodied demon"
  shows "(sorrow demon \<and> \<not> passion demon) \<and> \<not> (\<forall> p. sorrow p \<longrightarrow> passion p)"
  proof -
  have f: "frustrated demon" using assms(1,2,3) by blast
  note h = rational_sorrow_without_sensory_passion[where demon=demon and frustrated=frustrated and rationalSorrow=sorrow and sensoryPassion=passion and embodied=embodied, OF f assms(4,5,6)]
  show ?thesis using h by blast
qed

lemma both_a_present_unwanted_event_and_an_absent_wanted_good_can_supply_the_resistance_characteristic_of_punitive_sorrow:
  fixes event beatitude :: "'kind"
    and actual wants lacksWanted resists :: "'kind \<Rightarrow> bool"
  assumes "actual event \<and> \<not> actual beatitude"
    "\<not> wants event \<and> wants beatitude"
    "\<forall> x. actual x \<longrightarrow> \<not> wants x \<longrightarrow> resists x"
    "\<forall> x. \<not> actual x \<longrightarrow> wants x \<longrightarrow> lacksWanted x"
    "\<forall> x. lacksWanted x \<longrightarrow> resists x"
  shows "(resists event \<and> resists beatitude) \<and> event \<noteq> beatitude"
  using assms by blast

lemma joy_and_sorrow_can_coexist_about_one_thing_when_the_aspects_under_which_it_is_willed_and_resisted_are_distinct:
  fixes event :: "'person"
    and gain loss :: "'kind"
    and welcomes resists joy sorrow :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "welcomes event gain \<and> resists event loss"
    "\<forall> e r. welcomes e r \<longrightarrow> \<not> resists e r"
    "\<forall> e r. welcomes e r \<longrightarrow> joy e r"
    "\<forall> e r. resists e r \<longrightarrow> sorrow e r"
  shows "(joy event gain \<and> sorrow event loss) \<and> gain \<noteq> loss"
  using assms by blast

lemma the_fear_that_restrains_from_sin_and_the_fear_of_future_punishment_have_different_verdicts_for_the_same_spirit:
  fixes divineVerdict reverence :: "'kind"
    and feared restrains :: "'kind \<Rightarrow> bool"
  assumes "feared divineVerdict"
    "feared reverence \<longrightarrow> restrains reverence"
    "\<not> restrains reverence"
  shows "(feared divineVerdict \<and> \<not> feared reverence) \<and> divineVerdict \<noteq> reverence"
  using assms by blast

lemma fearlessness_toward_earthly_assailants_does_not_decide_whether_the_same_spirit_dreads_divine_punishment:
  fixes divineVerdict human :: "'kind"
    and bodily feared :: "'kind \<Rightarrow> bool"
  assumes "bodily human"
    "\<forall> x. bodily x \<longrightarrow> \<not> feared x"
    "feared divineVerdict"
  shows "(\<not> feared human \<and> feared divineVerdict) \<and> \<not> bodily divineVerdict \<and> \<not> (\<forall> x. \<not> feared x)"
  using assms by blast

lemma grief_at_the_loss_of_a_natural_good_can_attest_a_good_nature_in_a_person_whose_will_still_approves_the_fault:
  fixes fallen :: "'person"
    and regrets lovesFault rejectsFault goodNature :: "'person \<Rightarrow> bool"
  assumes "regrets fallen"
    "lovesFault fallen"
    "\<forall> p. lovesFault p \<longrightarrow> \<not> rejectsFault p"
    "\<forall> p. regrets p \<longrightarrow> goodNature p"
  shows "(goodNature fallen \<and> \<not> rejectsFault fallen) \<and> \<not> (\<forall> p. regrets p \<longrightarrow> rejectsFault p)"
  apply (rule conjI)
   using assms(1,2,3,4) apply blast
  apply (rule regret_for_a_penalty_does_not_entail_hatred_of_the_deed[where regretsPenalty=regrets and stillLovesDeed=lovesFault and rejectsDeed=rejectsFault and a=fallen, OF assms(1,2,3)])
  done

end
