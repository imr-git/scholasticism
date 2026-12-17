theory Aquinas_TheGiftTheGiverAndTheCapacityToReceive
  imports Aquinas_TheAblativeOfLoveAndTheTreeInFlower Lombard_Eternal_Gift_Arguments Lombard_Presence_And_Foresight_Arguments
begin

lemma self_giving_excludes_a_distinct_giver_only_in_the_particular_act_of_giving_oneself:
  fixes father spirit :: "'person"
    and gift :: "'kind"
    and canGive :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and givenPerson :: "'kind \<Rightarrow> 'person"
  assumes "canGive father gift"
    "\<forall> g. canGive father g \<longrightarrow> canGive spirit g"
    "givenPerson gift = spirit"
  shows "(\<exists> g. canGive spirit g \<and> givenPerson g = spirit) \<and> \<not> (\<forall> p g. canGive p g \<longrightarrow> givenPerson g \<noteq> p)"
  using excluding_the_spirit_from_the_power_to_give_the_personal_gift_would_break_equality_of_power[where father=father and spirit=spirit and personalGift=gift and canGive=canGive and givenPerson=givenPerson, OF assms] by blast

lemma the_nature_communicated_in_the_sons_birth_is_a_gift_in_a_sense_that_does_not_select_a_person:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and gift :: "'kind \<Rightarrow> bool"
  assumes "nature father = nature son"
    "gift (nature son)"
    "father \<noteq> son"
  shows "(gift (nature father) \<and> gift (nature son)) \<and> \<not> (\<forall> p. gift (nature p) \<longrightarrow> p = son)"
  using assms by metis

lemma requiring_every_gift_to_be_subordinate_to_its_donor_would_exclude_any_divine_person_from_being_given:
  fixes father spirit :: "'person"
    and givenBy subordinate :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x y. givenBy x y \<longrightarrow> subordinate x y"
    "\<not> subordinate spirit father"
  shows "\<not> givenBy spirit father"
  using assms by blast

lemma requiring_an_actual_recipient_at_every_instant_would_exclude_gift_from_the_eternal_titles:
  fixes prior :: "'kind"
    and titled :: "'kind \<Rightarrow> bool"
    and receives :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> t. titled t \<longrightarrow> (\<exists> p. receives t p)"
    "\<forall> p. \<not> receives prior p"
  shows "\<not> titled prior \<and> \<not> (\<forall> t. titled t)"
  using assms by blast

lemma the_genitive_in_gift_of_the_spirit_can_name_the_person_given_and_excludes_a_created_effects_only_reading:
  fixes named spirit :: "'kind"
    and given effect :: "'kind \<Rightarrow> bool"
  assumes "named = spirit"
    "given named"
    "\<not> effect spirit"
  shows "(given spirit \<and> \<not> effect spirit) \<and> \<not> (\<forall> x. given x \<longrightarrow> effect x)"
  using the_personal_gift_excludes_a_created_effects_only_account[where spirit=spirit and given=given and createdEffect=effect] assms by metis

lemma granting_the_use_of_a_gift_changes_what_the_recipient_has_without_making_the_recipient_its_origin:
  fixes donor receiver gift :: "'person"
    and origin enjoyedBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "origin gift donor"
    "enjoyedBy gift receiver"
    "\<not> origin gift receiver"
  shows "(origin gift donor \<and> enjoyedBy gift receiver) \<and> \<not> (\<forall> x y. enjoyedBy x y \<longrightarrow> origin x y)"
  using assms by blast

lemma being_moved_by_a_divine_person_is_insufficient_for_possessing_him_by_free_enjoyment:
  fixes irrational :: "'kind"
    and moved hasPerson canEnjoy rational :: "'kind \<Rightarrow> bool"
  assumes "moved irrational"
    "\<not> rational irrational"
    "\<forall> x. hasPerson x \<longrightarrow> canEnjoy x"
    "\<forall> x. canEnjoy x \<longrightarrow> rational x"
  shows "(\<forall> x. hasPerson x \<longrightarrow> rational x) \<and> \<not> (\<forall> x. moved x \<longrightarrow> hasPerson x)"
  using assms by blast

lemma the_rational_capacity_for_knowing_and_loving_does_not_entail_an_actual_explicit_act_at_reception:
  fixes adult infant :: "'person"
    and present has loves knows capable :: "'person \<Rightarrow> bool"
  assumes "present adult"
    "\<not> loves adult"
    "\<forall> p. has p \<longrightarrow> loves p"
    "has infant"
    "\<not> knows infant"
    "\<forall> p. has p \<longrightarrow> capable p"
  shows "(capable infant \<and> \<not> knows infant) \<and> (\<exists> p. present p \<and> \<not> has p) \<and> \<not> (\<forall> p. has p \<longrightarrow> knows p)"
  using a_sanctified_infant_can_receive_the_gift_before_explicit_knowledge[where adult=adult and infant=infant and present=present and possesses=has and lovesGod=loves and knowsGod=knows, OF assms(1-5)] assms by blast

lemma reception_can_require_a_gift_from_another_even_when_the_recipient_uses_the_gift_freely:
  fixes receiver :: "'person"
    and possesses unaided fromAnother free :: "'person \<Rightarrow> bool"
  assumes "possesses receiver \<and> free receiver"
    "\<forall> p. possesses p \<longrightarrow> unaided p \<or> fromAnother p"
    "\<not> unaided receiver"
  shows "(fromAnother receiver \<and> free receiver) \<and> \<not> (\<forall> p. free p \<longrightarrow> unaided p)"
  using assms by blast

lemma one_can_be_ones_own_by_identity_while_ones_being_still_has_an_origin_in_another:
  fixes source spirit :: "'person"
    and own originated :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. own p p"
    "originated spirit source"
    "\<not> originated spirit spirit"
  shows "(own spirit spirit \<and> originated spirit source) \<and> \<not> (\<forall> p q. own p q \<longrightarrow> originated p q)"
  using assms by blast

lemma a_created_possession_and_a_person_called_anothers_by_origin_can_differ_in_nature_in_only_one_case:
  fixes father spirit work :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and fromSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromSource spirit father"
    "nature spirit = nature father"
    "nature work \<noteq> nature father"
  shows "(spirit \<noteq> work \<and> fromSource spirit father) \<and> \<not> (\<forall> x y. fromSource x y \<longrightarrow> nature x \<noteq> nature y)"
  using assms by metis

lemma the_fathers_giving_the_common_essence_in_birth_does_not_make_its_nature_a_second_divine_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and received :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "received son (nature father)"
    "nature father = nature son"
    "\<not> received father (nature father)"
  shows "received son (nature son) \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> received q (nature p) \<longrightarrow> received p (nature p))"
  using assms by metis

lemma origin_from_the_giver_and_free_enjoyment_by_the_recipient_do_not_imply_servitude:
  fixes giver spirit receiver :: "'person"
    and fromSource enjoys subjectTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromSource spirit giver"
    "enjoys receiver spirit"
    "\<not> subjectTo spirit giver \<and> \<not> subjectTo spirit receiver"
  shows "\<not> (\<forall> x y. fromSource x y \<longrightarrow> subjectTo x y) \<and> \<not> (\<forall> x y. enjoys x y \<longrightarrow> subjectTo y x)"
  using assms by blast

lemma an_eternal_fitness_to_be_given_can_precede_every_temporal_act_of_reception:
  fixes prior :: "'kind"
    and proceeds gift :: "'kind \<Rightarrow> bool"
    and given existsAt :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> t. proceeds t"
    "\<forall> t. proceeds t \<longrightarrow> gift t"
    "\<forall> p. \<not> existsAt prior p"
    "\<forall> t p. given t p \<longrightarrow> existsAt t p"
  shows "(\<forall> t. gift t) \<and> \<not> (\<forall> t. gift t \<longrightarrow> (\<exists> p. given t p))"
  using eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature[where early=prior and proceeds=proceeds and gift=gift and given=given and existsAt=existsAt, OF assms] by blast

end
