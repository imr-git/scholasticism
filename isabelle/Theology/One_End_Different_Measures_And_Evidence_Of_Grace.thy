theory One_End_Different_Measures_And_Evidence_Of_Grace
  imports The_Principal_Giver_And_The_Preparation_Of_The_Recipient
begin

lemma equal_care_for_small_and_great_implies_equal_gifts_only_if_care_and_its_effects_are_measured_in_the_same_way:
  fixes small great :: "'p"
    and care measure :: "'p \<Rightarrow> 'm"
  assumes "care small = care great"
    "\<forall> p q. care p = care q \<longrightarrow> measure p = measure q"
  shows "measure small = measure great"
  using assms by blast

lemma a_single_act_of_providence_may_assign_unequal_measures_to_two_recipients:
  fixes small great :: "'p"
    and source :: "'p \<Rightarrow> 'a"
    and measure :: "'p \<Rightarrow> 'm"
  assumes "source small = source great"
    "measure small \<noteq> measure great"
  shows "(source small = source great \<and> measure small \<noteq> measure great) \<and> \<not> (\<forall> p q. source p = source q \<longrightarrow> measure p = measure q)"
  using assms by blast

lemma the_impossibility_of_an_end_greater_than_god_sets_no_direct_bound_on_different_recipients_degrees_of_participation:
  fixes gift :: "'g"
    and hasHighestEnd admitsDegrees :: "'g \<Rightarrow> bool"
  assumes "hasHighestEnd gift"
    "\<forall> g. hasHighestEnd g \<longrightarrow> \<not> admitsDegrees g"
  shows "\<not> admitsDegrees gift"
  using assms by blast

lemma a_common_supreme_object_is_compatible_with_a_difference_in_the_subjects_measure_of_participation:
  fixes a b :: "'p"
    and endOf :: "'p \<Rightarrow> 'g"
    and measure :: "'p \<Rightarrow> 'd"
  assumes "endOf a = endOf b"
    "measure a \<noteq> measure b"
  shows "(endOf a = endOf b \<and> measure a \<noteq> measure b) \<and> \<not> (\<forall> x y. endOf x = endOf y \<longrightarrow> measure x = measure y)"
proof -
  note d = a_common_end_permits_diverse_measures_of_grace[where endOf=endOf and measure=measure and a=a and b=b, OF assms]
  from d assms show ?thesis by blast
qed

lemma calling_grace_the_life_of_the_soul_would_exclude_degrees_if_every_use_of_life_were_substantial:
  fixes graceLife :: "'l"
    and substantial gradable :: "'l \<Rightarrow> bool"
  assumes "substantial graceLife"
    "\<forall> x. substantial x \<longrightarrow> \<not> gradable x"
  shows "\<not> gradable graceLife"
  using assms by blast

lemma substantial_natural_life_and_accidentally_participated_life_do_not_share_the_same_rule_for_increase:
  fixes natural graced :: "'l"
    and substantial accidental gradable :: "'l \<Rightarrow> bool"
  assumes "substantial natural \<and> accidental graced"
    "\<forall> x. substantial x \<longrightarrow> \<not> gradable x"
    "\<forall> x. accidental x \<longrightarrow> gradable x"
  shows "(\<not> gradable natural \<and> gradable graced) \<and> natural \<noteq> graced"
  using assms by metis

lemma a_gift_measured_out_to_each_recipient_in_ephesians_establishes_inequality_when_the_measures_themselves_vary:
  fixes a b :: "'p"
    and apportioned received :: "'p \<Rightarrow> 'm"
  assumes "apportioned a \<noteq> apportioned b"
    "\<forall> p. received p = apportioned p"
  shows "received a \<noteq> received b"
  using assms by metis

lemma differing_preparations_can_explain_differing_receptions_proximately_without_displacing_the_giver_as_the_source_of_preparation:
  fixes a b :: "'p"
    and preparation measure :: "'p \<Rightarrow> 'm"
    and preparedByGod contributes :: "'p \<Rightarrow> bool"
  assumes "preparation a \<noteq> preparation b"
    "\<forall> p q. preparation p \<noteq> preparation q \<longrightarrow> measure p \<noteq> measure q"
    "\<forall> p. preparedByGod p"
    "contributes a \<and> contributes b"
  shows "(measure a \<noteq> measure b \<and> preparedByGod a \<and> preparedByGod b) \<and> (contributes a \<and> contributes b)"
  using assms by blast

lemma the_knowledge_in_the_leonine_first_objection_belongs_to_the_person_who_has_the_grace:
  fixes person :: "'p"
    and grace :: "'f"
    and present knowsCertainly :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "present person grace"
    "\<forall> p f. present p f \<longrightarrow> knowsCertainly p f"
  shows "knowsCertainly person grace"
  using assms by blast

lemma the_will_is_experienced_through_willing_and_life_through_vital_operations_without_direct_inspection_of_every_intrinsic_principle:
  fixes disciple :: "'p"
    and act :: "'a"
    and will :: "'f"
    and perceives :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and manifests :: "'a \<Rightarrow> 'f \<Rightarrow> bool"
    and experiences :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "perceives disciple act"
    "manifests act will"
    "\<forall> p a f. perceives p a \<longrightarrow> manifests a f \<longrightarrow> experiences p f"
  shows "experiences disciple will \<and> (\<exists> a. perceives disciple a \<and> manifests a will)"
  using assms by blast

lemma knowing_one_has_received_scientific_knowledge_transfers_to_grace_only_if_all_divine_gifts_are_equal_in_self_disclosure:
  fixes knowledge grace :: "'g"
    and given known :: "'g \<Rightarrow> bool"
  assumes "given knowledge \<and> known knowledge"
    "given grace"
    "\<forall> g h. given g \<longrightarrow> known g \<longrightarrow> given h \<longrightarrow> known h"
  shows "known grace"
  using assms by blast

lemma certainty_belonging_to_science_and_faith_as_intellectual_perfections_does_not_follow_merely_from_grace_being_a_gift:
  fixes science charity :: "'g"
    and intellectual appetitive selfCertain :: "'g \<Rightarrow> bool"
  assumes "intellectual science"
    "appetitive charity"
    "\<forall> g. intellectual g \<longrightarrow> selfCertain g"
    "\<not> selfCertain charity"
  shows "(selfCertain science \<and> appetitive charity) \<and> \<not> (\<forall> g. appetitive g \<longrightarrow> selfCertain g)"
  using assms by blast

lemma the_analogy_of_light_and_dark_transfers_knowledge_of_sin_to_grace_only_on_a_common_scale_of_visibility:
  fixes fault grace :: "'g"
    and moreLuminous :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and known :: "'g \<Rightarrow> bool"
  assumes "known fault"
    "moreLuminous grace fault"
    "\<forall> g h. moreLuminous g h \<longrightarrow> known h \<longrightarrow> known g"
  shows "known grace"
  using assms by blast

lemma a_familiar_changeable_object_and_inaccessible_divine_light_supply_different_principles_of_self_knowledge:
  fixes finiteGood divineEnd :: "'o"
    and accessible knowsFromObject :: "'o \<Rightarrow> bool"
  assumes "accessible finiteGood"
    "\<not> accessible divineEnd"
    "\<forall> a. knowsFromObject a \<longrightarrow> accessible a"
  shows "(accessible finiteGood \<and> \<not> knowsFromObject divineEnd) \<and> finiteGood \<noteq> divineEnd"
  using assms by metis

lemma knowing_by_the_spirit_what_has_been_given_establishes_self_knowledge_of_grace_under_an_unrestricted_reading_of_what_is_given:
  fixes disciple :: "'p"
    and grace :: "'g"
    and given knowsGift :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "given disciple grace"
    "\<forall> p g. given p g \<longrightarrow> knowsGift p g"
  shows "knowsGift disciple grace"
  using assms by blast

lemma the_certitude_of_faith_about_promised_glory_and_a_particular_revelation_about_a_person_have_different_objects:
  fixes disciple :: "'p"
    and promisedGlory privileged knowsPromise knowsOwnState :: "'p \<Rightarrow> bool"
  assumes "promisedGlory disciple \<or> privileged disciple"
    "\<forall> p. promisedGlory p \<longrightarrow> knowsPromise p"
    "\<forall> p. privileged p \<longrightarrow> knowsOwnState p"
  shows "knowsPromise disciple \<or> knowsOwnState disciple"
  using assms by blast

lemma reading_now_i_know_as_i_made_you_know_would_give_abraham_knowledge_of_his_grace_if_knowledge_of_chaste_fear_transfers_to_its_precondition:
  fixes abraham :: "'p"
    and knowsFear knowsGrace :: "'p \<Rightarrow> bool"
  assumes "knowsFear abraham"
    "\<forall> p. knowsFear p \<longrightarrow> knowsGrace p"
  shows "knowsGrace abraham"
  using assms by blast

lemma abrahams_act_can_be_experiential_evidence_of_fear_while_revelation_is_a_second_way_to_read_the_disclosure:
  fixes abraham :: "'p"
    and acts reverenceRevealed experiences knowsByRevelation :: "'p \<Rightarrow> bool"
  assumes "acts abraham \<or> reverenceRevealed abraham"
    "\<forall> p. acts p \<longrightarrow> experiences p"
    "\<forall> p. reverenceRevealed p \<longrightarrow> knowsByRevelation p"
  shows "experiences abraham \<or> knowsByRevelation abraham"
  using assms by blast

lemma ecclesiastess_language_about_hate_and_love_blocks_a_natural_certainty_of_grace_if_such_certainty_would_decide_worthiness:
  fixes disciple :: "'p"
    and knowsOfLove ordinaryCertainty :: "'p \<Rightarrow> bool"
  assumes "\<not> knowsOfLove disciple"
    "\<forall> p. ordinaryCertainty p \<longrightarrow> knowsOfLove p"
  shows "\<not> ordinaryCertainty disciple"
  using assms by blast

lemma a_good_conscience_provides_experiential_evidence_while_certainty_by_revelation_and_ordinary_demonstration_have_different_conditions:
  fixes believer favored :: "'p"
    and signs knowsPrinciple ordinary revelation assured :: "'p \<Rightarrow> bool"
  assumes "signs believer"
    "\<not> knowsPrinciple believer"
    "\<forall> p. ordinary p \<longrightarrow> knowsPrinciple p"
    "revelation favored"
    "\<forall> p. revelation p \<longrightarrow> assured p"
  shows "(signs believer \<and> \<not> ordinary believer) \<and> assured favored \<and> \<not> (\<forall> p. signs p \<longrightarrow> ordinary p)"
proof -
  note ordinary = ordinary_signs_of_grace_are_not_infallible_self_knowledge[where sign=signs and knowsPrinciple=knowsPrinciple and ordinaryCertainty=ordinary and a=believer, OF assms(1-3)]
  from ordinary assms(1,4,5) show ?thesis by blast
qed

end
