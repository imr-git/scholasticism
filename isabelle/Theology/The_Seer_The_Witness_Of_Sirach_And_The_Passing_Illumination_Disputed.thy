theory The_Seer_The_Witness_Of_Sirach_And_The_Passing_Illumination_Disputed
  imports Nature_Of_Prophecy Lombard_Perseverance_And_Divine_Love_Arguments The_Commandment_Against_Coveting_And_The_Order_Of_The_First_Precepts_Disputed
begin

datatype sirach_witness = Summa_Latin | Nova_Vulgata | Printed_Greek
datatype person_in_sirach = Elisha_Of_Sirach | Joseph_Of_Sirach

fun attributes_posthumous_prophecy where
 "attributes_posthumous_prophecy Printed_Greek Joseph_Of_Sirach = False"
| "attributes_posthumous_prophecy _ _ = True"

lemma the_joseph_witness_in_sirach_varies_by_text_while_the_posthumous_sign_of_elisha_remains_available_to_the_objection:
 "(\<forall>w. attributes_posthumous_prophecy w Elisha_Of_Sirach) \<and> attributes_posthumous_prophecy Summa_Latin Joseph_Of_Sirach \<and> attributes_posthumous_prophecy Nova_Vulgata Joseph_Of_Sirach \<and> \<not> attributes_posthumous_prophecy Printed_Greek Joseph_Of_Sirach"
 by (metis attributes_posthumous_prophecy.simps)

lemma the_speaker_can_communicate_to_hearers_a_truth_that_is_prior_to_its_utterance:
  fixes announces :: "'u \<Rightarrow> 'p \<Rightarrow> bool"
    and disclosed :: "'p \<Rightarrow> bool"
    and speech :: "'u"
    and content :: "'p"
  assumes "announces speech content"
    "\<forall> p. announces speech p \<longrightarrow> disclosed p"
  shows "\<exists> p. announces speech p \<and> disclosed p"
  using assms by blast

lemma calling_a_person_a_prophet_does_not_establish_that_the_speech_attributed_to_him_is_divinely_sourced:
  fixes calledProphet followsOwnVision genuine :: "'p \<Rightarrow> bool"
    and claimant :: "'p"
  assumes "calledProphet claimant"
    "followsOwnVision claimant"
    "\<forall> p. genuine p \<longrightarrow> \<not> followsOwnVision p"
  shows "\<not> (\<forall> p. calledProphet p \<longrightarrow> genuine p)"
  using assms by blast

lemma an_inspiration_that_moves_attention_and_a_revelation_that_makes_a_truth_known_play_distinct_roles:
  fixes prepares completes :: "'s \<Rightarrow> bool"
    and motion reception :: "'s"
  assumes "prepares motion \<and> \<not> completes motion"
    "completes reception"
  shows "motion \<noteq> reception \<and> (\<exists> s. completes s)"
  using assms by metis

lemma the_former_name_seer_in_first_samuel_attaches_a_cognitive_description_to_the_person_called_prophet:
  fixes prophet formerlySeer cognitive :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "prophet person"
    "\<forall> p. prophet p \<longrightarrow> formerlySeer p"
    "\<forall> p. formerlySeer p \<longrightarrow> cognitive p"
  shows "\<exists> p. prophet p \<and> cognitive p"
  using assms by blast

lemma the_body_that_confirms_an_announcement_need_not_itself_be_the_knower_of_its_content:
  fixes confirms :: "'s \<Rightarrow> 'u \<Rightarrow> bool"
    and announces :: "'u \<Rightarrow> 'p \<Rightarrow> bool"
    and disclosed :: "'p \<Rightarrow> bool"
    and cognizes :: "'s \<Rightarrow> bool"
    and sign :: "'s"
    and utterance :: "'u"
    and truth :: "'p"
  assumes "confirms sign utterance"
    "announces utterance truth"
    "\<forall> p. announces utterance p \<longrightarrow> disclosed p"
    "\<not> cognizes sign"
  shows "(\<exists> u. confirms sign u \<and> announces u truth \<and> disclosed truth) \<and> \<not> cognizes sign"
proof
 show "\<exists>u. confirms sign u \<and> announces u truth \<and> disclosed truth"
  by (rule a_confirming_sign_supports_an_announcement_of_something_known[where confirms=confirms and announces=announces and disclosed=disclosed and sign=sign and speech=utterance and truth=truth, OF assms(1-3)])
 show "\<not> cognizes sign" by (rule assms(4))
qed

lemma pauls_description_of_what_a_prophet_says_concerns_the_announcement_of_the_content_received:
  fixes announces :: "'u \<Rightarrow> 'p \<Rightarrow> bool"
    and disclosed :: "'p \<Rightarrow> bool"
    and word :: "'u"
    and truth :: "'p"
  assumes "announces word truth"
    "\<forall> p. announces word p \<longrightarrow> disclosed p"
  shows "\<exists> p. announces word p \<and> disclosed p"
  by (rule the_speaker_can_communicate_to_hearers_a_truth_that_is_prior_to_its_utterance[where announces=announces and disclosed=disclosed and speech=word and content=truth, OF assms])

lemma the_false_prophets_in_jeremiah_and_ezekiel_supply_the_distinction_needed_to_read_hosea:
  fixes calledProphet ownVision genuine :: "'p \<Rightarrow> bool"
    and claimant :: "'p"
  assumes "calledProphet claimant"
    "ownVision claimant"
    "\<forall> p. genuine p \<longrightarrow> \<not> ownVision p"
  shows "\<not> (\<forall> p. calledProphet p \<longrightarrow> genuine p)"
  by (rule calling_a_person_a_prophet_does_not_establish_that_the_speech_attributed_to_him_is_divinely_sourced[where calledProphet=calledProphet and followsOwnVision=ownVision and genuine=genuine and claimant=claimant, OF assms])

lemma ezekiels_being_raised_and_his_hearing_distinguish_the_motion_of_inspiration_from_the_reception_it_enables:
  fixes prepares completes :: "'s \<Rightarrow> bool"
    and raising hearing :: "'s"
  assumes "prepares raising \<and> \<not> completes raising"
    "completes hearing"
  shows "raising \<noteq> hearing \<and> (\<exists> s. completes s)"
  by (rule an_inspiration_that_moves_attention_and_a_revelation_that_makes_a_truth_known_play_distinct_roles[where prepares=prepares and completes=completes and motion=raising and reception=hearing, OF assms])

lemma aristotles_trichotomy_yields_a_habit_only_if_the_prophetic_episode_is_in_its_domain:
  fixes moralPrinciple power passion habit :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "\<forall> a. moralPrinciple a \<longrightarrow> power a \<or> passion a \<or> habit a"
    "\<not> power episode \<and> \<not> passion episode"
  shows "moralPrinciple episode \<longrightarrow> habit episode"
  using assms by blast

lemma the_title_of_a_sleeping_prophet_does_not_settle_the_continued_availability_of_the_light:
  fixes calledProphet illuminated :: "'t \<Rightarrow> bool"
    and waking sleeping :: "'t"
  assumes "calledProphet waking \<and> illuminated waking"
    "calledProphet sleeping \<and> \<not> illuminated sleeping"
  shows "(\<exists> t. calledProphet t \<and> illuminated t) \<and> \<not> (\<forall> t. calledProphet t \<longrightarrow> illuminated t)"
  using assms by blast

lemma placing_prophecy_and_habitual_grace_under_gift_does_not_make_every_gracious_gift_permanent:
  fixes illuminated :: "'t \<Rightarrow> bool"
    and abiding :: "bool"
    and presence absence :: "'t"
  assumes "illuminated presence"
    "\<not> illuminated absence"
    "abiding \<longrightarrow> (\<forall> t. illuminated t)"
  shows "(\<exists> t. illuminated t) \<and> \<not> abiding"
  by (rule intermittent_illumination_fails_the_condition_for_a_standing_habit[where illumined=illuminated and permanent=abiding and first=presence and later=absence, OF assms])

lemma elishas_waiting_for_illumination_denies_availability_of_prophecy_at_every_requested_moment:
  fixes requested available :: "'t \<Rightarrow> bool"
    and atWill :: "bool"
    and inquiry :: "'t"
  assumes "requested inquiry"
    "\<not> available inquiry"
    "atWill \<longrightarrow> (\<forall> t. requested t \<longrightarrow> available t)"
  shows "\<not> atWill \<and> \<not> (\<forall> t. requested t \<longrightarrow> available t)"
  using assms by blast

lemma the_intellect_receives_a_light_in_a_broader_sense_of_passion_than_appetitive_emotion:
  fixes receives appetitive :: "'a \<Rightarrow> bool"
    and illumination :: "'a"
  assumes "receives illumination"
    "\<not> appetitive illumination"
  shows "\<not> (\<forall> a. receives a \<longrightarrow> appetitive a)"
  using assms by blast

lemma an_aptitude_for_a_new_illumination_and_a_prophets_commission_can_remain_after_an_episode:
  fixes appointed apt illuminated titled :: "'t \<Rightarrow> bool"
    and later :: "'t"
  assumes "appointed later"
    "apt later"
    "\<not> illuminated later"
    "\<forall> t. appointed t \<longrightarrow> titled t"
  shows "(titled later \<and> apt later \<and> \<not> illuminated later) \<and> \<not> (\<forall> t. titled t \<longrightarrow> illuminated t)"
  using assms by blast

lemma bede_and_gregorys_case_of_an_intermittent_sign_distinguishes_prophetic_power_from_living_in_charity:
  fixes saul saint :: "'p"
    and prophesies unjust livesInCharity :: "'p \<Rightarrow> bool"
  assumes "prophesies saul"
    "unjust saul"
    "\<forall> p. unjust p \<longrightarrow> \<not> livesInCharity p"
    "livesInCharity saint"
    "\<not> prophesies saint"
  shows "\<not> (\<forall> p. prophesies p \<longrightarrow> livesInCharity p) \<and> \<not> (\<forall> p. livesInCharity p \<longrightarrow> prophesies p)"
proof -
 have cases: "(prophesies saul \<and> \<not> livesInCharity saul) \<and> (livesInCharity saint \<and> \<not> prophesies saint) \<and> \<not> (\<forall>p. prophesies p \<longrightarrow> livesInCharity p) \<and> \<not> (\<forall>p. livesInCharity p \<longrightarrow> prophesies p)"
  by (rule neither_prophetic_power_nor_the_absence_of_an_outward_sign_settles_whether_charity_is_present[where saul=saul and saint=saint and prophesies=prophesies and unjust=unjust and charitablyLives=livesInCharity, OF assms])
 from cases show ?thesis by blast
qed

lemma the_name_of_an_event_in_cassiodoruss_definition_does_not_delimit_all_that_may_be_disclosed:
  fixes present accessible revealed future :: "'p \<Rightarrow> bool"
    and thought :: "'p"
  assumes "present thought"
    "\<forall> p. present p \<longrightarrow> \<not> future p"
    "accessible thought"
    "\<forall> p. accessible p \<longrightarrow> revealed p"
  shows "\<not> (\<forall> p. revealed p \<longrightarrow> future p)"
  by (rule a_hidden_present_truth_can_fall_under_prophetic_disclosure[where present=present and accessibleToDivineLight=accessible and canBeRevealed=revealed and future=future and hidden=thought, OF assms])

lemma pauls_distinction_of_gifts_need_not_exclude_different_modes_of_receiving_the_same_subject_matter:
  fixes understands assents :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and seer believer :: "'p"
    and truth :: "'c"
  assumes "understands seer truth"
    "assents believer truth \<and> \<not> understands believer truth"
  shows "(\<exists> p q c. understands p c \<and> assents q c) \<and> believer \<noteq> seer"
  using assms by metis

lemma different_objects_of_disclosure_do_not_necessarily_have_different_sources_of_illumination:
  fixes kind :: "'c \<Rightarrow> 'k"
    and light :: "'c \<Rightarrow> 'l"
    and past future :: "'c"
    and source :: "'l"
  assumes "kind past \<noteq> kind future"
    "light past = source \<and> light future = source"
  shows "kind past \<noteq> kind future \<and> light past = light future"
  using assms by metis

lemma gregorys_three_scriptural_times_include_a_present_disclosure_of_the_hearers_hidden_thoughts:
  fixes past present future disclosed :: "'c \<Rightarrow> bool"
    and creation heart birth :: "'c"
  assumes "past creation \<and> disclosed creation"
    "present heart \<and> disclosed heart"
    "future birth \<and> disclosed birth"
    "\<forall> c. present c \<longrightarrow> \<not> future c"
  shows "(\<exists> c. past c \<and> disclosed c) \<and> (\<exists> c. future c \<and> disclosed c) \<and> \<not> (\<forall> c. disclosed c \<longrightarrow> future c)"
  using assms by blast

lemma the_most_characteristic_use_of_the_name_prophecy_leaves_other_disclosed_truths_in_view:
  fixes present accessible revealed future :: "'p \<Rightarrow> bool"
    and thought :: "'p"
  assumes "present thought"
    "\<forall> p. present p \<longrightarrow> \<not> future p"
    "accessible thought"
    "\<forall> p. accessible p \<longrightarrow> revealed p"
  shows "\<not> (\<forall> p. revealed p \<longrightarrow> future p)"
  by (rule the_name_of_an_event_in_cassiodoruss_definition_does_not_delimit_all_that_may_be_disclosed[where present=present and accessible=accessible and revealed=revealed and future=future and thought=thought, OF assms])

lemma a_believer_can_assent_to_what_another_knows_by_disclosure_without_sharing_the_others_act_of_knowledge:
  fixes understands assents :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and seer believer :: "'p"
    and truth :: "'c"
  assumes "understands seer truth"
    "assents believer truth \<and> \<not> understands believer truth"
  shows "(\<exists> p q c. understands p c \<and> assents q c) \<and> believer \<noteq> seer"
  by (rule pauls_distinction_of_gifts_need_not_exclude_different_modes_of_receiving_the_same_subject_matter[where understands=understands and assents=assents and seer=seer and believer=believer and truth=truth, OF assms])

lemma a_single_formal_light_can_ground_the_same_kind_of_prophetic_cognition_of_diverse_material_objects:
  fixes material :: "'c \<Rightarrow> 'k"
    and light :: "'c \<Rightarrow> 'l"
    and speciesOf :: "'l \<Rightarrow> 's"
    and past future :: "'c"
    and source :: "'l"
  assumes "material past \<noteq> material future"
    "light past = source \<and> light future = source"
  shows "material past \<noteq> material future \<and> speciesOf (light past) = speciesOf (light future)"
proof -
 have ground: "material past \<noteq> material future \<and> light past = light future"
  by (rule different_objects_of_disclosure_do_not_necessarily_have_different_sources_of_illumination[where kind=material and light=light and past=past and future=future and source=source, OF assms])
 from ground show ?thesis by simp
qed

end
