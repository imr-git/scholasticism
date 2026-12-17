theory Prior_Love_Opened_Access_And_The_Glory_Of_The_Body
  imports From_The_Common_Cause_To_The_Individual_Recipient
begin

lemma love_at_both_dates_would_exclude_reconciliation_if_reconciliation_required_a_prior_absence_of_love:
  fixes before after :: "'t"
    and loved :: "'t \<Rightarrow> bool"
    and reconciledAt :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "\<forall> t. loved t"
    "\<forall> a b. reconciledAt a b \<longrightarrow> \<not> loved a"
  shows "\<not> reconciledAt before after"
  using assms by blast

lemma love_for_what_is_created_and_disapproval_of_fault_can_be_predicated_under_distinct_respects:
  fixes nature fault :: "'r"
    and loved rejected :: "'r \<Rightarrow> bool"
  assumes "loved nature"
    "rejected fault"
    "\<forall> r. rejected r \<longrightarrow> \<not> loved r"
  shows "(loved nature \<and> rejected fault) \<and> nature \<noteq> fault"
  using assms by metis

lemma the_love_which_explains_the_gift_cannot_itself_have_begun_only_with_that_gift:
  fixes prior :: "'t"
    and loves :: "'t \<Rightarrow> bool"
    and newOnlyAfter :: "bool"
  assumes "loves prior"
    "newOnlyAfter \<longrightarrow> \<not> loves prior"
  shows "\<not> newOnlyAfter"
  using assms by blast

lemma a_change_from_enmity_to_peace_can_follow_the_removal_of_offense_while_divine_love_continues:
  fixes before after :: "'t"
    and loved sinful hostile reconciled :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. loved t"
    "sinful before"
    "\<forall> t. sinful t \<longrightarrow> hostile t"
    "reconciled after"
    "\<forall> t. reconciled t \<longrightarrow> \<not> hostile t"
  shows "((loved before \<and> hostile before) \<and> (loved after \<and> \<not> hostile after)) \<and> before \<noteq> after"
proof -
  have phases: "(loved before \<and> hostile before) \<and> (loved after \<and> \<not> hostile after)" by (rule reconciliation_can_end_human_enmity_while_divine_love_precedes_and_survives_it[where before=before and after=after and loved=loved and sinful=sinful and hostile=hostile and reconciled=reconciled, OF assms(1-5)])
  then show ?thesis by auto
qed

lemma the_wrong_of_external_agents_explains_offense_under_its_own_description:
  fixes actor :: "'p"
    and doesWrong offends :: "'p \<Rightarrow> bool"
  assumes "doesWrong actor"
    "\<forall> p. doesWrong p \<longrightarrow> offends p"
  shows "(\<exists> p. offends p) \<and> \<not> (\<forall> p. \<not> offends p)"
  using assms by blast

lemma a_greater_charity_in_the_sufferer_can_ground_reconciliation_despite_the_wrong_of_the_other_agents:
  fixes charity offense :: "'g"
    and greater :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and answers :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "greater charity offense"
    "\<forall> a b. greater a b \<longrightarrow> \<not> greater b a"
    "\<forall> a b. greater a b \<longrightarrow> answers a b"
  shows "answers charity offense \<and> \<not> greater offense charity"
  using assms by blast

lemma romans_five_identifies_the_means_and_the_recipient_of_reconciliation:
  fixes death passion :: "'e"
    and people god :: "'p"
    and reconcilesTo :: "'e \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "reconcilesTo death people god"
    "death = passion"
  shows "\<exists> e. e = passion \<and> reconcilesTo e people god"
  using assms by blast

lemma a_promised_reward_would_entail_prior_entry_only_if_merit_always_gave_immediate_possession:
  fixes patriarch :: "'p"
    and just merits entered :: "'p \<Rightarrow> bool"
  assumes "just patriarch"
    "\<forall> p. just p \<longrightarrow> merits p"
    "\<forall> p. merits p \<longrightarrow> entered p"
  shows "entered patriarch"
  using assms by blast

lemma a_just_person_can_have_a_title_through_faith_while_a_common_barrier_still_prevents_entry:
  fixes patriarch :: "'p"
    and faithful merits personallyClear commonBar enters :: "'p \<Rightarrow> bool"
  assumes "faithful patriarch"
    "\<forall> p. faithful p \<longrightarrow> merits p \<and> personallyClear p"
    "commonBar patriarch"
    "\<forall> p. enters p \<longrightarrow> \<not> commonBar p"
  shows "(merits patriarch \<and> personallyClear patriarch) \<and> \<not> enters patriarch"
  using assms by blast

lemma a_prior_instance_of_entry_into_the_same_heaven_would_defeat_its_first_opening_at_the_passion:
  fixes elijah :: "'p"
    and enteredEarlier :: "'p \<Rightarrow> bool"
    and firstAtPassion :: "bool"
  assumes "enteredEarlier elijah"
    "firstAtPassion \<longrightarrow> (\<forall> p. \<not> enteredEarlier p)"
  shows "\<not> firstAtPassion"
  using assms by blast

lemma an_ascent_to_the_aerial_heaven_does_not_entail_entry_into_the_abode_of_the_blessed:
  fixes aerial empyrean :: "'l"
    and destination :: "'l"
    and abode :: "'l \<Rightarrow> bool"
  assumes "destination = aerial"
    "aerial \<noteq> empyrean"
    "\<forall> l. abode l \<longrightarrow> l = empyrean"
  shows "destination \<noteq> empyrean \<and> \<not> abode destination"
  using assms by metis

lemma dating_the_opening_shown_at_baptism_earlier_would_settle_the_question_only_if_both_openings_were_identical:
  fixes jordan passion :: "'e"
    and date :: "'e \<Rightarrow> 't"
  assumes "date jordan \<noteq> date passion"
  shows "jordan \<noteq> passion"
  using assms by metis

lemma the_open_heavens_at_the_jordan_can_signify_an_access_whose_efficacy_is_referred_to_the_passion:
  fixes jordan passion :: "'e"
    and openHeaven heavenlyPower signifiesAccess :: "'e \<Rightarrow> bool"
    and efficacyFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "openHeaven jordan"
    "\<forall> e. openHeaven e \<longrightarrow> heavenlyPower e"
    "\<forall> e. openHeaven e \<longrightarrow> signifiesAccess e"
    "efficacyFrom jordan passion"
  shows "(heavenlyPower jordan \<and> signifiesAccess jordan) \<and> efficacyFrom jordan passion"
proof -
  have jordan_sign: "heavenlyPower jordan \<and> signifiesAccess jordan" by (rule the_opening_of_heaven_can_signify_access_for_those_baptized[where sign=jordan and openHeaven=openHeaven and signifiesHeavenlyPower=heavenlyPower and signifiesAccess=signifiesAccess, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma making_all_work_of_opening_an_exclusive_action_of_the_ascension_would_exclude_the_passion:
  fixes ascension passion :: "'e"
    and opens :: "'e \<Rightarrow> bool"
  assumes "opens ascension"
    "ascension \<noteq> passion"
    "\<forall> a b. opens a \<longrightarrow> opens b \<longrightarrow> a = b"
  shows "\<not> opens passion"
  using assms by blast

lemma removing_the_obstacle_and_leading_into_possession_can_be_assigned_to_distinct_events:
  fixes passion ascension :: "'e"
    and removesBarrier leadsIn contributes :: "'e \<Rightarrow> bool"
  assumes "removesBarrier passion"
    "leadsIn ascension"
    "\<forall> e. removesBarrier e \<longrightarrow> contributes e"
    "\<forall> e. leadsIn e \<longrightarrow> contributes e"
    "passion \<noteq> ascension"
  shows "(contributes passion \<and> contributes ascension) \<and> \<not> (\<forall> a b. contributes a \<longrightarrow> contributes b \<longrightarrow> a = b)"
  using assms by blast

lemma the_holy_place_in_hebrews_is_given_a_heavenly_referent_in_the_argument_about_access:
  fixes holyPlaces heaven :: "'l"
    and mayConfidentlyEnter :: "'l \<Rightarrow> bool"
  assumes "mayConfidentlyEnter holyPlaces"
    "holyPlaces = heaven"
  shows "mayConfidentlyEnter heaven"
  using assms by metis

lemma the_death_of_the_high_priest_marks_the_change_in_eligibility_to_return_in_numbers:
  fixes earlier later :: "'t"
    and dead permittedHome :: "'t \<Rightarrow> bool"
  assumes "\<not> dead earlier"
    "dead later"
    "\<forall> t. permittedHome t \<longrightarrow> dead t"
    "\<forall> t. dead t \<longrightarrow> permittedHome t"
  shows "(\<not> permittedHome earlier \<and> permittedHome later) \<and> earlier \<noteq> later"
  using assms by metis

lemma an_analogy_with_unmerited_knowledge_requires_equating_the_ground_of_every_kind_of_exaltation:
  fixes knowledge exaltation :: "'g"
    and fromUnion merited :: "'g \<Rightarrow> bool"
  assumes "fromUnion knowledge"
    "fromUnion knowledge \<longrightarrow> fromUnion exaltation"
    "\<forall> g. fromUnion g \<longrightarrow> \<not> merited g"
  shows "\<not> merited exaltation"
  using assms by blast

lemma what_is_already_the_principle_of_merit_can_be_distinguished_from_a_perfection_of_its_bodily_instrument:
  fixes soulGood bodyGood :: "'g"
    and prerequisite acquiredByAct :: "'g \<Rightarrow> bool"
  assumes "prerequisite soulGood"
    "\<forall> g. prerequisite g \<longrightarrow> \<not> acquiredByAct g"
    "acquiredByAct bodyGood"
  shows "\<not> acquiredByAct soulGood \<and> soulGood \<noteq> bodyGood"
  using assms by metis

lemma the_same_intensity_of_charity_would_imply_identical_merit_if_intensity_were_the_only_measure:
  fixes first later :: "'t"
    and charity ground :: "'t \<Rightarrow> nat"
  assumes "charity first = charity later"
    "\<forall> a b. charity a = charity b \<longrightarrow> ground a = ground b"
  shows "ground first = ground later"
  using assms by blast

lemma the_later_bodily_recompense_can_give_a_further_ground_for_exaltation_at_constant_charity:
  fixes first passion :: "'t"
    and glory :: "'g"
    and acts charity :: "'t \<Rightarrow> nat"
    and grounds :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
    and bodilyRecompense :: "'t \<Rightarrow> bool"
  assumes "acts first < acts passion"
    "charity first = charity passion"
    "grounds first glory"
    "grounds passion glory"
    "bodilyRecompense passion"
  shows "(\<exists> a b. a \<noteq> b \<and> grounds a glory \<and> grounds b glory) \<and> bodilyRecompense passion"
proof -
  have pair: "(\<exists> a b. a \<noteq> b \<and> grounds a glory \<and> grounds b glory) \<and> \<not> (\<forall> a b. acts a < acts b \<longrightarrow> charity a < charity b)" by (rule one_reward_can_have_distinct_meritorious_grounds_without_an_increase_in_the_charity_of_the_agent[where first=first and passion=passion and immortality=glory and acts=acts and charity=charity and grounds=grounds, OF assms(1-4)])
  with assms(5) show ?thesis by blast
qed

lemma assuming_an_immediate_overflow_would_place_the_bodys_glory_at_the_earlier_date_of_the_souls_glory:
  fixes conception :: "'t"
    and soulGlory bodyGlory :: "'t \<Rightarrow> bool"
  assumes "soulGlory conception"
    "\<forall> t. soulGlory t \<longrightarrow> bodyGlory t"
  shows "bodyGlory conception"
  using assms by blast

lemma a_dispensation_as_to_the_time_of_bodily_glory_allows_the_soul_to_have_been_glorious_earlier:
  fixes early later :: "'t"
    and soulGlory bodyGlory passible :: "'t \<Rightarrow> bool"
  assumes "soulGlory early"
    "passible early"
    "\<forall> t. bodyGlory t \<longrightarrow> \<not> passible t"
    "bodyGlory later"
  shows "(soulGlory early \<and> \<not> bodyGlory early) \<and> bodyGlory later \<and> \<not> (\<forall> t. soulGlory t \<longrightarrow> bodyGlory t)"
  using assms by blast

lemma pauls_therefore_connects_the_exaltation_to_the_preceding_obedience:
  fixes obedience preceding exaltation :: "'e"
    and grounds :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "grounds preceding exaltation"
    "preceding = obedience"
  shows "grounds obedience exaltation"
  using assms by metis

end
