theory Elishas_Bones_The_Publicans_Prayer_And_What_A_Sign_Confirms_Disputed
  imports Signs_And_Witness Lombard_Indwelling_Charity_Arguments The_Teaching_Word_The_Mother_In_Proverbs_And_The_Scope_Of_An_Office_Disputed
begin

lemma an_effect_associated_with_elishas_bones_need_not_be_an_act_of_a_living_instruments_own_power:
  fixes throughInstrument hasOwnPower divineAct :: "'e \<Rightarrow> bool"
    and bones :: "'e"
  assumes "throughInstrument bones \<and> divineAct bones"
    "\<not> hasOwnPower bones"
  shows "divineAct bones \<and> \<not> (\<forall> e. throughInstrument e \<longrightarrow> hasOwnPower e)"
  using assms by blast

lemma an_apparent_wonder_and_a_real_effect_with_a_natural_cause_are_distinct_ways_to_fall_short_of_a_miracle:
  fixes seems occurs natural miraculous :: "'e \<Rightarrow> bool"
    and illusion naturalWonder :: "'e"
  assumes "seems illusion \<and> \<not> occurs illusion"
    "occurs naturalWonder \<and> natural naturalWonder"
    "\<forall> e. miraculous e \<longrightarrow> occurs e \<and> \<not> natural e"
  shows "illusion \<noteq> naturalWonder \<and> \<not> miraculous illusion \<and> \<not> miraculous naturalWonder"
  using assms by metis

lemma one_event_can_be_named_from_the_power_producing_it_and_from_its_purpose_as_testimony:
  fixes exceeds namedPower :: "'e \<Rightarrow> bool"
    and showsTruth namedSign :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and event :: "'e"
    and truth :: "'p"
  assumes "exceeds event"
    "showsTruth event truth"
    "\<forall> e. exceeds e \<longrightarrow> namedPower e"
    "\<forall> e p. showsTruth e p \<longrightarrow> namedSign e p"
  shows "namedPower event \<and> namedSign event truth"
  using assms by blast

lemma a_healing_can_have_a_bodily_benefit_besides_the_common_function_of_bearing_witness:
  fixes miracle healing bodilyGood confirms :: "'e \<Rightarrow> bool"
    and healingCase otherSign :: "'e"
  assumes "healing healingCase \<and> miracle healingCase"
    "\<forall> e. healing e \<longrightarrow> bodilyGood e"
    "\<forall> e. miracle e \<longrightarrow> confirms e"
    "miracle otherSign \<and> \<not> bodilyGood otherSign"
  shows "(bodilyGood healingCase \<and> confirms healingCase) \<and> (confirms otherSign \<and> \<not> healing otherSign)"
  using assms by blast

lemma the_faith_confirmed_by_a_sign_and_the_further_operation_that_confirms_it_have_distinct_roles:
  fixes confirms :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and held :: "'p \<Rightarrow> bool"
    and observed :: "'e \<Rightarrow> bool"
    and sign :: "'e"
    and doctrine :: "'p"
  assumes "observed sign"
    "confirms sign doctrine"
    "held doctrine"
  shows "\<exists> e p. observed e \<and> confirms e p \<and> held p"
  using assms by blast

lemma the_pauline_listing_of_healings_and_powers_can_be_read_as_a_general_gift_and_a_distinct_special_benefit:
  fixes miracle healing bodilyGood confirms :: "'e \<Rightarrow> bool"
    and healingCase otherSign :: "'e"
  assumes "healing healingCase \<and> miracle healingCase"
    "\<forall> e. healing e \<longrightarrow> bodilyGood e"
    "\<forall> e. miracle e \<longrightarrow> confirms e"
    "miracle otherSign \<and> \<not> bodilyGood otherSign"
  shows "(bodilyGood healingCase \<and> confirms healingCase) \<and> (confirms otherSign \<and> \<not> healing otherSign)"
  by (rule a_healing_can_have_a_bodily_benefit_besides_the_common_function_of_bearing_witness[where miracle=miracle and healing=healing and bodilyGood=bodilyGood and confirms=confirms and healingCase=healingCase and otherSign=otherSign, OF assms])

lemma the_instrument_associated_with_a_sign_does_not_thereby_possess_divine_omnipotence:
  fixes throughInstrument hasOwnPower divineAct :: "'e \<Rightarrow> bool"
    and bones :: "'e"
  assumes "throughInstrument bones \<and> divineAct bones"
    "\<not> hasOwnPower bones"
  shows "divineAct bones \<and> \<not> (\<forall> e. throughInstrument e \<longrightarrow> hasOwnPower e)"
  by (rule an_effect_associated_with_elishas_bones_need_not_be_an_act_of_a_living_instruments_own_power[where throughInstrument=throughInstrument and hasOwnPower=hasOwnPower and divineAct=divineAct and bones=bones, OF assms])

lemma augustines_deceptive_signs_can_involve_either_a_misleading_appearance_or_a_real_occurrence_used_to_mislead:
  fixes seems occurs natural miraculous :: "'e \<Rightarrow> bool"
    and illusion naturalWonder :: "'e"
  assumes "seems illusion \<and> \<not> occurs illusion"
    "occurs naturalWonder \<and> natural naturalWonder"
    "\<forall> e. miraculous e \<longrightarrow> occurs e \<and> \<not> natural e"
  shows "illusion \<noteq> naturalWonder \<and> \<not> miraculous illusion \<and> \<not> miraculous naturalWonder"
  by (rule an_apparent_wonder_and_a_real_effect_with_a_natural_cause_are_distinct_ways_to_fall_short_of_a_miracle[where seems=seems and occurs=occurs and natural=natural and miraculous=miraculous and illusion=illusion and naturalWonder=naturalWonder, OF assms])

lemma virtue_and_sign_name_the_same_event_by_an_effect_and_an_end:
  fixes exceeds namedPower :: "'e \<Rightarrow> bool"
    and showsTruth namedSign :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and event :: "'e"
    and truth :: "'p"
  assumes "exceeds event"
    "showsTruth event truth"
    "\<forall> e. exceeds e \<longrightarrow> namedPower e"
    "\<forall> e p. showsTruth e p \<longrightarrow> namedSign e p"
  shows "namedPower event \<and> namedSign event truth"
  by (rule one_event_can_be_named_from_the_power_producing_it_and_from_its_purpose_as_testimony[where exceeds=exceeds and namedPower=namedPower and showsTruth=showsTruth and namedSign=namedSign and event=event and truth=truth, OF assms])

lemma pauls_special_mention_of_healings_tracks_an_additional_good_of_the_recipient:
  fixes miracle healing bodilyGood confirms :: "'e \<Rightarrow> bool"
    and healingCase otherSign :: "'e"
  assumes "healing healingCase \<and> miracle healingCase"
    "\<forall> e. healing e \<longrightarrow> bodilyGood e"
    "\<forall> e. miracle e \<longrightarrow> confirms e"
    "miracle otherSign \<and> \<not> bodilyGood otherSign"
  shows "(bodilyGood healingCase \<and> confirms healingCase) \<and> (confirms otherSign \<and> \<not> healing otherSign)"
  by (rule a_healing_can_have_a_bodily_benefit_besides_the_common_function_of_bearing_witness[where miracle=miracle and healing=healing and bodilyGood=bodilyGood and confirms=confirms and healingCase=healingCase and otherSign=otherSign, OF assms])

lemma a_sign_can_confirm_faith_while_faith_relies_on_the_same_divine_power_from_which_the_sign_proceeds:
  fixes confirms :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and held :: "'p \<Rightarrow> bool"
    and observed :: "'e \<Rightarrow> bool"
    and sign :: "'e"
    and doctrine :: "'p"
  assumes "observed sign"
    "confirms sign doctrine"
    "held doctrine"
  shows "\<exists> e p. observed e \<and> confirms e p \<and> held p"
  by (rule the_faith_confirmed_by_a_sign_and_the_further_operation_that_confirms_it_have_distinct_roles[where confirms=confirms and held=held and observed=observed and sign=sign and doctrine=doctrine, OF assms])

lemma the_publican_in_luke_excludes_a_universal_refusal_to_hear_every_petition_of_a_sinner:
  fixes sinner heard :: "'p \<Rightarrow> bool"
    and publican :: "'p"
  assumes "sinner publican"
    "heard publican"
  shows "\<not> (\<forall> p. sinner p \<longrightarrow> \<not> heard p)"
  by (rule the_publicans_prayer_is_the_counterinstance_augustine_offers_to_a_universal_refusal_to_hear_sinners[where sinner=sinner and heardInMercy=heard and publican=publican, OF assms])

lemma what_fails_to_give_its_holder_the_life_of_charity_can_still_be_used_as_an_instrument:
  fixes hasFaith charity personallyUnited instrumental :: "'p \<Rightarrow> bool"
    and preacher :: "'p"
  assumes "hasFaith preacher"
    "\<not> charity preacher"
    "\<forall> p. personallyUnited p \<longrightarrow> charity p"
    "instrumental preacher"
  shows "(hasFaith preacher \<and> \<not> personallyUnited preacher) \<and> instrumental preacher"
proof
 show "hasFaith preacher \<and> \<not> personallyUnited preacher"
  by (rule a_gift_without_charity_lacks_the_specified_unitive_effect[where p=preacher and otherGifts=hasFaith and charity=charity and united=personallyUnited, OF assms(1-3)])
 show "instrumental preacher" by (rule assms(4))
qed

lemma the_truth_of_a_testimony_depends_on_which_proposition_the_sign_attests:
  fixes confirms :: "'e \<Rightarrow> bool"
    and through attestsLife :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and event :: "'e"
    and preacher :: "'p"
  assumes "confirms event"
    "through event preacher"
    "\<not> attestsLife event preacher"
  shows "\<not> (\<forall> e p. confirms e \<longrightarrow> through e p \<longrightarrow> attestsLife e p)"
  by (rule a_sign_confirming_a_doctrine_need_not_attest_the_sanctity_of_the_speaker[where confirmsTruth=confirms and throughPerson=through and attestsHoliness=attestsLife and sign=event and speaker=preacher, OF assms])

lemma a_saint_without_an_outward_sign_does_not_establish_that_none_can_be_given_through_a_sinner:
  fixes livesJustly sign :: "'p \<Rightarrow> bool"
    and saint minister :: "'p"
  assumes "livesJustly saint \<and> \<not> sign saint"
    "sign minister \<and> \<not> livesJustly minister"
  shows "\<not> (\<forall> p. livesJustly p \<longrightarrow> sign p) \<and> \<not> (\<forall> p. sign p \<longrightarrow> livesJustly p)"
  using assms by blast

lemma augustines_distinction_of_charity_from_the_other_gifts_limits_what_a_mountain_moving_sign_shows_about_its_minister:
  fixes preacher :: "'p"
    and signGift charity united :: "'p \<Rightarrow> bool"
    and confirms :: "'e \<Rightarrow> bool"
    and through holyTestimony :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and event :: "'e"
  assumes "signGift preacher"
    "\<not> charity preacher"
    "\<forall> p. united p \<longrightarrow> charity p"
    "confirms event"
    "through event preacher"
    "\<not> holyTestimony event preacher"
  shows "(signGift preacher \<and> \<not> united preacher) \<and> \<not> (\<forall> e p. confirms e \<longrightarrow> through e p \<longrightarrow> holyTestimony e p)"
proof
 show "signGift preacher \<and> \<not> united preacher"
  by (rule a_gift_without_charity_lacks_the_specified_unitive_effect[where p=preacher and otherGifts=signGift and charity=charity and united=united, OF assms(1-3)])
 show "\<not>(\<forall>e p. confirms e \<longrightarrow> through e p \<longrightarrow> holyTestimony e p)"
  by (rule the_truth_of_a_testimony_depends_on_which_proposition_the_sign_attests[where confirms=confirms and through=through and attestsLife=holyTestimony and event=event and preacher=preacher, OF assms(4-6)])
qed

lemma augustines_reading_of_the_blind_mans_words_leaves_room_for_mercy_to_the_publican:
  fixes sinner heard :: "'p \<Rightarrow> bool"
    and publican :: "'p"
  assumes "sinner publican"
    "heard publican"
  shows "\<not> (\<forall> p. sinner p \<longrightarrow> \<not> heard p)"
  by (rule the_publican_in_luke_excludes_a_universal_refusal_to_hear_every_petition_of_a_sinner[where sinner=sinner and heard=heard and publican=publican, OF assms])

lemma the_living_principal_agent_can_use_an_instrument_that_does_not_itself_have_the_corresponding_life:
  fixes hasFaith charity personallyUnited instrumental :: "'p \<Rightarrow> bool"
    and preacher :: "'p"
  assumes "hasFaith preacher"
    "\<not> charity preacher"
    "\<forall> p. personallyUnited p \<longrightarrow> charity p"
    "instrumental preacher"
  shows "(hasFaith preacher \<and> \<not> personallyUnited preacher) \<and> instrumental preacher"
  by (rule what_fails_to_give_its_holder_the_life_of_charity_can_still_be_used_as_an_instrument[where hasFaith=hasFaith and charity=charity and personallyUnited=personallyUnited and instrumental=instrumental and preacher=preacher, OF assms])

lemma a_sign_can_commend_a_true_doctrine_or_christs_name_without_ratifying_every_claim_or_the_speakers_sanctity:
  fixes confirms :: "'e \<Rightarrow> bool"
    and through attestsLife :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and event :: "'e"
    and preacher :: "'p"
  assumes "confirms event"
    "through event preacher"
    "\<not> attestsLife event preacher"
  shows "\<not> (\<forall> e p. confirms e \<longrightarrow> through e p \<longrightarrow> attestsLife e p)"
  by (rule the_truth_of_a_testimony_depends_on_which_proposition_the_sign_attests[where confirms=confirms and through=through and attestsLife=attestsLife and event=event and preacher=preacher, OF assms])

lemma justice_can_exist_without_a_public_sign_and_a_public_sign_can_have_a_purpose_other_than_certifying_justice:
  fixes livesJustly sign :: "'p \<Rightarrow> bool"
    and saint minister :: "'p"
  assumes "livesJustly saint \<and> \<not> sign saint"
    "sign minister \<and> \<not> livesJustly minister"
  shows "\<not> (\<forall> p. livesJustly p \<longrightarrow> sign p) \<and> \<not> (\<forall> p. sign p \<longrightarrow> livesJustly p)"
  by (rule a_saint_without_an_outward_sign_does_not_establish_that_none_can_be_given_through_a_sinner[where livesJustly=livesJustly and sign=sign and saint=saint and minister=minister, OF assms])

end
