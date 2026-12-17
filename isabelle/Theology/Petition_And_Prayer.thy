theory Petition_And_Prayer
  imports Religion_And_Devotion
begin

lemma a_petition_orders_an_act_without_commanding_the_recipient:
  fixes petition ordersAnAct exerciseOfReason imposesNecessity :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "petition prayer"
    "\<forall> a. petition a \<longrightarrow> ordersAnAct a"
    "\<forall> a. ordersAnAct a \<longrightarrow> exerciseOfReason a"
    "\<not> imposesNecessity prayer"
  shows "exerciseOfReason prayer \<and> \<not> imposesNecessity prayer"
  using assms by blast

lemma a_stable_providential_order_can_include_petition_among_its_causes:
  fixes arranges :: "'d \<Rightarrow> 'c \<Rightarrow> 'g \<Rightarrow> bool"
    and occurs :: "'c \<Rightarrow> bool"
    and obtained :: "'g \<Rightarrow> bool"
    and before after :: "'d"
    and request :: "'c"
    and gift :: "'g"
  assumes "arranges before request gift"
    "before = after"
    "occurs request"
    "\<forall> d c g. arranges d c g \<longrightarrow> occurs c \<longrightarrow> obtained g"
  shows "arranges after request gift \<and> obtained gift"
  using assms by metis

lemma acknowledgment_of_dependence_in_prayer_renders_honor:
  fixes acknowledgesSource rendersHonor belongsToReligion :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "acknowledgesSource prayer"
    "\<forall> a. acknowledgesSource a \<longrightarrow> rendersHonor a"
    "\<forall> a. rendersHonor a \<longrightarrow> belongsToReligion a"
  shows "belongsToReligion prayer"
  using assms by blast

lemma an_intercessor_can_be_invoked_without_being_the_giver_of_grace:
  fixes intercedes grantsGrace :: "'p \<Rightarrow> bool"
    and saint god :: "'p"
  assumes "intercedes saint"
    "saint \<noteq> god"
    "\<forall> p. grantsGrace p \<longrightarrow> p = god"
  shows "\<exists> p. intercedes p \<and> \<not> grantsGrace p"
  using assms by blast

lemma goods_securely_ordered_to_beatitude_can_be_asked_for_absolutely:
  fixes constitutiveOrMeritorious admitsMisuse fitForAbsolutePetition :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "constitutiveOrMeritorious good"
    "\<forall> g. constitutiveOrMeritorious g \<longrightarrow> \<not> admitsMisuse g"
    "\<forall> g. (\<not> admitsMisuse g) \<longrightarrow> fitForAbsolutePetition g"
  shows "fitForAbsolutePetition good"
  using assms by blast

lemma temporal_support_can_be_petitioned_as_a_means:
  fixes supportsVirtue lawfullyDesiredAsMeans mayAskAsMeans :: "'g \<Rightarrow> bool"
    and sustenance :: "'g"
  assumes "supportsVirtue sustenance"
    "\<forall> g. supportsVirtue g \<longrightarrow> lawfullyDesiredAsMeans g"
    "\<forall> g. lawfullyDesiredAsMeans g \<longrightarrow> mayAskAsMeans g"
  shows "mayAskAsMeans sustenance"
  using assms by blast

lemma charity_extends_the_scope_of_petition_to_ones_neighbors:
  fixes neighbor willsGoodFor mayPrayFor :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. neighbor p \<longrightarrow> willsGoodFor p"
    "\<forall> p. willsGoodFor p \<longrightarrow> mayPrayFor p"
  shows "\<forall> p. neighbor p \<longrightarrow> mayPrayFor p"
  using assms by blast

lemma common_intercession_includes_an_enemy_who_is_a_neighbor:
  fixes neighbor enemy includedInCommonPrayer :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "neighbor person"
    "enemy person"
    "\<forall> p. neighbor p \<longrightarrow> includedInCommonPrayer p"
  shows "enemy person \<and> includedInCommonPrayer person"
  using assms by (rule common_benefits_must_reach_an_enemy_when_the_general_rule_applies)

datatype lords_petition = Holy_Name | Coming_Kingdom | Divine_Will | Daily_Bread |
  Forgiven_Debt | Resist_Temptation | Delivered_From_Evil

definition petitions_in_order :: "lords_petition list" where
  "petitions_in_order = [Holy_Name, Coming_Kingdom, Divine_Will, Daily_Bread,
    Forgiven_Debt, Resist_Temptation, Delivered_From_Evil]"

datatype petition_aim = End_Desired | Direct_Aid | Remove_Obstacle

fun aim_of_petition :: "lords_petition \<Rightarrow> petition_aim" where
  "aim_of_petition Holy_Name = End_Desired"
| "aim_of_petition Coming_Kingdom = End_Desired"
| "aim_of_petition Divine_Will = Direct_Aid"
| "aim_of_petition Daily_Bread = Direct_Aid"
| "aim_of_petition _ = Remove_Obstacle"

lemma the_seven_petitions_order_the_end_before_means_and_the_removal_of_obstacles:
  "map aim_of_petition petitions_in_order = [End_Desired, End_Desired, Direct_Aid, Direct_Aid,
    Remove_Obstacle, Remove_Obstacle, Remove_Obstacle]"
  by (simp add: petitions_in_order_def)

lemma proper_petition_requires_reason_and_a_superior:
  fixes prays rational hasSuperior :: "'p \<Rightarrow> bool"
    and divinePerson animal :: "'p"
  assumes "\<forall> p. prays p \<longrightarrow> rational p \<and> hasSuperior p"
    "\<not> hasSuperior divinePerson"
    "\<not> rational animal"
  shows "\<not> prays divinePerson \<and> \<not> prays animal"
  using assms by blast

lemma perfected_charity_can_ground_intercession_for_the_living:
  fixes perfectlyLoves :: "'p \<Rightarrow> bool"
    and canBenefit :: "'p \<Rightarrow> bool"
    and willsGoodFor intercedesFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and saint pilgrim :: "'p"
  assumes "perfectlyLoves saint"
    "canBenefit pilgrim"
    "\<forall> p q. perfectlyLoves p \<longrightarrow> canBenefit q \<longrightarrow> willsGoodFor p q"
    "\<forall> p q. willsGoodFor p q \<longrightarrow> canBenefit q \<longrightarrow> intercedesFor p q"
  shows "intercedesFor saint pilgrim"
  using assms by blast

lemma common_prayer_calls_for_an_outward_voice_because_the_people_share_it:
  fixes inPeoplesName mustBeMadeKnown requiresVoice :: "'a \<Rightarrow> bool"
    and commonPrayer :: "'a"
  assumes "inPeoplesName commonPrayer"
    "\<forall> a. inPeoplesName a \<longrightarrow> mustBeMadeKnown a"
    "\<forall> a. mustBeMadeKnown a \<longrightarrow> requiresVoice a"
  shows "requiresVoice commonPrayer"
  using assms by blast

lemma initial_intention_and_actual_attention_ground_different_effects:
  fixes initialCharitableIntention meritorious attentive presentRefreshment :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "initialCharitableIntention prayer"
    "\<forall> a. initialCharitableIntention a \<longrightarrow> meritorious a"
    "\<forall> a. presentRefreshment a \<longrightarrow> attentive a"
    "\<not> attentive prayer"
  shows "meritorious prayer \<and> \<not> presentRefreshment prayer"
  using assms by blast

lemma continuing_charitable_desire_is_compatible_with_intervals_between_prayers:
  fixes desireContinues actuallyPrays otherwiseOccupied :: "'t \<Rightarrow> bool"
    and moment :: "'t"
  assumes "\<forall> t. desireContinues t"
    "otherwiseOccupied moment"
    "\<forall> t. otherwiseOccupied t \<longrightarrow> \<not> actuallyPrays t"
  shows "\<exists> t. desireContinues t \<and> \<not> actuallyPrays t"
  using assms by blast

lemma charity_and_divine_generosity_account_for_different_effects_of_prayer:
  fixes charityInAct meritorious givenByGrace obtainsRequest :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "charityInAct prayer"
    "\<forall> a. charityInAct a \<longrightarrow> meritorious a"
    "givenByGrace prayer"
    "\<forall> a. givenByGrace a \<longrightarrow> obtainsRequest a"
  shows "meritorious prayer \<and> obtainsRequest prayer"
  using assms by blast

lemma a_sinner_can_be_heard_through_mercy_without_a_claim_of_merit:
  fixes forSelf necessaryToSalvation pious persevering heardByMercy meritsAnswer :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "forSelf request"
    "necessaryToSalvation request"
    "pious request"
    "persevering request"
    "\<forall> a. forSelf a \<longrightarrow> necessaryToSalvation a \<longrightarrow> pious a \<longrightarrow> persevering a \<longrightarrow> heardByMercy a"
    "\<not> meritsAnswer request"
  shows "\<not> (\<forall> a. heardByMercy a \<longrightarrow> meritsAnswer a)"
  using assms by blast

lemma thanksgiving_and_obsecration_appeal_to_different_grounds:
  fixes appealsToHoliness recallsPastGifts suppliesGround :: "'a \<Rightarrow> bool"
    and appeal thanks :: "'a"
  assumes "appealsToHoliness appeal"
    "recallsPastGifts thanks"
    "\<forall> a. appealsToHoliness a \<longrightarrow> suppliesGround a"
    "\<forall> a. recallsPastGifts a \<longrightarrow> suppliesGround a"
  shows "suppliesGround appeal \<and> suppliesGround thanks"
  using assms by blast

end
