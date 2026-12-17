theory The_Positive_Gifts_Of_Baptism_And_Their_Possession_In_Infancy
  imports The_Scope_Of_Remission_And_The_Time_Of_Bodily_Restoration
begin

lemma restricting_the_sign_to_the_washing_away_of_a_stain_would_exclude_positive_gifts_only_if_every_effect_must_be_so_signified:
  fixes grace :: "'g"
    and effect signified :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. effect g \<longrightarrow> signified g"
    "\<not> signified grace"
  shows "\<not> effect grace"
  using assms by blast

lemma water_signifies_the_splendor_of_grace_through_its_clarity_in_addition_to_cleansing_and_cooling:
  fixes cleansing release grace :: "'g"
    and washing cooling clarity signifies :: "'g \<Rightarrow> bool"
  assumes "washing cleansing \<and> cooling release"
    "\<forall> g. washing g \<longrightarrow> signifies g"
    "\<forall> g. cooling g \<longrightarrow> signifies g"
    "cleansing \<noteq> release"
    "clarity grace"
    "\<forall> g. clarity g \<longrightarrow> signifies g"
  shows "(signifies cleansing \<and> signifies release \<and> cleansing \<noteq> release) \<and> signifies grace"
proof
  show "signifies cleansing \<and> signifies release \<and> cleansing \<noteq> release" by (rule the_same_water_can_signify_cleansing_and_relief_by_distinct_properties[where cleansing=cleansing and relief=release and byWashing=washing and byCooling=cooling and signified=signifies, OF assms(1-4)])
  show "signifies grace" using assms(5,6) by blast
qed

lemma the_prior_grace_of_cornelius_rules_out_only_an_account_that_one_first_has_grace_at_the_outward_rite:
  fixes cornelius :: "'p"
    and baptizedLater hadGraceEarlier :: "'p \<Rightarrow> bool"
  assumes "baptizedLater cornelius \<and> hadGraceEarlier cornelius"
  shows "\<not> (\<forall> p. baptizedLater p \<longrightarrow> \<not> hadGraceEarlier p)"
  using assms by blast

lemma a_greater_measure_after_reception_is_compatible_with_prior_possession_by_faith_and_desire:
  fixes early later :: "'t"
    and measure :: "'t \<Rightarrow> 'd"
    and hasGift :: "'t \<Rightarrow> bool"
    and greater :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "hasGift early"
    "greater (measure later) (measure early)"
    "\<forall> d. \<not> greater d d"
  shows "hasGift early \<and> measure early \<noteq> measure later"
  using assms by metis

lemma difficulty_with_good_action_would_exclude_infused_virtue_if_every_virtue_guaranteed_unimpeded_exercise:
  fixes person :: "'p"
    and habit unhindered :: "'p \<Rightarrow> bool"
  assumes "\<not> unhindered person"
    "\<forall> p. habit p \<longrightarrow> unhindered p"
  shows "\<not> habit person"
  using assms by blast

lemma an_unmastered_inclination_is_distinguished_from_the_existence_of_an_impediment_to_easy_action:
  fixes person :: "'p"
    and virtue inclination difficulty dominated :: "'p \<Rightarrow> bool"
  assumes "virtue person \<and> inclination person \<and> \<not> dominated person"
    "\<forall> p. inclination p \<longrightarrow> difficulty p"
  shows "(virtue person \<and> difficulty person \<and> \<not> dominated person) \<and> \<not> (\<forall> p. difficulty p \<longrightarrow> \<not> virtue p)"
  using assms by blast

lemma the_gloss_on_titus_reads_the_abundant_gift_as_positive_virtue_as_well_as_remission:
  fixes person :: "'p"
    and member grace virtue :: "'p \<Rightarrow> bool"
  assumes "member person"
    "\<forall> p. member p \<longrightarrow> grace p \<and> virtue p"
  shows "grace person \<and> virtue person"
  by (rule membership_in_the_head_communicates_grace_and_virtues[where recipient=person and memberOfChrist=member and receivesGrace=grace and receivesVirtues=virtue, OF assms(1,2)])

lemma prior_incorporation_through_faith_excludes_a_later_incorporation_only_if_the_mode_is_the_same:
  fixes believer :: "'p"
    and priorUnion firstUnionAtRite :: "'p \<Rightarrow> bool"
  assumes "priorUnion believer"
    "\<forall> p. firstUnionAtRite p \<longrightarrow> \<not> priorUnion p"
  shows "\<not> firstUnionAtRite believer"
  using assms by blast

lemma a_visible_sign_of_incorporation_can_be_added_to_the_adults_prior_inward_union_by_faith:
  fixes before after :: "'t"
    and inward purpose visible :: "'t \<Rightarrow> bool"
  assumes "inward before"
    "\<forall> t. inward t \<longrightarrow> purpose t"
    "\<not> visible before \<and> visible after"
  shows "(purpose before \<and> \<not> visible before) \<and> visible after \<and> before \<noteq> after"
  using assms by metis

lemma the_time_of_catechesis_excludes_a_later_illumination_only_if_instruction_exhausts_the_senses_of_illumination:
  fixes atBaptism :: "'e"
    and firstCatechesis illumination :: "'e \<Rightarrow> bool"
  assumes "\<not> firstCatechesis atBaptism"
    "\<forall> e. illumination e \<longrightarrow> firstCatechesis e"
  shows "\<not> illumination atBaptism"
  using assms by blast

lemma external_teaching_and_gods_preparation_of_the_learner_have_different_agents_and_can_reach_the_same_learner:
  fixes teacher god :: "'a"
    and learner :: "'p"
    and teaches prepares :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "teaches teacher learner"
    "prepares god learner"
    "\<not> prepares teacher learner"
  shows "(teaches teacher learner \<and> prepares god learner) \<and> teacher \<noteq> god"
  using assms by metis

lemma a_recipient_of_regeneration_is_not_thereby_the_agent_who_begets_that_same_spiritual_birth:
  fixes recipient :: "'p"
    and regenerated begetsOwnRebirth :: "'p \<Rightarrow> bool"
  assumes "regenerated recipient"
    "\<forall> p. regenerated p \<longrightarrow> \<not> begetsOwnRebirth p"
  shows "\<not> begetsOwnRebirth recipient"
  using assms by blast

lemma the_fruitfulness_of_good_works_has_a_different_object_from_pauls_begetting_others_through_the_gospel:
  fixes person :: "'p"
    and works begetsOthers fruitfulInWorks :: "'p \<Rightarrow> bool"
  assumes "works person \<and> \<not> begetsOthers person"
    "\<forall> p. works p \<longrightarrow> fruitfulInWorks p"
  shows "fruitfulInWorks person \<and> \<not> (\<forall> p. fruitfulInWorks p \<longrightarrow> begetsOthers p)"
  using assms by blast

lemma the_three_authorities_on_membership_illumination_and_fruitfulness_are_connected_by_the_influx_from_the_head:
  fixes person :: "'p"
    and joined illumined disposed :: "'p \<Rightarrow> bool"
  assumes "joined person"
    "\<forall> p. joined p \<longrightarrow> illumined p \<and> disposed p"
  shows "joined person \<and> illumined person \<and> disposed person"
proof
  show "joined person" by (rule assms(1))
  show "illumined person \<and> disposed person" by (rule participation_in_the_head_has_an_intellectual_and_an_operative_fruit[where member=person and joinedToHead=joined and illumined=illumined and disposedToWork=disposed, OF assms(1,2)])
qed

lemma identifying_faith_and_charity_with_their_present_voluntary_acts_would_exclude_them_in_infancy:
  fixes child :: "'p"
    and gift faith act :: "'p \<Rightarrow> bool"
  assumes "\<not> act child"
    "\<forall> p. gift p \<longrightarrow> faith p"
    "\<forall> p. faith p \<longrightarrow> act p"
  shows "\<not> gift child"
  using assms by blast

lemma the_power_of_will_can_be_the_subject_of_a_gift_before_the_child_can_exercise_it:
  fixes child :: "'p"
    and gift mature exercises :: "'p \<Rightarrow> bool"
  assumes "gift child"
    "\<not> mature child"
    "\<forall> p. exercises p \<longrightarrow> mature p"
  shows "gift child \<and> \<not> (\<forall> p. gift p \<longrightarrow> exercises p)"
  by (rule possession_of_a_gift_in_infancy_can_precede_its_free_exercise[where child=child and gift=gift and mature=mature and exercises=exercises, OF assms(1-3)])

lemma the_augustinian_rule_about_personal_cooperation_would_exclude_the_infant_if_its_domain_were_unrestricted:
  fixes child :: "'p"
    and cooperates justified :: "'p \<Rightarrow> bool"
  assumes "\<not> cooperates child"
    "\<forall> p. justified p \<longrightarrow> cooperates p"
  shows "\<not> justified child"
  using assms by blast

lemma an_infants_physical_resistance_without_understanding_does_not_satisfy_the_condition_for_imputable_refusal:
  fixes child :: "'p"
    and resists understands refuses :: "'p \<Rightarrow> bool"
  assumes "resists child"
    "\<not> understands child"
    "\<forall> p. refuses p \<longrightarrow> understands p"
  shows "resists child \<and> \<not> refuses child"
  using assms by blast

lemma requiring_each_justified_person_to_exercise_pauls_act_of_belief_personally_would_rule_out_the_child:
  fixes child :: "'p"
    and acts justified :: "'p \<Rightarrow> bool"
  assumes "\<not> acts child"
    "\<forall> p. justified p \<longrightarrow> acts p"
  shows "\<not> justified child"
  using assms by blast

lemma the_churchs_profession_can_ground_the_childs_sacramental_designation_while_the_child_is_unable_to_profess:
  fixes child :: "'p"
    and sign calledFaithful personallyBelieves :: "'p \<Rightarrow> bool"
  assumes "sign child"
    "\<not> personallyBelieves child"
    "\<forall> p. sign p \<longrightarrow> calledFaithful p"
  shows "calledFaithful child \<and> \<not> (\<forall> p. calledFaithful p \<longrightarrow> personallyBelieves p)"
  by (rule a_child_can_be_called_faithful_through_the_churchs_profession_without_a_present_personal_act[where child=child and signOfFaith=sign and calledFaithful=calledFaithful and actualBelief=personallyBelieves, OF assms(1-3)])

lemma an_offerer_seeking_bodily_health_would_block_the_childs_spiritual_fruit_if_the_offerers_aim_were_always_necessary:
  fixes child :: "'p"
    and presenterAimsAtGrace receivesGrace :: "'p \<Rightarrow> bool"
  assumes "\<not> presenterAimsAtGrace child"
    "\<forall> p. receivesGrace p \<longrightarrow> presenterAimsAtGrace p"
  shows "\<not> receivesGrace child"
  using assms by blast

lemma the_presenters_misdirected_aim_is_not_imputed_to_the_child_who_did_not_consent_to_it:
  fixes child :: "'p"
    and presenterSeeksHealth consents imputable :: "'p \<Rightarrow> bool"
  assumes "presenterSeeksHealth child"
    "\<not> consents child"
    "\<forall> p. imputable p \<longrightarrow> consents p"
  shows "presenterSeeksHealth child \<and> \<not> imputable child"
  using assms by blast

lemma augustines_inclusion_of_infants_in_pauls_newness_of_life_carries_the_positive_conditions_of_that_life:
  fixes child :: "'p"
    and diesToOld newLife grace virtue :: "'p \<Rightarrow> bool"
  assumes "diesToOld child"
    "\<forall> p. diesToOld p \<longrightarrow> newLife p"
    "\<forall> p. newLife p \<longrightarrow> grace p \<and> virtue p"
  shows "newLife child \<and> grace child \<and> virtue child"
  using assms by blast

lemma postponing_all_grace_to_adulthood_would_exclude_the_promised_end_of_a_baptized_child_who_dies_before_maturity:
  fixes child :: "'p"
    and mature grace attainsLife :: "'p \<Rightarrow> bool"
  assumes "\<not> mature child"
    "attainsLife child"
    "\<forall> p. attainsLife p \<longrightarrow> grace p"
  shows "grace child \<and> \<not> (\<forall> p. grace p \<longrightarrow> mature p)"
  using assms by blast

end
