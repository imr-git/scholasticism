theory The_Practice_Before_Moses_And_The_Efficacy_Of_Rites_Under_The_Law
  imports Lombard_Oath_Obligation_And_Grace_Arguments The_Profession_Of_Abraham_And_The_Interpretation_Of_Its_Sign Moral_Ceremonial_Obligation Moral_Obligation_Remembrance_And_The_Uses_Of_Ceremonial_Observance
begin

lemma four_premosaic_offerers_supply_instances_of_sacrifice_before_any_mosaic_prescription_of_their_acts:
  fixes cain abel noah abraham :: "'p"
    and earlier offersFruit offersFlock burntOffering sacrifices :: "'p \<Rightarrow> bool"
  assumes "(earlier cain \<and> offersFruit cain) \<and> (earlier abel \<and> offersFlock abel)"
    "earlier noah \<and> burntOffering noah"
    "earlier abraham \<and> burntOffering abraham"
    "\<forall> p. offersFruit p \<or> offersFlock p \<or> burntOffering p \<longrightarrow> sacrifices p"
  shows "(earlier cain \<and> sacrifices cain) \<and> (earlier abel \<and> sacrifices abel) \<and> (earlier noah \<and> sacrifices noah) \<and> (earlier abraham \<and> sacrifices abraham)"
  using assms by blast

lemma gratitude_for_what_the_patriarchs_received_can_explain_their_offering_by_devotion_before_a_positive_law_prescribes_it:
  fixes gift :: "'r"
    and recognizesGiver worship prescribed mosaic :: "'r \<Rightarrow> bool"
  assumes "recognizesGiver gift"
    "\<forall> r. recognizesGiver r \<longrightarrow> worship r"
    "\<not> prescribed gift"
    "\<forall> r. mosaic r \<longrightarrow> prescribed r"
  shows "(recognizesGiver gift \<and> worship gift) \<and> \<not> mosaic gift"
proof -
  have w: "worship gift" using assms(1,2) by blast
  note frame = worship_can_precede_ceremonial_legislation[where worship=worship and prescribedByMoses=prescribed and mosaicPrecept=mosaic and rite=gift, OF w assms(3,4)]
  from frame assms(1) show ?thesis by blast
qed

lemma abrahams_altar_and_jacobs_anointed_stone_witness_the_dedication_of_places_of_worship_before_sinai:
  fixes abraham jacob :: "'r"
    and beforeMoses altar anointed sacred :: "'r \<Rightarrow> bool"
  assumes "beforeMoses abraham \<and> altar abraham"
    "beforeMoses jacob \<and> anointed jacob"
    "\<forall> r. altar r \<or> anointed r \<longrightarrow> sacred r"
  shows "(beforeMoses abraham \<and> sacred abraham) \<and> (beforeMoses jacob \<and> sacred jacob)"
  using assms by blast

lemma setting_apart_a_place_on_grounds_of_reverence_does_not_require_a_statute_selecting_that_site:
  fixes place :: "'b"
    and setApart promotesReverence isSacred statutorilyChosen :: "'b \<Rightarrow> bool"
  assumes "setApart place \<and> promotesReverence place"
    "\<forall> b. setApart b \<longrightarrow> promotesReverence b \<longrightarrow> isSacred b"
    "\<not> statutorilyChosen place"
  shows "(isSacred place \<and> \<not> statutorilyChosen place) \<and> \<not> (\<forall> b. isSacred b \<longrightarrow> statutorilyChosen b)"
  using assms by blast

lemma circumcision_commanded_to_abraham_and_melchizedeks_priesthood_establish_two_kinds_of_ritual_practice_before_moses:
  fixes circumcision melchizedek :: "'r"
    and earlier isSign isPriesthood sacramentalExample :: "'r \<Rightarrow> bool"
  assumes "earlier circumcision \<and> isSign circumcision"
    "earlier melchizedek \<and> isPriesthood melchizedek"
    "\<forall> r. isSign r \<or> isPriesthood r \<longrightarrow> sacramentalExample r"
  shows "(earlier circumcision \<and> sacramentalExample circumcision) \<and> (earlier melchizedek \<and> sacramentalExample melchizedek)"
  using assms by blast

lemma the_sign_given_to_abraham_and_observed_under_moses_refutes_the_inference_from_mosaic_observance_to_mosaic_institution:
  fixes abraham moses :: "'t"
    and lawDelivered signInstituted signObserved :: "'t \<Rightarrow> bool"
  assumes "signInstituted abraham"
    "\<not> lawDelivered abraham"
    "lawDelivered moses \<and> signObserved moses"
  shows "(signInstituted abraham \<and> signObserved moses) \<and> \<not> (\<forall> t. signInstituted t \<longrightarrow> lawDelivered t) \<and> abraham \<noteq> moses"
proof -
  have not_all: "\<not> (\<forall>t. signInstituted t \<longrightarrow> lawDelivered t)"
  proof
    assume only: "\<forall>t. signInstituted t \<longrightarrow> lawDelivered t"
    have nt: "\<not> signInstituted abraham"
      by (rule the_obligation_to_observe_the_law_in_galatians_fixes_the_date_of_the_sign_only_if_its_earlier_uses_are_excluded[where abraham=abraham and lawDelivered=lawDelivered and signInstituted=signInstituted, OF assms(2) only])
    with assms(1) show False by blast
  qed
  from not_all assms show ?thesis by metis
qed

lemma the_groups_of_animals_in_noahs_ark_establish_an_earlier_clean_and_unclean_distinction_without_specifying_its_legal_use:
  fixes clean other :: "'k"
    and markedClean collected :: "'k \<Rightarrow> bool"
  assumes "(collected clean \<and> markedClean clean) \<and> (collected other \<and> \<not> markedClean other)"
  shows "(\<exists> k. collected k \<and> markedClean k) \<and> (\<exists> k. collected k \<and> \<not> markedClean k) \<and> clean \<noteq> other"
  using assms by metis

lemma a_kind_excluded_from_noahs_offerings_can_still_fall_under_the_general_permission_for_food_in_genesis_nine:
  fixes other :: "'k"
    and living forFood eligibleForOffering avoidedByCustom prohibitedFood :: "'k \<Rightarrow> bool"
  assumes "living other \<and> \<not> eligibleForOffering other"
    "\<forall> k. living k \<longrightarrow> forFood k"
    "\<forall> k. forFood k \<longrightarrow> \<not> prohibitedFood k"
    "avoidedByCustom other"
  shows "(forFood other \<and> \<not> eligibleForOffering other) \<and> (avoidedByCustom other \<and> \<not> prohibitedFood other) \<and> \<not> (\<forall> k. avoidedByCustom k \<longrightarrow> prohibitedFood k)"
  using assms by blast

lemma the_command_to_teach_the_mosaic_determinations_can_signal_a_new_legislative_instruction_even_when_worship_existed_earlier:
  fixes mosaicRule :: "'r"
    and mustTeach alreadyPubliclyTaught :: "'r \<Rightarrow> bool"
  assumes "mustTeach mosaicRule"
    "\<forall> r. alreadyPubliclyTaught r \<longrightarrow> \<not> mustTeach r"
  shows "\<not> alreadyPubliclyTaught mosaicRule"
  using assms by blast

lemma a_private_prophetic_impulse_can_determine_a_form_of_worship_and_a_future_sign_before_there_is_a_common_legislative_institution:
  fixes prophetic :: "'r"
    and movedByGod servesWorship figuresChrist publiclyEnacted mosaic :: "'r \<Rightarrow> bool"
  assumes "movedByGod prophetic"
    "\<forall> r. movedByGod r \<longrightarrow> servesWorship r \<and> figuresChrist r"
    "\<not> publiclyEnacted prophetic"
    "\<forall> r. mosaic r \<longrightarrow> publiclyEnacted r"
  shows "(servesWorship prophetic \<and> figuresChrist prophetic \<and> \<not> mosaic prophetic) \<and> \<not> (\<forall> r. movedByGod r \<longrightarrow> publiclyEnacted r)"
  using assms by blast

lemma the_words_of_consecration_and_expiation_in_exodus_and_leviticus_support_justification_only_if_those_terms_always_remove_personal_guilt:
  fixes garment sanctuary :: "'r"
    and consecrated expiated freedFromGuilt :: "'r \<Rightarrow> bool"
  assumes "consecrated garment"
    "expiated sanctuary"
    "\<forall> r. consecrated r \<or> expiated r \<longrightarrow> freedFromGuilt r"
  shows "freedFromGuilt garment \<and> freedFromGuilt sanctuary"
  using assms by blast

lemma the_expiated_sanctuary_in_leviticus_is_a_counterinstance_to_identifying_every_legal_expiation_with_the_removal_of_a_personal_fault:
  fixes sanctuary :: "'b"
    and expiated subjectOfGuilt setApart removesPersonalGuilt :: "'b \<Rightarrow> bool"
  assumes "expiated sanctuary \<and> setApart sanctuary"
    "\<not> subjectOfGuilt sanctuary"
    "\<forall> b. removesPersonalGuilt b \<longrightarrow> subjectOfGuilt b"
  shows "(expiated sanctuary \<and> setApart sanctuary \<and> \<not> removesPersonalGuilt sanctuary) \<and> \<not> (\<forall> b. expiated b \<longrightarrow> removesPersonalGuilt b)"
  using assms by blast

lemma a_priest_pleasing_god_in_a_ceremony_confers_justifying_power_on_the_rite_only_if_the_occasion_produces_the_worshippers_justice:
  fixes ceremony :: "'r"
    and performedPleasingly justOccasion causesJustice :: "'r \<Rightarrow> bool"
  assumes "performedPleasingly ceremony"
    "\<forall> r. performedPleasingly r \<longrightarrow> justOccasion r"
    "\<forall> r. justOccasion r \<longrightarrow> causesJustice r"
  shows "causesJustice ceremony"
  using assms by blast

lemma the_priests_faith_and_devotion_can_make_his_offering_pleasing_even_if_the_outward_material_does_not_justify_of_itself:
  fixes sacrifice :: "'r"
    and faithful obedient devoted accepted materialSuffices :: "'r \<Rightarrow> bool"
  assumes "faithful sacrifice \<and> obedient sacrifice \<and> devoted sacrifice"
    "\<forall> r. faithful r \<longrightarrow> obedient r \<longrightarrow> devoted r \<longrightarrow> accepted r"
    "\<not> materialSuffices sacrifice"
  shows "(accepted sacrifice \<and> \<not> materialSuffices sacrifice) \<and> \<not> (\<forall> r. accepted r \<longrightarrow> materialSuffices r)"
  using assms by blast

lemma the_appeal_from_the_cleansed_leper_to_the_cleansed_soul_requires_both_a_physical_effect_and_a_rule_of_greater_efficacy:
  fixes rite :: "'r"
    and healsBody ordersToSoul healsGuilt :: "'r \<Rightarrow> bool"
  assumes "healsBody rite"
    "ordersToSoul rite"
    "\<forall> r. healsBody r \<longrightarrow> ordersToSoul r \<longrightarrow> healsGuilt r"
  shows "healsGuilt rite"
  using assms by blast

lemma an_extraordinary_divine_cure_if_the_judge_errs_does_not_make_the_legal_offering_the_efficient_cause_of_healing:
  fixes priorMoment eighth extraordinary :: "'o"
    and healed seeking inspected declared readmitted byDivineMiracle byRitesOwnPower :: "'o \<Rightarrow> bool"
  assumes "healed priorMoment"
    "seeking priorMoment"
    "\<not> inspected priorMoment"
    "\<forall> t. declared t \<longrightarrow> inspected t"
    "declared eighth"
    "\<forall> t. declared t \<longrightarrow> readmitted t"
    "byDivineMiracle extraordinary"
    "\<forall> t. byDivineMiracle t \<longrightarrow> \<not> byRitesOwnPower t"
  shows "(\<not> (\<forall> t. healed t \<longrightarrow> declared t) \<and> readmitted eighth) \<and> (byDivineMiracle extraordinary \<and> \<not> byRitesOwnPower extraordinary)"
proof -
  note prior = prior_cleansing_and_later_readmission_explain_the_two_stages_of_the_levitical_examination_without_making_the_priest_the_ordinary_cause_of_healing[where beforeVisit=priorMoment and eighthDay=eighth and cleansed=healed and seeking=seeking and inspected=inspected and declaresClean=declared and restoredToWorship=readmitted, OF assms(1-6)]
  from prior assms(7,8) show ?thesis by blast
qed

lemma the_two_pauline_conditionals_concerning_a_life_giving_law_and_a_purposeless_passion_distinguish_their_antecedents_and_consequents:
  fixes givesLife justiceFromLaw passionInVain :: "bool"
  assumes "givesLife \<longrightarrow> justiceFromLaw"
    "justiceFromLaw \<longrightarrow> passionInVain"
    "\<not> passionInVain"
  shows "\<not> justiceFromLaw \<and> \<not> givesLife"
  using assms by blast

lemma a_common_divine_source_and_moral_command_in_the_two_covenants_can_coexist_with_an_earlier_rite_that_professes_justifying_faith_without_conferring_its_grace:
  fixes old newLaw :: "'c"
    and commandment :: "'r"
    and giver :: "'d"
    and person :: "'p"
    and moral :: "'r \<Rightarrow> bool"
    and binds :: "'c \<Rightarrow> 'r \<Rightarrow> bool"
    and promise :: "'c \<Rightarrow> 'g"
    and rite :: "'c \<Rightarrow> 's"
    and confers :: "'s \<Rightarrow> bool"
    and source :: "'c \<Rightarrow> 'd"
    and hasFaithInPassion makesRitualProfession justified :: "'p \<Rightarrow> bool"
  assumes "moral commandment"
    "\<forall> r. moral r \<longrightarrow> binds old r \<and> binds newLaw r"
    "promise old \<noteq> promise newLaw"
    "\<not> confers (rite old)"
    "confers (rite newLaw)"
    "source old = giver"
    "source newLaw = giver"
    "hasFaithInPassion person \<and> makesRitualProfession person"
    "\<forall> p. hasFaithInPassion p \<longrightarrow> justified p"
  shows "(binds old commandment \<and> binds newLaw commandment \<and> source old = source newLaw) \<and> (justified person \<and> makesRitualProfession person \<and> \<not> confers (rite old) \<and> rite old \<noteq> rite newLaw)"
proof -
  note covenants = the_same_moral_command_can_bind_under_both_covenants_without_identity_of_their_promises_or_sacramental_effects[where old=old and new=newLaw and prohibition=commandment and giver=giver and moral=moral and binding=binds and promise=promise and rite=rite and confers=confers and source=source, OF assms(1-7)]
  from covenants assms(4,8,9) show ?thesis by blast
qed

end
