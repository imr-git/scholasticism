theory Lombard_Grades_Of_Ministry_And_Simony_Arguments
  imports Lombard_Forgiven_Sins_And_Anointing_Arguments
begin

lemma promoting_fewer_suitable_ministers_can_respect_the_requirement_of_worthy_service:
  fixes unready :: "'candidate"
    and chosenAll chosenFew suitable :: "'candidate \<Rightarrow> bool"
  assumes admits: "chosenAll unready"
    and ineligible: "\<not> suitable unready"
    and selective: "\<forall>p. chosenFew p \<longrightarrow> suitable p"
  shows "(\<forall>p. chosenFew p \<longrightarrow> suitable p) \<and> \<not> (\<forall>p. chosenAll p \<longrightarrow> suitable p)"
  using assms by metis

lemma entrusting_liturgical_reading_presupposes_understanding_as_well_as_utterance:
  fixes speaker :: "'reader"
    and utters understands fit :: "'reader \<Rightarrow> bool"
  assumes speech: "utters speaker"
    and deficiency: "\<not> understands speaker"
    and duty: "\<forall>x. fit x \<longrightarrow> understands x"
  shows "utters speaker \<and> \<not> fit speaker"
  using assms by metis

lemma the_priestly_name_does_not_by_itself_confer_the_full_function_of_a_bishop:
  fixes presbyter :: "'person"
    and priest bishop confirmsOrdinarily :: "'person \<Rightarrow> bool"
  assumes grade: "priest presbyter"
    and lesserOffice: "\<not> bishop presbyter"
    and reserved: "\<forall>p. confirmsOrdinarily p \<longrightarrow> bishop p"
  shows "priest presbyter \<and> \<not> confirmsOrdinarily presbyter"
  using assms by metis

lemma a_grade_can_be_sacred_broadly_without_receiving_the_exclusive_canonical_title:
  fixes lector :: "'grade"
    and sacred apostolicMajor strictlyCalled :: "'grade \<Rightarrow> bool"
  assumes broad: "sacred lector"
    and minor: "\<not> apostolicMajor lector"
    and narrow: "\<forall>g. strictlyCalled g \<longrightarrow> apostolicMajor g"
  shows "sacred lector \<and> \<not> strictlyCalled lector"
  using assms by metis

lemma an_unlawful_administration_can_remain_recognizable_without_licensing_its_exercise:
  fixes outsideRite :: "'rite"
    and form recognized lawful :: "'rite \<Rightarrow> bool"
  assumes commonForm: "form outsideRite"
    and recognition: "\<forall>r. form r \<longrightarrow> recognized r"
    and wrongful: "\<not> lawful outsideRite"
  shows "recognized outsideRite \<and> \<not> (\<forall>r. recognized r \<longrightarrow> lawful r)"
  using assms by metis

lemma a_recipient_unaware_of_a_ministers_simony_need_not_share_the_deliberate_sellers_fault:
  fixes ignorant :: "'person"
    and fromSimoniac knew deliberate :: "'person \<Rightarrow> bool"
  assumes recipient: "fromSimoniac ignorant"
    and unaware: "\<not> knew ignorant"
    and agency: "\<forall>p. deliberate p \<longrightarrow> knew p"
  shows "fromSimoniac ignorant \<and> \<not> deliberate ignorant"
  using assms by metis

lemma worthiness_alone_does_not_satisfy_the_cited_age_condition_for_priestly_ordination:
  fixes candidate :: "'person"
    and age :: "'person \<Rightarrow> nat"
    and worthy eligiblePriest :: "'person \<Rightarrow> bool"
  assumes character: "worthy candidate"
    and young: "age candidate < 30"
    and condition: "\<forall>p. eligiblePriest p \<longrightarrow> 30 \<le> age p"
  shows "worthy candidate \<and> \<not> eligiblePriest candidate"
  using character young condition[rule_format, of candidate] by auto

lemma retained_ordination_is_compatible_with_being_denied_the_exercise_of_an_office_after_return:
  fixes returning :: "'minister"
    and remainsOrdained mayExercise needsReordination :: "'minister \<Rightarrow> bool"
  assumes continuity: "remainsOrdained returning"
    and discipline: "\<not> mayExercise returning"
    and integrity: "\<forall>m. remainsOrdained m \<longrightarrow> \<not> needsReordination m"
  shows "\<not> needsReordination returning \<and> \<not> (\<forall>m. remainsOrdained m \<longrightarrow> mayExercise m)"
  using assms by metis

lemma the_same_rite_can_be_valid_in_itself_and_barren_for_a_particular_recipient:
  fixes rite :: "'rite"
    and recipient :: "'person"
    and keepsForm valid :: "'rite \<Rightarrow> bool"
    and receivesUnworthily receivesPromisedEffect :: "'rite \<Rightarrow> 'person \<Rightarrow> bool"
  assumes form: "keepsForm rite"
    and recognition: "\<forall>r. keepsForm r \<longrightarrow> valid r"
    and fault: "receivesUnworthily rite recipient"
    and loss: "\<forall>r p. receivesUnworthily r p \<longrightarrow> \<not> receivesPromisedEffect r p"
  shows "valid rite \<and> \<not> receivesPromisedEffect rite recipient \<and> \<not> (\<forall>r p. valid r \<longrightarrow> receivesPromisedEffect r p)"
  using assms by metis

lemma the_common_name_of_cleric_does_not_identify_a_particular_ministerial_grade:
  fixes reader doorkeeper :: "'minister"
    and grade :: "'minister \<Rightarrow> 'grade"
    and serves cleric :: "'minister \<Rightarrow> bool"
  assumes one: "serves reader"
    and two: "serves doorkeeper"
    and usage: "\<forall>m. serves m \<longrightarrow> cleric m"
    and offices: "grade reader \<noteq> grade doorkeeper"
  shows "cleric reader \<and> cleric doorkeeper \<and> \<not> (\<forall>p q. cleric p \<longrightarrow> cleric q \<longrightarrow> grade p = grade q)"
  using assms by metis

lemma the_positive_reading_of_ephpheta_imposes_both_an_inward_hearing_and_a_confessional_end:
  fixes openedEar openedMouth :: "'action"
    and understanding confession :: "'end"
    and imitated :: "'action \<Rightarrow> bool"
    and orientation :: "'action \<Rightarrow> 'end"
    and enjoined :: "'end \<Rightarrow> bool"
  assumes ear: "imitated openedEar"
    and mouth: "imitated openedMouth"
    and hearing: "orientation openedEar = understanding"
    and speaking: "orientation openedMouth = confession"
    and positiveReading: "\<forall>a. imitated a \<longrightarrow> enjoined (orientation a)"
    and different: "understanding \<noteq> confession"
  shows "(enjoined understanding \<and> enjoined confession) \<and> openedEar \<noteq> openedMouth"
  using assms by metis

lemma ordination_can_increase_grace_already_possessed_while_an_unprepared_person_can_approach_unworthily:
  fixes disposed undirected :: "'person"
    and approaches sharesGrace worthy increases :: "'person \<Rightarrow> bool"
  assumes approach: "approaches disposed"
    and prepared: "sharesGrace disposed"
    and other: "approaches undirected"
    and deprived: "\<not> sharesGrace undirected"
    and worthiness: "\<forall>p. worthy p \<longrightarrow> sharesGrace p"
    and promotion: "\<forall>p. approaches p \<longrightarrow> sharesGrace p \<longrightarrow> increases p"
  shows "(sharesGrace disposed \<and> increases disposed) \<and> (approaches undirected \<and> \<not> worthy undirected)"
  using assms by metis

lemma the_crown_as_a_sign_of_royal_service_charges_a_minister_to_govern_himself_as_well_as_others:
  fixes ministry :: "'person"
    and servesGod royalService owesSelfGovernance owesCareOfOthers :: "'person \<Rightarrow> bool"
  assumes vocation: "servesGod ministry"
    and royal: "\<forall>p. servesGod p \<longrightarrow> royalService p"
    and rule: "\<forall>p. royalService p \<longrightarrow> owesSelfGovernance p \<and> owesCareOfOthers p"
  shows "royalService ministry \<and> owesSelfGovernance ministry \<and> owesCareOfOthers ministry"
  using assms by metis

lemma the_keys_delivered_to_the_doorkeeper_entail_accountability_for_what_he_is_entrusted_to_guard:
  fixes keeper :: "'person"
    and holdsKeys :: "'person \<Rightarrow> bool"
    and enclosed :: "'thing \<Rightarrow> bool"
    and charged accounts :: "'person \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes keys: "holdsKeys keeper"
    and trust: "\<forall>p x. holdsKeys p \<longrightarrow> enclosed x \<longrightarrow> charged p x"
    and reckoning: "\<forall>p x. charged p x \<longrightarrow> accounts p x"
  shows "\<forall>x. enclosed x \<longrightarrow> charged keeper x \<and> accounts keeper x"
  using assms by metis

lemma a_lector_who_moves_listeners_to_compunction_need_not_occupy_the_office_of_psalmist:
  fixes reader :: "'minister"
    and lector singer movesToCompunction :: "'minister \<Rightarrow> bool"
  assumes office: "lector reader"
    and differentOffice: "\<not> singer reader"
    and lament: "movesToCompunction reader"
  shows "(lector reader \<and> movesToCompunction reader) \<and> \<not> (\<forall>p. movesToCompunction p \<longrightarrow> singer p)"
  using assms by metis

lemma the_exorcists_authority_to_aid_another_does_not_satisfy_his_separate_obligation_to_correct_himself:
  fixes minister neighbor :: "'person"
    and authorized ministersTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and correctsSelf personallyBenefited :: "'person \<Rightarrow> bool"
  assumes commission: "authorized minister neighbor"
    and service: "ministersTo minister neighbor"
    and neglect: "\<not> correctsSelf minister"
    and condition: "\<forall>p. personallyBenefited p \<longrightarrow> correctsSelf p"
  shows "(authorized minister neighbor \<and> ministersTo minister neighbor) \<and> \<not> personallyBenefited minister"
  using assms by metis

lemma daylight_at_the_ceremony_excludes_darkness_as_a_necessary_reason_for_carrying_the_acolytes_lights:
  fixes daytime :: "'celebration"
    and lightsCarried dark signifiesJoy signifiesTrueLight :: "'celebration \<Rightarrow> bool"
  assumes practice: "lightsCarried daytime"
    and sun: "\<not> dark daytime"
    and joy: "\<forall>c. lightsCarried c \<longrightarrow> signifiesJoy c"
    and typeOfLight: "\<forall>c. lightsCarried c \<longrightarrow> signifiesTrueLight c"
  shows "(signifiesJoy daytime \<and> signifiesTrueLight daytime) \<and> \<not> (\<forall>c. lightsCarried c \<longrightarrow> dark c)"
  using assms by metis

lemma the_rule_for_bearers_of_the_sacred_vessels_is_applied_to_subdeacons_through_their_assigned_service:
  fixes subdeacon :: "'minister"
    and assignedVessels bearsVessels owesPurity underContinenceRule :: "'minister \<Rightarrow> bool"
  assumes assignment: "assignedVessels subdeacon"
    and service: "\<forall>p. assignedVessels p \<longrightarrow> bearsVessels p"
    and isaiah: "\<forall>p. bearsVessels p \<longrightarrow> owesPurity p"
    and application: "\<forall>p. bearsVessels p \<longrightarrow> owesPurity p \<longrightarrow> underContinenceRule p"
  shows "bearsVessels subdeacon \<and> owesPurity subdeacon \<and> underContinenceRule subdeacon"
  using assms by metis

lemma the_apostolic_example_for_deacons_and_the_test_before_service_support_distinct_conclusions:
  fixes candidate :: "'person"
    and called examined blameless publiclyServes :: "'person \<Rightarrow> bool"
  assumes proposed: "called candidate"
    and untested: "\<not> examined candidate"
    and discipline: "\<forall>p. publiclyServes p \<longrightarrow> examined p \<and> blameless p"
  shows "called candidate \<and> \<not> publiclyServes candidate \<and> \<not> (\<forall>p. called p \<longrightarrow> publiclyServes p)"
  using assms by metis

lemma the_scriptural_standard_of_honorable_age_does_not_reduce_the_presbyters_name_to_years:
  fixes younger older :: "'person"
    and advancedYears upright matureByWisdom :: "'person \<Rightarrow> bool"
  assumes fewYears: "\<not> advancedYears younger"
    and worthy: "upright younger"
    and manyYears: "advancedYears older"
    and contrary: "\<not> upright older"
    and criterion: "\<forall>p. matureByWisdom p \<longleftrightarrow> upright p"
  shows "(matureByWisdom younger \<and> \<not> advancedYears younger) \<and> (advancedYears older \<and> \<not> matureByWisdom older) \<and> \<not> (\<forall>p. matureByWisdom p \<longleftrightarrow> advancedYears p)"
  using assms by metis

lemma the_priestly_instruments_indicate_a_consecrating_power_and_a_distinct_obligation_of_charity:
  fixes presbyter :: "'person"
    and handsAnointed receivesChalice powerToConsecrate mayOffer owesCharity :: "'person \<Rightarrow> bool"
  assumes hands: "handsAnointed presbyter"
    and vessel: "receivesChalice presbyter"
    and meaning: "\<forall>p. handsAnointed p \<longrightarrow> powerToConsecrate p \<and> owesCharity p"
    and chalice: "\<forall>p. receivesChalice p \<longrightarrow> mayOffer p"
  shows "(powerToConsecrate presbyter \<and> mayOffer presbyter) \<and> owesCharity presbyter"
  using assms by metis

lemma the_later_institution_of_some_grades_and_apostolic_witness_for_two_explain_the_narrow_canonical_title:
  fixes deacon presbyter subdeacon :: "'grade"
    and apostolic early laterEstablished sacredBroadly sacredCanonically :: "'grade \<Rightarrow> bool"
  assumes acts: "apostolic deacon"
    and paul: "apostolic presbyter"
    and first: "early deacon"
    and second: "early presbyter"
    and institution: "laterEstablished subdeacon"
    and later: "\<forall>g. laterEstablished g \<longrightarrow> \<not> early g"
    and common: "sacredBroadly subdeacon"
    and rule: "\<forall>g. sacredCanonically g \<longleftrightarrow> early g \<and> apostolic g"
  shows "(sacredCanonically deacon \<and> sacredCanonically presbyter) \<and> (sacredBroadly subdeacon \<and> \<not> sacredCanonically subdeacon)"
  using assms by metis

lemma the_spiritual_character_and_the_reception_of_the_grace_figured_explain_two_different_names_for_ordination:
  fixes ordination :: "'rite"
    and grantsPower grantsOffice signifiesGrace confersGrace calledOrder calledSacrament :: "'rite \<Rightarrow> bool"
  assumes power: "grantsPower ordination"
    and office: "grantsOffice ordination"
    and figure: "signifiesGrace ordination"
    and gift: "confersGrace ordination"
    and grade: "\<forall>r. grantsPower r \<longrightarrow> grantsOffice r \<longrightarrow> calledOrder r"
    and sacrament: "\<forall>r. signifiesGrace r \<longrightarrow> confersGrace r \<longrightarrow> calledSacrament r"
  shows "calledOrder ordination \<and> calledSacrament ordination"
  using assms by metis

lemma a_provincial_superior_and_a_local_bishop_can_share_the_episcopal_name_without_identical_jurisdiction:
  fixes metropolitan bishop :: "'person"
    and province diocese :: "'territory"
    and jurisdiction :: "'person \<Rightarrow> 'territory"
    and episcopal :: "'person \<Rightarrow> bool"
  assumes first: "episcopal metropolitan"
    and second: "episcopal bishop"
    and provinceCharge: "jurisdiction metropolitan = province"
    and particularCharge: "jurisdiction bishop = diocese"
    and limits: "province \<noteq> diocese"
  shows "(episcopal metropolitan \<and> episcopal bishop) \<and> jurisdiction metropolitan \<noteq> jurisdiction bishop \<and> \<not> (\<forall>a b. episcopal a \<longrightarrow> episcopal b \<longrightarrow> jurisdiction a = jurisdiction b)"
  using assms by metis

lemma the_names_for_vocal_ministry_distinguish_leading_responding_and_singing_in_concord:
  fixes leader respondent :: "'singer"
    and leads answers agrees calledConcentor :: "'singer \<Rightarrow> bool"
  assumes firstVoice: "leads leader"
    and answer: "answers respondent"
    and discord: "\<not> agrees respondent"
    and concord: "\<forall>p. calledConcentor p \<longrightarrow> agrees p"
  shows "leads leader \<and> (answers respondent \<and> \<not> calledConcentor respondent) \<and> \<not> (\<forall>p. answers p \<longrightarrow> calledConcentor p)"
  using assms by metis

lemma the_two_explanations_of_missa_assign_sending_to_different_subjects:
  fixes victim messenger :: "'referent"
    and namedByFirst namedBySecond :: "'referent \<Rightarrow> bool"
  assumes victimReading: "namedByFirst victim"
    and subject: "\<forall>x. namedByFirst x \<longrightarrow> x = victim"
    and messengerReading: "namedBySecond messenger"
    and different: "victim \<noteq> messenger"
  shows "(namedByFirst victim \<and> namedBySecond messenger) \<and> \<not> namedByFirst messenger"
  using assms by metis

datatype ministerial_grade =
  Doorkeeper | Lector | Exorcist | Acolyte | Subdeacon | Deacon | Presbyter

lemma christ_exemplifies_each_of_the_seven_grades_in_the_typology_of_orders:
  fixes exemplifies :: "ministerial_grade \<Rightarrow> bool"
  assumes temple: "exemplifies Doorkeeper"
    and isaiah: "exemplifies Lector"
    and healing: "exemplifies Exorcist"
    and light: "exemplifies Acolyte"
    and washingFeet: "exemplifies Subdeacon"
    and distributing: "exemplifies Deacon"
    and offering: "exemplifies Presbyter"
  shows "\<forall>grade. exemplifies grade"
proof
  fix grade
  show "exemplifies grade"
    using assms by (cases grade) auto
qed

lemma the_levitical_precedent_distinguishes_distribution_in_service_from_the_priests_consecration:
  fixes deacon priest :: "'minister"
    and offering :: "'gift"
    and distributes consecrates :: "'minister \<Rightarrow> 'gift \<Rightarrow> bool"
    and priestly :: "'minister \<Rightarrow> bool"
  assumes assistance: "distributes deacon offering"
    and ministerial: "\<not> priestly deacon"
    and priestAction: "consecrates priest offering"
    and proper: "\<forall>p g. consecrates p g \<longrightarrow> priestly p"
  shows "(distributes deacon offering \<and> \<not> consecrates deacon offering) \<and> (consecrates priest offering \<and> deacon \<noteq> priest)"
  using assms by metis

lemma the_deacons_left_shoulder_signifies_present_labor_by_contrast_with_future_rest:
  fixes present future :: "'stage"
    and leftSide rightSide :: "'sign"
    and indicates :: "'sign \<Rightarrow> 'stage"
    and labor rest :: "'stage \<Rightarrow> bool"
  assumes left: "indicates leftSide = present"
    and right: "indicates rightSide = future"
    and burden: "labor present"
    and awaited: "\<not> rest present"
    and completion: "rest future"
  shows "(labor (indicates leftSide) \<and> rest (indicates rightSide)) \<and> leftSide \<noteq> rightSide"
  using assms by metis

lemma provincial_care_gives_the_metropolitan_a_specified_scope_of_oversight:
  fixes metropolitan :: "'bishop"
    and province :: "'place"
    and inside :: "'place \<Rightarrow> 'place \<Rightarrow> bool"
    and entrusted oversees :: "'bishop \<Rightarrow> 'place \<Rightarrow> bool"
  assumes commission: "entrusted metropolitan province"
    and scope: "\<forall>b region parish. entrusted b region \<longrightarrow> inside parish region \<longrightarrow> oversees b parish"
  shows "\<forall>parish. inside parish province \<longrightarrow> oversees metropolitan parish"
  using assms by metis

lemma innocents_argument_about_transmitting_lost_honor_does_not_extend_his_denial_to_trinitarian_baptism:
  fixes minister :: "'minister"
    and washing :: "'rite"
    and hasHonor :: "'minister \<Rightarrow> bool"
    and transmitsHonor :: "'minister \<Rightarrow> bool"
    and trinitarian recognized :: "'rite \<Rightarrow> bool"
  assumes deprived: "\<not> hasHonor minister"
    and transmission: "\<forall>p. transmitsHonor p \<longrightarrow> hasHonor p"
    and formula: "trinitarian washing"
    and exceptional: "\<forall>r. trinitarian r \<longrightarrow> recognized r"
  shows "\<not> transmitsHonor minister \<and> recognized washing"
  using assms by metis

lemma the_stricter_testimonies_infer_failure_of_the_offering_from_different_premises_about_presence_and_pollution:
  fixes oblation :: "'act"
    and resemblesRite spiritPresent offeringPossible touchedByPolluted acceptable :: "'act \<Rightarrow> bool"
  assumes appearance: "resemblesRite oblation"
    and absence: "\<not> spiritPresent oblation"
    and needsSpirit: "\<forall>a. offeringPossible a \<longrightarrow> spiritPresent a"
    and contact: "touchedByPolluted oblation"
    and pollution: "\<forall>a. touchedByPolluted a \<longrightarrow> \<not> acceptable a"
  shows "(resemblesRite oblation \<and> \<not> offeringPossible oblation) \<and> \<not> acceptable oblation"
  using assms by metis

lemma augustine_places_the_defect_in_broken_unity_and_preserves_the_two_consecrations_through_reconciliation:
  fixes returning :: "'minister"
    and baptized ordained reconciled canExercise needsBaptism needsOrders :: "'minister \<Rightarrow> bool"
  assumes baptism: "baptized returning"
    and orderGiven: "ordained returning"
    and peace: "reconciled returning"
    and discipline: "\<not> canExercise returning"
    and first: "\<forall>p. baptized p \<longrightarrow> \<not> needsBaptism p"
    and second: "\<forall>p. ordained p \<longrightarrow> \<not> needsOrders p"
  shows "(reconciled returning \<and> \<not> needsBaptism returning \<and> \<not> needsOrders returning) \<and> \<not> (\<forall>p. ordained p \<longrightarrow> canExercise p)"
proof -
  have remains: "\<not> needsOrders returning \<and> \<not> (\<forall>p. ordained p \<longrightarrow> canExercise p)"
    by (rule retained_ordination_is_compatible_with_being_denied_the_exercise_of_an_office_after_return[where returning=returning and remainsOrdained=ordained and mayExercise=canExercise and needsReordination=needsOrders, OF orderGiven discipline second])
  show ?thesis using remains first baptism peace by auto
qed

lemma on_the_first_reconciliation_private_error_and_a_public_sentence_have_different_effects_on_ministerial_powers:
  fixes privateError sentenced :: "'stage"
    and excluded canOrdain canBaptize :: "'stage \<Rightarrow> bool"
  assumes before: "\<not> excluded privateError"
    and afterward: "excluded sentenced"
    and retains: "\<forall>s. \<not> excluded s \<longrightarrow> canOrdain s"
    and forfeits: "\<forall>s. excluded s \<longrightarrow> \<not> canOrdain s"
    and baptism: "canBaptize sentenced"
  shows "(canOrdain privateError \<and> \<not> canOrdain sentenced) \<and> (canBaptize sentenced \<and> \<not> (\<forall>s. canBaptize s \<longrightarrow> canOrdain s))"
  using assms by metis

lemma on_the_second_reconciliation_the_ecclesial_form_distinguishes_an_ordained_returnee_from_one_who_received_only_a_wound:
  fixes regular altered :: "'act"
    and keepsForm valid needsReordination wounded :: "'act \<Rightarrow> bool"
  assumes usual: "keepsForm regular"
    and different: "\<not> keepsForm altered"
    and criterion: "\<forall>a. valid a \<longleftrightarrow> keepsForm a"
    and remaining: "\<forall>a. valid a \<longrightarrow> \<not> needsReordination a"
    and wound: "\<forall>a. \<not> keepsForm a \<longrightarrow> wounded a"
  shows "(valid regular \<and> \<not> needsReordination regular) \<and> (\<not> valid altered \<and> wounded altered)"
  using assms by metis

lemma the_third_reconciliation_allows_one_sacrament_to_be_valid_and_its_unworthy_use_to_be_condemnatory:
  fixes rite :: "'rite"
    and recipient minister :: "'person"
    and keepsForm valid :: "'rite \<Rightarrow> bool"
    and receivesBadly obtainsGrace givesWrongly incursJudgment :: "'rite \<Rightarrow> 'person \<Rightarrow> bool"
  assumes form: "keepsForm rite"
    and recognition: "\<forall>r. keepsForm r \<longrightarrow> valid r"
    and fault: "receivesBadly rite recipient"
    and loss: "\<forall>r p. receivesBadly r p \<longrightarrow> \<not> obtainsGrace r p"
    and wrong: "givesWrongly rite minister"
    and penalty: "\<forall>r p. givesWrongly r p \<longrightarrow> incursJudgment r p"
  shows "(valid rite \<and> \<not> obtainsGrace rite recipient) \<and> incursJudgment rite minister"
proof -
  have validRite: "valid rite"
    using the_same_rite_can_be_valid_in_itself_and_barren_for_a_particular_recipient[where rite=rite and recipient=recipient and keepsForm=keepsForm and valid=valid and receivesUnworthily=receivesBadly and receivesPromisedEffect=obtainsGrace, OF form recognition fault loss] by blast
  show ?thesis using validRite loss fault penalty wrong by auto
qed

lemma the_fourth_reconciliation_distinguishes_the_origin_of_the_ministers_own_ordination:
  fixes previous later :: "'minister"
    and ordainedInUnity currentlyOutside canOrdain confersOrdainingGrace :: "'minister \<Rightarrow> bool"
  assumes first: "ordainedInUnity previous"
    and departed: "currentlyOutside previous"
    and second: "\<not> ordainedInUnity later"
    and outside: "currentlyOutside later"
    and retention: "\<forall>p. ordainedInUnity p \<longrightarrow> currentlyOutside p \<longrightarrow> canOrdain p"
    and lack: "\<forall>p. \<not> ordainedInUnity p \<longrightarrow> currentlyOutside p \<longrightarrow> \<not> canOrdain p"
    and gift: "\<forall>p. confersOrdainingGrace p \<longrightarrow> canOrdain p"
  shows "(canOrdain previous \<and> \<not> canOrdain later) \<and> \<not> confersOrdainingGrace later"
  using assms by metis

lemma simon_and_gehazi_exemplify_opposite_sides_of_one_transaction_brought_under_a_common_censure:
  fixes buyer seller :: "'participant"
    and paysForGrace takesPrice broadlySimoniac liable :: "'participant \<Rightarrow> bool"
  assumes payment: "paysForGrace buyer"
    and receipt: "takesPrice seller"
    and inclusive: "\<forall>p. (paysForGrace p \<or> takesPrice p) \<longrightarrow> broadlySimoniac p"
    and sentence: "\<forall>p. broadlySimoniac p \<longrightarrow> liable p"
  shows "(broadlySimoniac buyer \<and> liable buyer) \<and> (broadlySimoniac seller \<and> liable seller)"
  using assms by metis

lemma the_canon_distinguishes_the_two_party_transactions_from_an_unwitting_ordination_by_a_simoniacally_compromised_minister:
  fixes both recipientOnly unaware :: "'case"
    and transactional ministerCompromised ignorant removed allowedToRemain :: "'case \<Rightarrow> bool"
  assumes paysBoth: "transactional both"
    and bothMinister: "ministerCompromised both"
    and paysAlone: "transactional recipientOnly"
    and regular: "\<not> ministerCompromised recipientOnly"
    and noPayment: "\<not> transactional unaware"
    and minister: "ministerCompromised unaware"
    and unawareOfStatus: "ignorant unaware"
    and deposition: "\<forall>c. transactional c \<longrightarrow> removed c"
    and mercy: "\<forall>c. \<not> transactional c \<longrightarrow> ministerCompromised c \<longrightarrow> ignorant c \<longrightarrow> allowedToRemain c"
  shows "(removed both \<and> ministerCompromised both) \<and> (removed recipientOnly \<and> \<not> ministerCompromised recipientOnly) \<and> allowedToRemain unaware"
  using assms by metis

lemma an_alleged_excuse_for_forced_ordination_requires_the_prompt_withdrawal_specified_by_innocent:
  fixes withdraws remains :: "'person"
    and forced promptlyLeaves renounces colorOfExcuse :: "'person \<Rightarrow> bool"
  assumes coercedA: "forced withdraws"
    and coercedB: "forced remains"
    and departure: "promptlyLeaves withdraws"
    and repudiation: "renounces withdraws"
    and stays: "\<not> promptlyLeaves remains"
    and concession: "\<forall>p. forced p \<longrightarrow> promptlyLeaves p \<longrightarrow> renounces p \<longrightarrow> colorOfExcuse p"
    and condition: "\<forall>p. colorOfExcuse p \<longrightarrow> promptlyLeaves p"
  shows "(forced withdraws \<and> colorOfExcuse withdraws) \<and> (forced remains \<and> \<not> colorOfExcuse remains)"
  using assms by metis

lemma the_distinct_age_thresholds_in_the_cited_canons_leave_a_worthy_young_deacon_short_of_the_priestly_age:
  fixes candidate :: "'person"
    and age :: "'person \<Rightarrow> nat"
    and worthy eligiblePriest :: "'person \<Rightarrow> bool"
  assumes standing: "worthy candidate"
    and years: "age candidate = 25"
    and canon: "\<forall>p. eligiblePriest p \<longrightarrow> 30 \<le> age p"
  shows "(14 \<le> age candidate \<and> 25 \<le> age candidate) \<and> worthy candidate \<and> \<not> eligiblePriest candidate"
proof -
  have young: "age candidate < 30" using years by simp
  have priesthood: "worthy candidate \<and> \<not> eligiblePriest candidate"
    by (rule worthiness_alone_does_not_satisfy_the_cited_age_condition_for_priestly_ordination[where candidate=candidate and age=age and worthy=worthy and eligiblePriest=eligiblePriest, OF standing young canon])
  show ?thesis using years priesthood by simp
qed

lemma the_interruption_of_public_rites_at_alexandria_alone_does_not_decide_ministerial_power:
  fixes alexandria :: "'place"
    and offering chrism :: "'place \<Rightarrow> bool"
  assumes interruption: "\<not> offering alexandria \<and> \<not> chrism alexandria"
  shows "(\<exists>authorized::'place \<Rightarrow> bool. (\<forall>p. offering p \<or> chrism p \<longrightarrow> authorized p) \<and> authorized alexandria) \<and> (\<exists>authorized::'place \<Rightarrow> bool. (\<forall>p. offering p \<or> chrism p \<longrightarrow> authorized p) \<and> \<not> authorized alexandria)"
proof -
 have one: "\<exists>authorized. (\<forall>p. offering p \<or> chrism p \<longrightarrow> authorized p) \<and> authorized alexandria"
   by (rule exI[where x="\<lambda>_. True"]; simp)
 have two: "\<exists>authorized. (\<forall>p. offering p \<or> chrism p \<longrightarrow> authorized p) \<and> \<not> authorized alexandria"
   by (rule exI[where x="\<lambda>p. offering p \<or> chrism p"]; use interruption in simp)
 show ?thesis using one two by blast
qed

lemma the_same_condemnatory_description_can_apply_to_bad_administration_of_a_rite_that_retains_its_form:
  fixes rite :: "'rite"
    and recipient :: "'person"
    and keepsForm valid condemnatoryUse :: "'rite \<Rightarrow> bool"
    and receivesUnworthily receivesGift :: "'rite \<Rightarrow> 'person \<Rightarrow> bool"
  assumes form: "keepsForm rite"
    and recognition: "\<forall>r. keepsForm r \<longrightarrow> valid r"
    and unworthy: "receivesUnworthily rite recipient"
    and barren: "\<forall>r p. receivesUnworthily r p \<longrightarrow> \<not> receivesGift r p"
    and sense: "\<forall>r p. receivesUnworthily r p \<longrightarrow> \<not> receivesGift r p \<longrightarrow> condemnatoryUse r"
  shows "(valid rite \<and> condemnatoryUse rite) \<and> \<not> receivesGift rite recipient \<and> \<not> (\<forall>r. condemnatoryUse r \<longrightarrow> \<not> valid r)"
proof -
 have prior: "valid rite \<and> \<not> receivesGift rite recipient \<and> \<not> (\<forall>r p. valid r \<longrightarrow> receivesGift r p)"
   by (rule the_same_rite_can_be_valid_in_itself_and_barren_for_a_particular_recipient[where rite=rite and recipient=recipient and keepsForm=keepsForm and valid=valid and receivesUnworthily=receivesUnworthily and receivesPromisedEffect=receivesGift, OF form recognition unworthy barren])
 show ?thesis using prior sense unworthy by blast
qed

lemma the_lamps_of_the_temple_can_prefigure_acolytes_without_a_common_need_for_light_in_daytime:
  fixes temple daylight :: "'celebration"
    and lightsCarried dark signifiesJoy signifiesTrueLight :: "'celebration \<Rightarrow> bool"
    and prefigures :: "'celebration \<Rightarrow> 'celebration \<Rightarrow> bool"
  assumes figure: "prefigures temple daylight"
    and ancient: "dark temple"
    and current: "lightsCarried daylight"
    and sun: "\<not> dark daylight"
    and joy: "\<forall>x. lightsCarried x \<longrightarrow> signifiesJoy x"
    and truth: "\<forall>x. lightsCarried x \<longrightarrow> signifiesTrueLight x"
  shows "prefigures temple daylight \<and> (signifiesJoy daylight \<and> signifiesTrueLight daylight) \<and> \<not> (\<forall>x y. prefigures x y \<longrightarrow> dark x \<longrightarrow> dark y) \<and> temple \<noteq> daylight"
proof -
 have symbol: "(signifiesJoy daylight \<and> signifiesTrueLight daylight) \<and> \<not> (\<forall>c. lightsCarried c \<longrightarrow> dark c)"
   by (rule daylight_at_the_ceremony_excludes_darkness_as_a_necessary_reason_for_carrying_the_acolytes_lights[where daytime=daylight and lightsCarried=lightsCarried and dark=dark and signifiesJoy=signifiesJoy and signifiesTrueLight=signifiesTrueLight, OF current sun joy truth])
 show ?thesis using symbol figure ancient sun by blast
qed

lemma the_empty_vessels_at_ordination_and_the_filled_vessels_in_service_distinguish_receipt_from_use:
  fixes cruet chalice :: "'vessel"
    and acolyteOrd acolyteService subdeaconOrd priestOrd :: "'rite"
    and filled delivered :: "'rite \<Rightarrow> 'vessel \<Rightarrow> bool"
  assumes acolyte: "delivered acolyteOrd cruet \<and> \<not> filled acolyteOrd cruet"
    and service: "filled acolyteService cruet"
    and subdeacon: "delivered subdeaconOrd chalice \<and> \<not> filled subdeaconOrd chalice"
    and presbyter: "delivered priestOrd chalice \<and> filled priestOrd chalice"
  shows "acolyteOrd \<noteq> acolyteService \<and> subdeaconOrd \<noteq> priestOrd \<and> \<not> (\<forall>r v. delivered r v \<longrightarrow> filled r v) \<and> \<not> (\<forall>r v. delivered r v \<longrightarrow> \<not> filled r v)"
  using assms by metis

lemma the_positive_proper_divisors_of_the_deacons_sixth_place_sum_to_six:
  fixes divisor place :: "nat"
  assumes sixth: "place = 6"
  shows "(0 < divisor \<and> divisor < place \<and> place mod divisor = 0 \<longleftrightarrow> divisor = 1 \<or> divisor = 2 \<or> divisor = 3) \<and> 1 + 2 + 3 = place"
proof -
 have bounds: "\<And>n::nat. 0 < n \<Longrightarrow> n < 6 \<Longrightarrow> n = 1 \<or> n = 2 \<or> n = 3 \<or> n = 4 \<or> n = 5" by arith
 have forward: "0 < divisor \<and> divisor < 6 \<and> 6 mod divisor = 0 \<Longrightarrow> divisor = 1 \<or> divisor = 2 \<or> divisor = 3"
 proof -
   assume premise: "0 < divisor \<and> divisor < 6 \<and> 6 mod divisor = 0"
   have "divisor = 1 \<or> divisor = 2 \<or> divisor = 3 \<or> divisor = 4 \<or> divisor = 5" using bounds premise by blast
   then show ?thesis using premise by auto
 qed
 show ?thesis using forward sixth by auto
qed

lemma aarons_sons_supply_a_precedent_for_a_lesser_priesthood_with_a_priestly_work_of_its_own:
  fixes aaron son presbyter :: "'person"
    and priest chief contemporaryBishop confirmsOrdinarily consecrates :: "'person \<Rightarrow> bool"
  assumes ancestral: "priest aaron \<and> chief aaron \<and> priest son \<and> \<not> chief son"
    and grade: "priest presbyter"
    and lesser: "\<not> contemporaryBishop presbyter"
    and reservation: "\<forall>p. confirmsOrdinarily p \<longrightarrow> contemporaryBishop p"
    and altar: "consecrates presbyter"
  shows "aaron \<noteq> son \<and> \<not> (\<forall>p. priest p \<longrightarrow> chief p) \<and> (priest presbyter \<and> consecrates presbyter \<and> \<not> confirmsOrdinarily presbyter)"
proof -
 have distinction: "priest presbyter \<and> \<not> confirmsOrdinarily presbyter"
   by (rule the_priestly_name_does_not_by_itself_confer_the_full_function_of_a_bishop[where presbyter=presbyter and priest=priest and bishop=contemporaryBishop and confirmsOrdinarily=confirmsOrdinarily, OF grade lesser reservation])
 show ?thesis using ancestral distinction altar by blast
qed

lemma the_shared_pattern_of_ranked_titles_leaves_the_origin_of_the_ecclesial_distinction_open:
  fixes borrowing independent :: "'history"
    and explainsRankedUsage transmitsTitles :: "'history \<Rightarrow> bool"
  assumes first: "explainsRankedUsage borrowing \<and> transmitsTitles borrowing"
    and second: "explainsRankedUsage independent \<and> \<not> transmitsTitles independent"
  shows "borrowing \<noteq> independent \<and> (\<exists>h. explainsRankedUsage h \<and> transmitsTitles h) \<and> \<not> (\<forall>h. explainsRankedUsage h \<longrightarrow> transmitsTitles h)"
  using assms by metis

lemma the_work_of_episcopal_oversight_concerns_the_conduct_and_life_of_people_entrusted_to_the_bishop:
  fixes overseer person :: "'agent"
    and entrusted owesOversight watchesConduct watchesLife fulfills :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes charge: "entrusted overseer person"
    and duty: "\<forall>b p. entrusted b p \<longrightarrow> owesOversight b p"
    and work: "\<forall>b p. owesOversight b p \<longrightarrow> (fulfills b p \<longleftrightarrow> watchesConduct b p \<and> watchesLife b p)"
  shows "owesOversight overseer person \<and> (fulfills overseer person \<longleftrightarrow> watchesConduct overseer person \<and> watchesLife overseer person) \<and> (\<not> watchesConduct overseer person \<or> \<not> watchesLife overseer person \<longrightarrow> \<not> fulfills overseer person)"
  using assms by blast

lemma the_singular_vow_in_acts_does_not_ascribe_the_shearing_to_both_priscilla_and_aquila:
  fixes paul aquila priscilla subject :: "'person"
    and companion cutInClause :: "'person \<Rightarrow> bool"
  assumes travel: "companion aquila \<and> companion priscilla"
    and distinct: "priscilla \<noteq> paul \<and> priscilla \<noteq> aquila"
    and candidates: "subject = paul \<or> subject = aquila"
    and singular: "\<forall>p. cutInClause p \<longleftrightarrow> p = subject"
  shows "(companion aquila \<and> companion priscilla) \<and> \<not> cutInClause priscilla \<and> \<not> (cutInClause aquila \<and> cutInClause priscilla) \<and> \<not> (\<forall>p. companion p \<longrightarrow> cutInClause p)"
  using assms by metis

lemma the_nazirite_and_the_cleric_share_a_sign_of_dedication_without_sharing_every_observance_of_the_vow:
  fixes nazirite cleric :: "'rite"
    and cutsHair dedication requiredGrowth offersHair :: "'rite \<Rightarrow> bool"
  assumes practices: "cutsHair nazirite \<and> cutsHair cleric"
    and sharedEnd: "dedication nazirite \<and> dedication cleric"
    and vow: "requiredGrowth nazirite \<and> offersHair nazirite"
    and clerical: "\<not> requiredGrowth cleric"
  shows "(\<exists>r s. cutsHair r \<and> cutsHair s \<and> dedication r \<and> dedication s \<and> requiredGrowth r \<and> \<not> requiredGrowth s) \<and> (offersHair nazirite \<and> nazirite \<noteq> cleric) \<and> \<not> (\<forall>r. cutsHair r \<longrightarrow> dedication r \<longrightarrow> requiredGrowth r)"
  using assms by metis

lemma the_entrusted_parish_fixes_the_scope_of_the_metropolitans_pastoral_obligation:
  fixes metropolitan :: "'agent"
    and province parish :: "'region"
    and inhabitant :: "'region \<Rightarrow> 'agent"
    and inside :: "'region \<Rightarrow> 'region \<Rightarrow> bool"
    and entrustedRegion oversees :: "'agent \<Rightarrow> 'region \<Rightarrow> bool"
    and entrusted owesOversight watchesConduct watchesLife fulfills :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes commission: "entrustedRegion metropolitan province"
    and scope: "\<forall>b region locality. entrustedRegion b region \<longrightarrow> inside locality region \<longrightarrow> oversees b locality"
    and within: "inside parish province"
    and people: "\<forall>b place. oversees b place \<longrightarrow> entrusted b (inhabitant place)"
    and duty: "\<forall>b p. entrusted b p \<longrightarrow> owesOversight b p"
    and work: "\<forall>b p. owesOversight b p \<longrightarrow> (fulfills b p \<longleftrightarrow> watchesConduct b p \<and> watchesLife b p)"
  shows "oversees metropolitan parish \<and> owesOversight metropolitan (inhabitant parish) \<and> (fulfills metropolitan (inhabitant parish) \<longleftrightarrow> watchesConduct metropolitan (inhabitant parish) \<and> watchesLife metropolitan (inhabitant parish))"
proof -
 have area: "oversees metropolitan parish"
  using provincial_care_gives_the_metropolitan_a_specified_scope_of_oversight[where metropolitan=metropolitan and province=province and inside=inside and entrusted=entrustedRegion and oversees=oversees, OF commission scope] within by blast
 have member: "entrusted metropolitan (inhabitant parish)" using people area by blast
 note pastoral = the_work_of_episcopal_oversight_concerns_the_conduct_and_life_of_people_entrusted_to_the_bishop[where overseer=metropolitan and person="inhabitant parish" and entrusted=entrusted and owesOversight=owesOversight and watchesConduct=watchesConduct and watchesLife=watchesLife and fulfills=fulfills, OF member duty work]
 show ?thesis using area pastoral by blast
qed

lemma augustine_extends_recognition_from_the_separated_giver_to_the_distinct_recipient_who_returns:
  fixes minister recipient :: "'person"
    and separated returns retains needsRepetition :: "'person \<Rightarrow> bool"
    and administers licitlyGives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes different: "minister \<noteq> recipient"
    and rupture: "separated minister"
    and reception: "administers minister recipient"
    and peace: "returns recipient"
    and prohibition: "\<forall>x y. separated x \<longrightarrow> administers x y \<longrightarrow> \<not> licitlyGives x y"
    and transmission: "\<forall>x y. administers x y \<longrightarrow> retains y"
    and recognition: "\<forall>y. returns y \<longrightarrow> retains y \<longrightarrow> \<not> needsRepetition y"
  shows "(minister \<noteq> recipient \<and> \<not> licitlyGives minister recipient \<and> retains recipient \<and> \<not> needsRepetition recipient) \<and> \<not> (\<forall>x y. administers x y \<longrightarrow> \<not> licitlyGives x y \<longrightarrow> needsRepetition y)"
  using assms by metis

lemma agreement_that_a_recipient_is_wounded_does_not_decide_whether_the_minister_actually_conferred_orders:
  fixes succession :: "'case"
    and performedInForm badReception ministerOrdainedOutside validInThird validInFourth graceInThird graceInFourth :: "'case \<Rightarrow> bool"
  assumes form: "performedInForm succession"
    and participation: "badReception succession"
    and origin: "ministerOrdainedOutside succession"
    and third: "\<forall>x. performedInForm x \<longrightarrow> validInThird x"
    and obstacle: "\<forall>x. badReception x \<longrightarrow> \<not> graceInThird x"
    and fourth: "\<forall>x. ministerOrdainedOutside x \<longrightarrow> \<not> validInFourth x"
    and gift: "\<forall>x. graceInFourth x \<longrightarrow> validInFourth x"
  shows "(\<not> graceInThird succession \<and> \<not> graceInFourth succession) \<and> (validInThird succession \<and> \<not> validInFourth succession) \<and> \<not> (\<forall>x. (graceInThird x \<longleftrightarrow> graceInFourth x) \<longrightarrow> (validInThird x \<longleftrightarrow> validInFourth x))"
  using assms by metis

lemma the_fourth_schools_first_bishop_and_his_successor_disagree_with_unrestricted_transmission_of_the_power:
  fixes first successor :: "'minister"
    and ordainedInUnity outside canOrdain givesGrace :: "'minister \<Rightarrow> bool"
    and promotes :: "'minister \<Rightarrow> 'minister \<Rightarrow> bool"
  assumes insideFirst: "ordainedInUnity first"
    and separatedFirst: "outside first"
    and outsideOrigin: "\<not> ordainedInUnity successor"
    and separatedSuccessor: "outside successor"
    and retention: "\<forall>x. ordainedInUnity x \<longrightarrow> outside x \<longrightarrow> canOrdain x"
    and denial: "\<forall>x. \<not> ordainedInUnity x \<longrightarrow> outside x \<longrightarrow> \<not> canOrdain x"
    and grace: "\<forall>x. givesGrace x \<longrightarrow> canOrdain x"
    and succession: "promotes first successor"
  shows "(canOrdain first \<and> \<not> canOrdain successor \<and> \<not> givesGrace successor) \<and> \<not> (\<forall>x y. canOrdain x \<longrightarrow> promotes x y \<longrightarrow> canOrdain y)"
proof -
 note history = the_fourth_reconciliation_distinguishes_the_origin_of_the_ministers_own_ordination[where previous=first and later=successor and ordainedInUnity=ordainedInUnity and currentlyOutside=outside and canOrdain=canOrdain and confersOrdainingGrace=givesGrace, OF insideFirst separatedFirst outsideOrigin separatedSuccessor retention denial grace]
 show ?thesis using history succession by blast
qed

lemma the_subdeacons_service_can_meet_the_consecrated_vessel_criterion_outside_the_masters_restricted_apostolic_title:
  fixes deacon priest subdeacon :: "'grade"
    and apostolic early laterEstablished sacredBroadly sacredCanonically carriesConsecratedVessels sacredByObject :: "'grade \<Rightarrow> bool"
  assumes acts: "apostolic deacon"
    and paul: "apostolic priest"
    and first: "early deacon"
    and second: "early priest"
    and institution: "laterEstablished subdeacon"
    and later: "\<forall>g. laterEstablished g \<longrightarrow> \<not> early g"
    and common: "sacredBroadly subdeacon"
    and rule: "\<forall>g. sacredCanonically g \<longleftrightarrow> early g \<and> apostolic g"
    and vessels: "carriesConsecratedVessels subdeacon"
    and object: "\<forall>g. carriesConsecratedVessels g \<longrightarrow> sacredByObject g"
  shows "(sacredCanonically deacon \<and> sacredCanonically priest) \<and> (sacredBroadly subdeacon \<and> \<not> sacredCanonically subdeacon \<and> sacredByObject subdeacon) \<and> \<not> (\<forall>g. sacredCanonically g \<longleftrightarrow> sacredByObject g)"
proof -
 note names = the_later_institution_of_some_grades_and_apostolic_witness_for_two_explain_the_narrow_canonical_title[where deacon=deacon and presbyter=priest and subdeacon=subdeacon and apostolic=apostolic and early=early and laterEstablished=laterEstablished and sacredBroadly=sacredBroadly and sacredCanonically=sacredCanonically, OF acts paul first second institution later common rule]
 show ?thesis using names object vessels by blast
qed

lemma the_same_bread_and_chalice_can_be_distributed_and_consecrated_by_christ_without_making_the_two_acts_identical:
  fixes deacon priest christ :: "'minister"
    and offering :: "'gift"
    and distributes consecrates :: "'minister \<Rightarrow> 'gift \<Rightarrow> bool"
    and priestly :: "'minister \<Rightarrow> bool"
  assumes assistance: "distributes deacon offering"
    and ministerial: "\<not> priestly deacon"
    and priestAction: "consecrates priest offering"
    and proper: "\<forall>p g. consecrates p g \<longrightarrow> priestly p"
    and supper: "distributes christ offering \<and> consecrates christ offering"
  shows "(distributes christ offering \<and> consecrates christ offering) \<and> (distributes deacon offering \<and> \<not> consecrates deacon offering) \<and> christ \<noteq> deacon \<and> \<not> (\<forall>p g. distributes p g \<longleftrightarrow> consecrates p g)"
proof -
 note offices = the_levitical_precedent_distinguishes_distribution_in_service_from_the_priests_consecration[where deacon=deacon and priest=priest and offering=offering and distributes=distributes and consecrates=consecrates and priestly=priestly, OF assistance ministerial priestAction proper]
 show ?thesis using offices supper by metis
qed

lemma bringing_the_peoples_offering_and_presenting_it_to_the_priest_assign_different_ministries_at_the_same_altar:
  fixes collection presentation :: "'act"
    and concernsOffering fromPeople forPriest :: "'act \<Rightarrow> bool"
  assumes common: "concernsOffering collection \<and> concernsOffering presentation"
    and received: "fromPeople collection"
    and division: "\<not> forPriest collection"
    and presented: "forPriest presentation"
  shows "(concernsOffering collection \<and> fromPeople collection \<and> concernsOffering presentation \<and> forPriest presentation) \<and> collection \<noteq> presentation \<and> \<not> (\<forall>x. concernsOffering x \<longrightarrow> forPriest x)"
  using assms by metis

lemma an_epistle_can_be_assigned_to_the_deacon_in_a_list_of_duties_and_still_be_the_subdeacons_own_liturgical_reading:
  fixes deacon subdeacon :: "'grade"
    and gospel epistle :: "'reading"
    and properMayRead widerMayRead :: "'grade \<Rightarrow> 'reading \<Rightarrow> bool"
  assumes assignments: "properMayRead deacon gospel \<and> properMayRead subdeacon epistle"
    and allocation: "\<not> properMayRead deacon epistle"
    and higher: "\<forall>r. properMayRead subdeacon r \<longrightarrow> widerMayRead deacon r"
  shows "(properMayRead deacon gospel \<and> properMayRead subdeacon epistle \<and> widerMayRead deacon epistle) \<and> gospel \<noteq> epistle \<and> \<not> (\<forall>g r. widerMayRead g r \<longrightarrow> properMayRead g r)"
  using assms by metis

lemma the_prophetic_command_to_proclaim_supplies_a_pattern_for_readers_without_making_audibility_sufficient_for_the_office:
  fixes prophet lector novice :: "'speaker"
    and commissioned audible understands fit proclaims :: "'speaker \<Rightarrow> bool"
  assumes isaiah: "commissioned prophet"
    and raised: "\<forall>p. commissioned p \<longrightarrow> audible p"
    and message: "\<forall>p. commissioned p \<longrightarrow> proclaims p"
    and reader: "commissioned lector"
    and voice: "audible novice"
    and ignorance: "\<not> understands novice"
    and qualification: "\<forall>p. fit p \<longrightarrow> understands p"
  shows "(audible prophet \<and> proclaims prophet \<and> audible lector \<and> proclaims lector) \<and> (audible novice \<and> \<not> fit novice) \<and> \<not> (\<forall>x. audible x \<longrightarrow> fit x)"
proof -
 note example = entrusting_liturgical_reading_presupposes_understanding_as_well_as_utterance[where speaker=novice and utters=audible and understands=understands and fit=fit, OF voice ignorance qualification]
 show ?thesis using example isaiah reader raised message by blast
qed

lemma the_readers_interrogative_delivery_of_pauls_words_does_not_assert_that_god_accuses_those_he_justifies:
  fixes question statement :: "'delivery"
    and pauline :: "'words"
    and words :: "'delivery \<Rightarrow> 'words"
    and suppliesAffirmative faithful :: "'delivery \<Rightarrow> bool"
    and accusesElect :: "bool"
  assumes first: "words question = pauline"
    and second: "words statement = pauline"
    and negative: "\<not> suppliesAffirmative question"
    and assertion: "suppliesAffirmative statement"
    and intended: "\<not> accusesElect"
    and sense: "\<forall>d. faithful d \<longleftrightarrow> (suppliesAffirmative d \<longleftrightarrow> accusesElect)"
  shows "(words question = words statement \<and> faithful question \<and> \<not> faithful statement) \<and> question \<noteq> statement \<and> \<not> (\<forall>x y. words x = words y \<longrightarrow> (faithful x \<longleftrightarrow> faithful y))"
  using assms by metis

lemma the_two_wordings_of_the_charge_to_exorcists_agree_about_the_afflicted_but_differ_in_how_they_name_catechumens:
  fixes baptizedCase noviceCase ordinary :: "'recipient"
    and afflicted baptized catechumen lombardFormula canonicalFormula :: "'recipient \<Rightarrow> bool"
  assumes firstAffliction: "afflicted baptizedCase"
    and firstState: "baptized baptizedCase"
    and secondAffliction: "afflicted noviceCase"
    and secondState: "catechumen noviceCase"
    and testCase: "catechumen ordinary"
    and noAffliction: "\<not> afflicted ordinary"
    and short: "\<forall>p. lombardFormula p \<longleftrightarrow> (afflicted p \<or> catechumen p)"
    and long: "\<forall>p. canonicalFormula p \<longleftrightarrow> (afflicted p \<and> (baptized p \<or> catechumen p))"
  shows "(lombardFormula baptizedCase \<and> canonicalFormula baptizedCase \<and> lombardFormula noviceCase \<and> canonicalFormula noviceCase) \<and> (lombardFormula ordinary \<and> \<not> canonicalFormula ordinary) \<and> (\<forall>p. canonicalFormula p \<longrightarrow> lombardFormula p) \<and> \<not> (\<forall>p. lombardFormula p \<longrightarrow> canonicalFormula p)"
  using assms by metis

lemma the_change_in_which_office_is_called_archbishop_leaves_the_metropolitans_provincial_charge_identifiable:
  fixes earlier contemporary :: "'period"
    and archbishop :: "'name"
    and primate metropolitan :: "'office"
    and province :: "'place"
    and denotes :: "'period \<Rightarrow> 'name \<Rightarrow> 'office"
    and inside :: "'place \<Rightarrow> 'place \<Rightarrow> bool"
    and entrusted oversees :: "'office \<Rightarrow> 'place \<Rightarrow> bool"
  assumes distinct: "primate \<noteq> metropolitan"
    and oldUse: "denotes earlier archbishop = primate"
    and currentUse: "denotes contemporary archbishop = metropolitan"
    and commission: "entrusted metropolitan province"
    and scope: "\<forall>b r p. entrusted b r \<longrightarrow> inside p r \<longrightarrow> oversees b p"
  shows "(earlier \<noteq> contemporary \<and> denotes earlier archbishop \<noteq> denotes contemporary archbishop) \<and> (\<forall>p. inside p province \<longrightarrow> oversees (denotes contemporary archbishop) p) \<and> \<not> (\<forall>t. denotes t archbishop = metropolitan)"
proof -
 note care = provincial_care_gives_the_metropolitan_a_specified_scope_of_oversight[where metropolitan=metropolitan and province=province and inside=inside and entrusted=entrusted and oversees=oversees, OF commission scope]
 have diff: "denotes earlier archbishop \<noteq> denotes contemporary archbishop" using oldUse currentUse distinct by simp
 have periods: "earlier \<noteq> contemporary" using diff by blast
 have nowCare: "\<forall>p. inside p province \<longrightarrow> oversees (denotes contemporary archbishop) p" using currentUse care by simp
 show ?thesis using periods diff nowCare oldUse distinct by blast
qed

lemma the_metropolitans_confirmation_does_not_replace_the_three_assembled_bishops_or_the_absentees_assent_in_nicaeas_exceptional_case:
  fixes presentCount :: "'case \<Rightarrow> nat"
    and absentAssent ratified conforms :: "'case \<Rightarrow> bool"
  assumes procedure: "\<forall>x. conforms x \<longleftrightarrow> (3 \<le> presentCount x \<and> absentAssent x \<and> ratified x)"
  shows "(\<forall>x. ratified x \<longrightarrow> presentCount x < 3 \<longrightarrow> \<not> conforms x) \<and> (\<forall>x. 3 \<le> presentCount x \<longrightarrow> ratified x \<longrightarrow> (conforms x \<longleftrightarrow> absentAssent x)) \<and> (\<forall>x. 3 \<le> presentCount x \<longrightarrow> absentAssent x \<longrightarrow> (conforms x \<longleftrightarrow> ratified x))"
proof -
 show ?thesis using procedure by auto
qed

lemma the_poets_testimony_can_be_accepted_under_a_local_prophetic_title_without_numbering_him_among_the_prophets_of_god:
  fixes poet :: "'person"
    and line :: "'saying"
    and uttered endorsesAsTrue :: "'person \<Rightarrow> 'saying \<Rightarrow> bool"
    and apostle :: "'person"
    and calledLocalProphet prophetOfGod :: "'person \<Rightarrow> bool"
    and trueSaying :: "'saying \<Rightarrow> bool"
  assumes poem: "uttered poet line"
    and titleGiven: "calledLocalProphet poet"
    and acceptance: "endorsesAsTrue apostle line"
    and veracity: "\<forall>s. endorsesAsTrue apostle s \<longrightarrow> trueSaying s"
    and classification: "\<not> prophetOfGod poet"
  shows "(calledLocalProphet poet \<and> trueSaying line) \<and> (\<exists>p s. uttered p s \<and> trueSaying s \<and> \<not> prophetOfGod p) \<and> \<not> (\<forall>p. calledLocalProphet p \<longrightarrow> prophetOfGod p) \<and> \<not> (\<forall>p s. uttered p s \<longrightarrow> endorsesAsTrue apostle s \<longrightarrow> prophetOfGod p)"
  using assms by metis

end
