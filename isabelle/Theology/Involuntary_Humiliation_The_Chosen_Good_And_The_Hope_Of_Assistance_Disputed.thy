theory Involuntary_Humiliation_The_Chosen_Good_And_The_Hope_Of_Assistance_Disputed
  imports Concrete_Predication Modesty_The_Common_Name_Of_Measure_And_Its_Four_Fields_Disputed
begin

lemma the_psalm_episode_of_being_brought_low_can_be_a_suffering_without_an_act_of_virtue:
  fixes broughtLow chosen humbleAct :: "'a \<Rightarrow> bool"
    and captivity :: "'a"
  assumes "broughtLow captivity"
    "\<not> chosen captivity"
    "\<forall> a. humbleAct a \<longrightarrow> chosen a"
  shows "\<exists> a. broughtLow a \<and> \<not> humbleAct a"
  using assms by blast

lemma sirachs_wicked_self_abasement_blocks_a_universal_inference_from_humble_appearance_to_virtue:
  fixes selfAbasement seeksGlory genuineHumility :: "'a \<Rightarrow> bool"
    and display :: "'a"
  assumes "selfAbasement display"
    "seeksGlory display"
    "\<forall> a. genuineHumility a \<longrightarrow> \<not> seeksGlory a"
  shows "\<not> (\<forall> a. selfAbasement a \<longrightarrow> genuineHumility a)"
  using assms by blast

lemma humility_and_magnanimity_can_regulate_the_same_proportionate_undertaking_from_different_sides:
  fixes checksExcess resistsDespair fits :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "checksExcess undertaking"
    "resistsDespair undertaking"
    "fits undertaking"
  shows "\<exists> a. fits a \<and> checksExcess a \<and> resistsDespair a"
  by (rule humility_and_magnanimity_can_concur_on_the_same_due_undertaking[where checksPresumption=checksExcess and resistsDespair=resistsDespair and fitsCapacity=fits and undertaking=undertaking, OF assms])

lemma perfection_appropriate_to_a_human_state_does_not_imply_perfection_without_limit:
  fixes perfectInState dependsOnGod absolutelyPerfect :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "perfectInState person"
    "dependsOnGod person"
    "\<forall> p. absolutelyPerfect p \<longrightarrow> \<not> dependsOnGod p"
  shows "\<exists> p. perfectInState p \<and> \<not> absolutelyPerfect p"
  using assms by blast

lemma absence_from_a_catalogue_of_civic_virtues_only_excludes_humility_if_the_catalogue_is_exhaustive_for_every_moral_relation:
  fixes listed moralVirtue :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "\<not> listed humility"
    "\<forall> v. moralVirtue v \<longrightarrow> listed v"
  shows "\<not> moralVirtue humility"
  using assms by blast

lemma origens_reading_connects_marys_humility_with_the_virtue_christ_presents_for_imitation:
  fixes commendedInLuke proposedForImitation virtue :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "commendedInLuke humility"
    "proposedForImitation humility"
    "\<forall> v. commendedInLuke v \<longrightarrow> proposedForImitation v \<longrightarrow> virtue v"
  shows "virtue humility"
  using assms by blast

lemma abrahams_description_of_himself_as_dust_and_ashes_illustrates_voluntary_truthful_lowliness:
  fixes acknowledgesLimits freelySpeaks disregardsDignity :: "'p \<Rightarrow> bool"
    and abraham :: "'p"
  assumes "acknowledgesLimits abraham"
    "freelySpeaks abraham"
    "\<not> disregardsDignity abraham"
  shows "\<exists> p. acknowledgesLimits p \<and> freelySpeaks p \<and> \<not> disregardsDignity p"
  using assms by blast

lemma outwardly_similar_acts_of_self_abasement_can_differ_by_the_inward_end_that_is_chosen:
  fixes sign :: "'a \<Rightarrow> 's"
    and chosenEnd :: "'a \<Rightarrow> 'g"
    and feigned sincere :: "'a"
  assumes "sign feigned = sign sincere"
    "chosenEnd feigned \<noteq> chosenEnd sincere"
  shows "\<not> (\<forall> a b. sign a = sign b \<longrightarrow> chosenEnd a = chosenEnd b)"
  using assms by blast

lemma a_single_rational_measure_can_check_both_overreaching_and_refusal_of_a_due_good:
  fixes actual due :: "nat"
  assumes "actual = due"
  shows "\<not> actual < due \<and> \<not> due < actual"
  by (rule agreement_with_measure[THEN iffD1, OF assms])

lemma predicating_humility_of_christ_through_the_assumed_nature_does_not_predicate_subjection_of_the_divine_nature:
  fixes son :: "'h"
    and human divine :: "'n"
    and humbleByNature :: "'n \<Rightarrow> bool"
    and grounded :: "'h \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "grounded son human"
    "\<forall> n. humbleByNature n \<longrightarrow> n = human"
    "divine \<noteq> human"
  shows "(\<exists> n. grounded son n) \<and> \<not> humbleByNature divine"
proof -
  have exclusive: "\<And>n. humbleByNature n \<Longrightarrow> n = human" using assms(2) by blast
  show ?thesis by (rule an_exclusive_property_does_not_pass_between_abstract_natures[where son=son and human=human and divine=divine and in_nature=humbleByNature and grounded=grounded, OF assms(1) exclusive assms(3)])
qed

lemma the_civic_regulation_of_human_subordination_does_not_exhaust_the_distinct_relation_to_god:
  fixes human :: "'p \<Rightarrow> bool"
    and subjectTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person god :: "'p"
  assumes "human person"
    "\<not> human god"
    "subjectTo person god"
  shows "\<exists> p q. human p \<and> subjectTo p q \<and> \<not> human q"
  using assms by blast

lemma the_eye_as_a_sign_of_pride_does_not_locate_the_essence_of_the_opposed_virtue_in_cognition:
  fixes expressesPride actOfKnowing :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "expressesPride gesture"
    "\<not> actOfKnowing gesture"
  shows "\<not> (\<forall> a. expressesPride a \<longrightarrow> actOfKnowing a)"
  using assms by blast

lemma pauls_call_to_seek_the_better_gifts_only_conflicts_with_humility_if_humility_prohibits_every_great_aspiration:
  fixes seeksGreater claimsUnaided opposedByHumility :: "'a \<Rightarrow> bool"
    and aspiration :: "'a"
  assumes "seeksGreater aspiration"
    "\<not> claimsUnaided aspiration"
    "\<forall> a. opposedByHumility a \<longrightarrow> claimsUnaided a"
  shows "\<not> (\<forall> a. seeksGreater a \<longrightarrow> opposedByHumility a)"
  using assms by blast

lemma the_fortitude_analogy_requires_opposite_movements_to_be_regulated_for_the_same_formal_reason:
  fixes ground :: "'v \<Rightarrow> 'g"
    and humility magnanimity :: "'v"
  assumes "ground humility \<noteq> ground magnanimity"
  shows "humility \<noteq> magnanimity"
  using assms by metis

lemma moderation_of_outward_expense_can_express_an_inward_restraint_of_boasting:
  fixes outward measuredPurpose showsModeration :: "'a \<Rightarrow> bool"
    and occasion :: "'a"
  assumes "outward occasion"
    "measuredPurpose occasion"
    "\<forall> a. outward a \<longrightarrow> measuredPurpose a \<longrightarrow> showsModeration a"
  shows "\<exists> a. outward a \<and> measuredPurpose a \<and> showsModeration a"
  using assms by blast

lemma the_choice_in_the_psalm_cited_by_the_penitential_author_is_appetitive_while_informed_by_judgment:
  fixes chosen movesToGood orderedByReason appetitive rationalForm :: "'a \<Rightarrow> bool"
    and preference :: "'a"
  assumes "\<forall> a. chosen a \<longrightarrow> movesToGood a \<and> orderedByReason a"
    "\<forall> a. movesToGood a \<longrightarrow> appetitive a"
    "\<forall> a. orderedByReason a \<longrightarrow> rationalForm a"
    "chosen preference"
  shows "appetitive preference \<and> rationalForm preference"
  by (rule choice_is_appetite_informed_by_reason[where chosen=chosen and movesToGood=movesToGood and orderedByJudgment=orderedByReason and appetitive=appetitive and rationalForm=rationalForm and a=preference, OF assms])

lemma a_lowered_gaze_can_signify_reverence_without_being_the_inward_movement_it_signifies:
  fixes signifies :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and speech gesture :: "'a"
    and person :: "'p"
  assumes "signifies speech person"
    "signifies gesture person"
    "speech \<noteq> gesture"
  shows "\<exists> a b p. signifies a p \<and> signifies b p \<and> a \<noteq> b"
  by (rule a_disposition_can_be_manifested_by_different_outward_signs[where signifiesHumilityOf=signifies and words=speech and gesture=gesture and monk=person, OF assms])

lemma confidence_in_promised_assistance_explains_an_aspiration_that_need_not_rest_on_a_claim_of_personal_sufficiency:
  fixes trustsPromise hopes confident :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "trustsPromise person"
    "\<forall> p. trustsPromise p \<longrightarrow> hopes p"
    "\<forall> p. hopes p \<longrightarrow> confident p"
  shows "confident person"
  by (rule credible_promised_assistance_can_strengthen_hope[where trustsPromisedHelp=trustsPromise and firmlyHopes=hopes and confident=confident and person=person, OF assms])

lemma reverence_for_the_giver_and_steadfastness_in_pursuing_a_due_good_explain_distinct_acts:
  fixes motive :: "'v \<Rightarrow> 'g"
    and regulates :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and humility magnanimity :: "'v"
    and task :: "'a"
  assumes "regulates humility task"
    "regulates magnanimity task"
    "motive humility \<noteq> motive magnanimity"
  shows "\<exists> v w. regulates v task \<and> regulates w task \<and> v \<noteq> w"
  using assms by metis

lemma restricting_ostentatious_display_can_be_a_secondary_effect_of_humilitys_immediate_work:
  fixes checkedBoasting seeksDistinction ostentatiousDisplay :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "checkedBoasting person"
    "\<forall> p. checkedBoasting p \<longrightarrow> \<not> seeksDistinction p"
    "\<forall> p. ostentatiousDisplay p \<longrightarrow> seeksDistinction p"
  shows "\<not> ostentatiousDisplay person"
  using assms by blast

end
