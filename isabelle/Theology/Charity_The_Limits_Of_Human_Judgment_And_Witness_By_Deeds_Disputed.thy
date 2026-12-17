theory Charity_The_Limits_Of_Human_Judgment_And_Witness_By_Deeds_Disputed
  imports The_Witness_Of_The_Innocents_And_The_Virtues_Of_Testimony_Disputed
begin

lemma the_argument_from_a_precept_to_the_exclusion_of_perfection_requires_a_strict_division_between_counsel_and_precept:
  fixes obligatory belongsToPerfection :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "obligatory witness"
    "\<forall> a. obligatory a \<longrightarrow> \<not> belongsToPerfection a"
  shows "\<not> belongsToPerfection witness"
  using assms by blast

lemma the_ranking_by_what_is_offered_requires_treating_the_two_offerings_as_exhaustively_distinct:
  fixes offersWill offersBodyOnly :: "'a \<Rightarrow> bool"
    and higherThan :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and obedience witness :: "'a"
  assumes "offersWill obedience \<and> offersBodyOnly witness"
    "\<forall> a b. offersWill a \<longrightarrow> offersBodyOnly b \<longrightarrow> higherThan a b"
  shows "higherThan obedience witness"
  using assms by blast

lemma the_objections_comparison_with_teaching_ranks_acts_by_the_breadth_of_their_direct_benefit:
  fixes benefitsMore ranksHigher :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and teaching testimony :: "'a"
  assumes "benefitsMore teaching testimony"
    "\<forall> a b. benefitsMore a b \<longrightarrow> ranksHigher a b"
  shows "ranksHigher teaching testimony"
  using assms by blast

lemma augustines_comparison_with_virginity_leaves_open_the_distinct_worth_of_martyrdom_as_a_sign_of_charity:
  fixes enduresDeath expressesGreatCharity excellentAsSign :: "'a \<Rightarrow> bool"
    and testimony :: "'a"
  assumes "enduresDeath testimony"
    "expressesGreatCharity testimony"
    "\<forall> a. expressesGreatCharity a \<longrightarrow> excellentAsSign a"
  shows "\<exists> a. enduresDeath a \<and> excellentAsSign a"
  by (rule the_value_of_martyrdom_as_a_sign_depends_on_the_charity_it_expresses[where testimony=testimony and expressesGreatCharity=expressesGreatCharity]) (use assms in auto)+

lemma an_act_can_be_counseled_in_one_circumstance_and_required_in_another:
  fixes counseled required :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and act :: "'a"
    and first second :: "'c"
  assumes "counseled act first"
    "required act second"
  shows "\<not> (\<forall> a. (\<exists> c. required a c) \<longrightarrow> \<not> (\<exists> c. counseled a c))"
  using assms by blast

lemma the_obedience_attributed_to_christ_in_philippians_refutes_the_assumption_that_suffering_and_obedience_exclude_each_other:
  fixes enduresToDeath obedientToGod :: "'a \<Rightarrow> bool"
    and christAct :: "'a"
  assumes "enduresToDeath christAct"
    "obedientToGod christAct"
  shows "\<not> (\<forall> a. enduresToDeath a \<longrightarrow> \<not> obedientToGod a)"
  using assms by blast

lemma preeminence_as_a_sign_of_charity_does_not_require_preeminence_under_the_comparison_of_eliciting_virtues:
  fixes higherInImmediateBenefit greaterAsSign :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and teaching witness :: "'a"
  assumes "higherInImmediateBenefit teaching witness"
    "greaterAsSign witness teaching"
    "\<forall> a b. greaterAsSign a b \<longrightarrow> \<not> greaterAsSign b a"
  shows "\<not> (\<forall> a b. higherInImmediateBenefit a b \<longrightarrow> greaterAsSign a b)"
  using assms by blast

lemma the_peaceful_witness_in_jerome_and_gregory_challenges_a_universal_requirement_attached_to_every_use_of_martyrdom:
  fixes calledMartyrdom externallyPersecuted :: "'a \<Rightarrow> bool"
    and peaceful :: "'a"
  assumes "calledMartyrdom peaceful"
    "\<not> externallyPersecuted peaceful"
  shows "\<not> (\<forall> a. calledMartyrdom a \<longrightarrow> externallyPersecuted a)"
  using assms by blast

lemma the_objection_about_lucy_ranks_testimony_by_the_good_held_dear_to_the_witness:
  fixes heldHigher strongerPublicSign :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and integrity life :: "'g"
  assumes "heldHigher integrity life"
    "\<forall> g h. heldHigher g h \<longrightarrow> strongerPublicSign g h"
  shows "strongerPublicSign integrity life"
  using assms by blast

lemma hebrews_on_enduring_loss_establishes_a_wider_class_of_faithful_witness_than_a_class_limited_to_death:
  fixes witnessInHardship lifeLost :: "'a \<Rightarrow> bool"
    and deprivation :: "'a"
  assumes "witnessInHardship deprivation"
    "\<not> lifeLost deprivation"
  shows "\<not> (\<forall> a. witnessInHardship a \<longrightarrow> lifeLost a)"
  using assms by blast

lemma merit_during_life_does_not_by_itself_settle_what_completes_a_description_of_the_witness:
  fixes actTime endOfLife :: "nat"
  assumes "actTime \<le> endOfLife"
  shows "\<not> endOfLife < actTime"
  using assms by arith

lemma maximuss_description_of_completed_witness_distinguishes_it_from_the_witness_of_someone_still_living:
  fixes completeMartyrdom lifeLost survives :: "'a \<Rightarrow> bool"
    and testimony :: "'a"
  assumes "\<forall> a. completeMartyrdom a \<longrightarrow> lifeLost a"
    "survives testimony"
    "\<forall> a. survives a \<longrightarrow> \<not> lifeLost a"
  shows "\<not> completeMartyrdom testimony"
  by (rule a_surviving_witness_does_not_meet_the_articles_strict_sense_of_martyrdom[where lifeLost=lifeLost and survives=survives]) (use assms in auto)+

lemma an_analogical_application_of_martyrdom_can_extend_beyond_the_strict_sense:
  fixes analogical strict meetsCondition :: "'a \<Rightarrow> bool"
    and peaceful :: "'a"
  assumes "analogical peaceful"
    "\<not> meetsCondition peaceful"
    "\<forall> a. strict a \<longrightarrow> meetsCondition a"
  shows "analogical peaceful \<and> \<not> strict peaceful"
  using assms by blast

lemma the_public_evidence_of_an_injury_cannot_establish_a_verdict_about_the_hidden_intention_of_its_victim:
  fixes outwardAppearance sufficientEvidence warrantedCondemnation :: "'c \<Rightarrow> bool"
    and report :: "'c"
  assumes "outwardAppearance report"
    "\<forall> c. outwardAppearance c \<longrightarrow> \<not> sufficientEvidence c"
    "\<forall> c. warrantedCondemnation c \<longrightarrow> sufficientEvidence c"
  shows "\<not> warrantedCondemnation report"
  by (rule matthews_warning_against_rash_judgment_can_prohibit_a_verdict_about_a_hidden_intention_on_slender_evidence[where slightOnly=outwardAppearance and sufficientEvidence=sufficientEvidence]) (use assms in auto)+

lemma the_form_of_persecution_and_its_eventual_outcome_are_distinct_questions_in_classifying_a_witness:
  fixes detention deathFollows :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "detention first \<and> deathFollows first"
    "detention second \<and> \<not> deathFollows second"
  shows "(\<exists> a. detention a \<and> deathFollows a) \<and> \<not> (\<forall> a. detention a \<longrightarrow> deathFollows a)"
  using assms by blast

lemma the_meritorious_endurance_can_precede_the_event_that_completes_the_outward_testimony:
  fixes start endpoint :: "nat"
  assumes "start < endpoint"
  shows "\<exists> t. start \<le> t \<and> t < endpoint"
  using assms by auto

lemma the_restriction_to_verbal_profession_requires_a_narrow_reading_of_suffering_as_a_christian_in_first_peter:
  fixes witnessForChrist suffersAsChristian verbalProfession :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. witnessForChrist a \<longrightarrow> suffersAsChristian a"
    "\<forall> a. suffersAsChristian a \<longrightarrow> verbalProfession a"
  shows "\<forall> a. witnessForChrist a \<longrightarrow> verbalProfession a"
  using assms by blast

lemma geometrical_truth_exposes_the_excess_breadth_of_defining_martyrdom_as_testimony_to_any_truth:
  fixes trueStatement directGroundOfWitness :: "'t \<Rightarrow> bool"
    and geometrical :: "'t"
  assumes "trueStatement geometrical"
    "\<not> directGroundOfWitness geometrical"
  shows "\<not> (\<forall> t. trueStatement t \<longrightarrow> directGroundOfWitness t)"
  using assms by blast

lemma the_objection_from_civic_service_treats_its_human_end_as_sufficient_for_religious_commemoration:
  fixes servesCommonGood commemoratedAsMartyrdom :: "'a \<Rightarrow> bool"
    and civic :: "'a"
  assumes "servesCommonGood civic"
    "\<not> commemoratedAsMartyrdom civic"
  shows "\<not> (\<forall> a. servesCommonGood a \<longrightarrow> commemoratedAsMartyrdom a)"
  using assms by blast

lemma matthew_on_persecution_for_justice_allows_a_just_deed_to_profess_faith_without_a_verbal_creedal_demand:
  fixes standsForJustice expressesFaith explicitCreedalDemand :: "'a \<Rightarrow> bool"
    and johnsWitness :: "'a"
  assumes "standsForJustice johnsWitness"
    "\<forall> a. standsForJustice a \<longrightarrow> expressesFaith a"
    "\<not> explicitCreedalDemand johnsWitness"
  shows "\<exists> a. expressesFaith a \<and> \<not> explicitCreedalDemand a"
  by (rule witness_by_a_just_deed_can_express_faith_without_a_verbal_denial_being_demanded[where standsForJustice=standsForJustice and testimony=johnsWitness]) (use assms in auto)+

lemma romans_and_galatians_extend_profession_of_faith_to_a_good_deed_or_refusal_of_wrong_for_christs_sake:
  fixes doesGoodForChrist avoidsWrongForChrist expressesFaith :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. doesGoodForChrist a \<longrightarrow> expressesFaith a"
    "\<forall> a. avoidsWrongForChrist a \<longrightarrow> expressesFaith a"
  shows "\<forall> a. doesGoodForChrist a \<or> avoidsWrongForChrist a \<longrightarrow> expressesFaith a"
  using assms by blast

lemma refusal_to_lie_about_a_geometrical_proposition_has_a_distinct_moral_ground_from_the_geometry_itself:
  fixes lies hasDueSignification goodAct refusalForDivineLaw groundsWitness :: "'a \<Rightarrow> bool"
    and proposedStatement refusal :: "'a"
  assumes "\<forall> a. lies a \<longrightarrow> \<not> hasDueSignification a"
    "\<forall> a. goodAct a \<longrightarrow> hasDueSignification a"
    "lies proposedStatement"
    "refusalForDivineLaw refusal"
    "\<forall> a. refusalForDivineLaw a \<longrightarrow> groundsWitness a"
  shows "\<not> goodAct proposedStatement \<and> groundsWitness refusal"
proof -
  have norm: "\<forall>a. lies a \<longrightarrow> \<not> goodAct a"
    by (rule a_good_purpose_cannot_supply_a_missing_due_object[where lies=lies and hasDueSignification=hasDueSignification and goodAct=goodAct, OF assms(1) assms(2)])
  have first: "\<not> goodAct proposedStatement" using norm assms(3) by blast
  have second: "groundsWitness refusal" using assms(4,5) by blast
  from first second show ?thesis by (rule conjI)
qed

lemma a_civic_good_can_acquire_a_distinct_religious_description_from_the_end_to_which_it_is_referred:
  fixes civic :: "'a \<Rightarrow> bool"
    and directs moralFormFrom :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and divineEnd :: "'e"
  assumes "civic act"
    "directs act divineEnd"
    "\<forall> a e. directs a e \<longrightarrow> moralFormFrom a e"
  shows "civic act \<and> (\<exists> e. directs act e \<and> moralFormFrom act e)"
proof
  show "civic act" by (rule assms(1))
  show "\<exists>e. directs act e \<and> moralFormFrom act e" by (rule the_final_end_gives_form_to_acts_of_other_virtues[where directs=directs and moralFormFrom=moralFormFrom and act=act and finalGood=divineEnd, OF assms(2) assms(3)])
qed

end
