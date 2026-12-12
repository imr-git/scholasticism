theory Charity_As_Form_Disputed
  imports Friendship_And_Participation_Disputed Charity_And_The_Wills_Own_Act The_Power_That_Does_Not_Separate_And_The_Virtue_Of_Charity
begin

lemma the_objection_from_god_and_neighbor_requires_equal_specifying_status_for_both_recipients:
  fixes kindOfLove :: "'g \<Rightarrow> 'k"
    and god neighbor :: "'g"
  assumes "god \<noteq> neighbor"
    "\<forall> x y. kindOfLove x = kindOfLove y \<longrightarrow> x = y"
  shows "kindOfLove god \<noteq> kindOfLove neighbor"
  using assms by blast

lemma many_benefits_would_multiply_the_kind_of_love_only_if_every_inducing_reason_were_its_formal_object:
  fixes kind :: "'r \<Rightarrow> 'k"
    and firstBenefit secondBenefit :: "'r"
  assumes "firstBenefit \<noteq> secondBenefit"
    "\<forall> x y. kind x = kind y \<longrightarrow> x = y"
  shows "kind firstBenefit \<noteq> kind secondBenefit"
  using assms by blast

lemma the_aristotelian_comparison_needs_distinct_kinds_of_friendship_to_remain_distinct_as_charity:
  fixes humanKind charitableKind :: "'r \<Rightarrow> 'k"
    and first second :: "'r"
  assumes "humanKind first \<noteq> humanKind second"
    "\<forall> x y. charitableKind x = charitableKind y \<longrightarrow> humanKind x = humanKind y"
  shows "charitableKind first \<noteq> charitableKind second"
  using assms by blast

lemma the_analogy_with_one_faith_derives_unity_from_one_formal_object:
  fixes ground :: "'a \<Rightarrow> 'g"
    and kind :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
    and divineGoodness :: "'g"
  assumes "ground first = divineGoodness"
    "ground second = divineGoodness"
    "\<forall> x y. ground x = ground y \<longrightarrow> kind x = kind y"
  shows "kind first = kind second"
  using assms by metis

lemma loving_a_neighbor_for_gods_sake_can_share_a_principal_ground_with_love_directed_to_god:
  fixes recipient ground :: "'a \<Rightarrow> 'g"
    and divineLove neighborLove :: "'a"
    and god neighbor :: "'g"
  assumes "recipient divineLove = god"
    "recipient neighborLove = neighbor"
    "god \<noteq> neighbor"
    "ground divineLove = god"
    "ground neighborLove = god"
  shows "recipient divineLove \<noteq> recipient neighborLove \<and> ground divineLove = ground neighborLove"
  using assms by metis

lemma different_benefits_can_induce_love_under_one_principal_reason:
  fixes refersTo :: "'r \<Rightarrow> 'g"
    and first second :: "'r"
    and goodness :: "'g"
  assumes "first \<noteq> second"
    "refersTo first = goodness"
    "refersTo second = goodness"
  shows "\<not> (\<forall> x y. refersTo x = refersTo y \<longrightarrow> x = y)"
  using assms by metis

lemma the_common_end_and_fellowship_test_limits_the_human_friendship_analogy:
  fixes ultimate :: "'f \<Rightarrow> 'e"
    and fellowship :: "'f \<Rightarrow> 'c"
    and kind :: "'f \<Rightarrow> 'k"
    and first second :: "'f"
  assumes "ultimate first = ultimate second"
    "fellowship first = fellowship second"
    "\<forall> x y. ultimate x = ultimate y \<longrightarrow> fellowship x = fellowship y \<longrightarrow> kind x = kind y"
  shows "kind first = kind second"
  using assms by (rule a_common_end_and_fellowship_leave_one_species_of_charity)

lemma the_ranking_by_faculty_requires_the_order_of_faculties_to_transfer_to_every_act_of_their_virtues:
  fixes facultyOf :: "'v \<Rightarrow> 'p"
    and higherPower :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and higherVirtue :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and faith charity :: "'v"
    and intellect will :: "'p"
  assumes "higherPower intellect will"
    "facultyOf faith = intellect"
    "facultyOf charity = will"
    "\<forall> v w. higherPower (facultyOf v) (facultyOf w) \<longrightarrow> higherVirtue v w"
  shows "higherVirtue faith charity"
  using assms by metis

lemma the_inference_from_faith_working_through_love_depends_on_an_instrumental_reading_of_through:
  fixes worksThrough usesInstrument outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and faith love :: "'v"
  assumes "worksThrough faith love"
    "\<forall> x y. worksThrough x y \<longrightarrow> usesInstrument x y"
    "\<forall> x y. usesInstrument x y \<longrightarrow> outranks x y"
  shows "outranks faith love"
  using assms by blast

lemma the_appeal_to_arduousness_requires_every_added_description_of_an_object_to_increase_the_virtues_perfection:
  fixes addsDescriptionTo outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and hope charity :: "'v"
  assumes "addsDescriptionTo hope charity"
    "\<forall> x y. addsDescriptionTo x y \<longrightarrow> outranks x y"
  shows "outranks hope charity"
  using assms by blast

lemma pauls_comparative_in_first_corinthians_ranks_charity_above_the_other_two_members_of_the_triad:
  fixes inTriad :: "'v \<Rightarrow> bool"
    and outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity faith hope :: "'v"
  assumes "inTriad faith \<and> inTriad hope"
    "faith \<noteq> charity \<and> hope \<noteq> charity"
    "\<forall> v. inTriad v \<longrightarrow> v \<noteq> charity \<longrightarrow> outranks charity v"
  shows "outranks charity faith \<and> outranks charity hope"
  using assms by blast

lemma the_ranking_of_loving_and_knowing_depends_on_whether_the_object_exceeds_the_recipient:
  fixes higherThanSoul excelsItsReceivedLikeness lovingOutranksKnowing :: "'g \<Rightarrow> bool"
    and god :: "'g"
  assumes "higherThanSoul god"
    "\<forall> g. higherThanSoul g \<longrightarrow> excelsItsReceivedLikeness g"
    "\<forall> g. excelsItsReceivedLikeness g \<longrightarrow> lovingOutranksKnowing g"
  shows "lovingOutranksKnowing god"
  using assms by blast

lemma the_formal_role_of_love_in_galatians_does_not_entail_an_instrumental_role:
  fixes worksThrough asFormOf instrumentUsedBy :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and faith love :: "'v"
  assumes "worksThrough faith love"
    "asFormOf love faith"
    "\<forall> x y. asFormOf x y \<longrightarrow> \<not> instrumentUsedBy x y"
  shows "\<not> (\<forall> x y. worksThrough x y \<longrightarrow> instrumentUsedBy y x)"
  using assms by blast

lemma union_with_the_same_good_can_be_ranked_above_tendency_to_the_good_still_distant:
  fixes reachesFor unitedTo :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and outranks :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and hope charity :: "'a"
    and good :: "'g"
  assumes "reachesFor hope good"
    "unitedTo charity good"
    "\<forall> x y g. unitedTo x g \<longrightarrow> reachesFor y g \<longrightarrow> outranks x y"
  shows "outranks charity hope"
  using assms by blast

lemma feeding_or_clothing_someone_can_supply_an_instance_of_a_good_kind_of_act_without_charity:
  fixes hasCharity :: "'p \<Rightarrow> bool"
    and doesAct :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and goodInKind :: "'a \<Rightarrow> bool"
    and person :: "'p"
    and feeding :: "'a"
  assumes "\<not> hasCharity person"
    "doesAct person feeding"
    "goodInKind feeding"
  shows "\<exists> p a. \<not> hasCharity p \<and> doesAct p a \<and> goodInKind a"
  using assms by blast

lemma a_right_judgment_without_professed_faith_exhibits_a_particular_good_in_someone_lacking_charity_on_the_cited_premise:
  fixes faith charity judgesRightly :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> faith person"
    "\<forall> p. charity p \<longrightarrow> faith p"
    "judgesRightly person"
  shows "\<exists> p. judgesRightly p \<and> \<not> charity p"
  using assms by blast

lemma art_and_knowledge_supply_examples_if_virtue_is_used_for_a_particular_intellectual_excellence:
  fixes possessesArt intellectualExcellence hasCharity :: "'p \<Rightarrow> bool"
    and artisan :: "'p"
  assumes "possessesArt artisan"
    "\<forall> p. possessesArt p \<longrightarrow> intellectualExcellence p"
    "\<not> hasCharity artisan"
  shows "\<exists> p. intellectualExcellence p \<and> \<not> hasCharity p"
  using assms by blast

lemma the_pauline_example_distinguishes_the_benefit_of_almsgiving_to_its_recipient_from_its_profiting_the_giver_toward_the_end:
  fixes almsgiving benefitsGiverAtEnd perfectVirtueAct :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "almsgiving gift"
    "\<not> benefitsGiverAtEnd gift"
    "\<forall> a. perfectVirtueAct a \<longrightarrow> benefitsGiverAtEnd a"
  shows "\<exists> a. almsgiving a \<and> \<not> perfectVirtueAct a"
  using assms by blast

lemma a_good_deed_of_someone_lacking_charity_can_preserve_a_particular_good_without_perfect_order_to_the_end:
  fixes attainsParticularGood orderedToEnd perfectlyGood :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "attainsParticularGood deed"
    "\<not> orderedToEnd deed"
    "\<forall> a. perfectlyGood a \<longrightarrow> orderedToEnd a"
  shows "attainsParticularGood deed \<and> \<not> perfectlyGood deed"
  using assms by (rule a_genuine_particular_good_can_fall_short_of_perfection)

lemma the_analogy_with_science_restricts_full_excellence_through_the_principle_that_orders_the_particular_judgments:
  fixes hasRightOrderingPrinciple excellentWithoutQualification successfulParticularJudgment :: "'d \<Rightarrow> bool"
    and practice :: "'d"
  assumes "successfulParticularJudgment practice"
    "\<not> hasRightOrderingPrinciple practice"
    "\<forall> d. excellentWithoutQualification d \<longrightarrow> hasRightOrderingPrinciple d"
  shows "successfulParticularJudgment practice \<and> \<not> excellentWithoutQualification practice"
  using assms by blast

lemma competence_in_an_art_can_be_measured_by_its_particular_end_without_supplying_the_end_of_a_whole_life:
  fixes competentInArt lifeWellOrdered :: "'p \<Rightarrow> bool"
    and artisan :: "'p"
  assumes "competentInArt artisan"
    "\<not> lifeWellOrdered artisan"
  shows "\<not> (\<forall> p. competentInArt p \<longrightarrow> lifeWellOrdered p)"
  using assms by blast

lemma excluding_essential_and_exemplary_form_exhausts_the_options_only_under_the_twofold_division:
  fixes form essential exemplar :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "\<forall> h. form h \<longrightarrow> essential h \<or> exemplar h"
    "\<not> essential charity \<and> \<not> exemplar charity"
  shows "\<not> form charity"
  using assms by blast

lemma the_root_image_excludes_form_only_if_its_material_role_is_what_the_transfer_preserves:
  fixes calledRoot materialOnly formsActs :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "calledRoot charity"
    "\<forall> h. calledRoot h \<longrightarrow> materialOnly h"
    "\<forall> h. materialOnly h \<longrightarrow> \<not> formsActs h"
  shows "\<not> formsActs charity"
  using assms by blast

lemma the_causal_distinction_would_exclude_form_if_final_and_formal_were_being_predicated_in_one_unqualified_respect:
  fixes namedEnd namedForm :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "namedEnd charity"
    "\<forall> h. namedEnd h \<longrightarrow> \<not> namedForm h"
  shows "\<not> namedForm charity"
  using assms by blast

lemma ambroses_attribution_calls_for_a_sense_of_form_fitting_the_other_virtues:
  fixes calledFormUnder :: "'h \<Rightarrow> 'r \<Rightarrow> bool"
    and charity :: "'h"
    and citedSense :: "'r"
  assumes "calledFormUnder charity citedSense"
  shows "\<exists> r. calledFormUnder charity r"
  using assms by blast

lemma the_reply_to_the_twofold_division_locates_the_formal_effect_in_ordering_an_act_to_the_final_end:
  fixes directs hasMoralFormFrom :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and finalGood :: "'e"
  assumes "directs act finalGood"
    "\<forall> a e. directs a e \<longrightarrow> hasMoralFormFrom a e"
  shows "\<exists> e. directs act e \<and> hasMoralFormFrom act e"
  using assms by (rule the_final_end_gives_form_to_acts_of_other_virtues)

lemma a_root_can_name_a_supporting_source_without_transferring_its_being_a_material_part:
  fixes sustains namedAsRoot materialPart :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "sustains charity"
    "\<forall> h. sustains h \<longrightarrow> namedAsRoot h"
    "\<not> materialPart charity"
  shows "\<not> (\<forall> h. namedAsRoot h \<longrightarrow> materialPart h)"
  using assms by blast

lemma charity_can_direct_multiple_virtues_to_its_end_while_commanding_their_different_acts:
  fixes commandedByCharity :: "'a \<Rightarrow> bool"
    and directedTo :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and first second :: "'a"
    and finalGood :: "'e"
  assumes "commandedByCharity first \<and> commandedByCharity second"
    "first \<noteq> second"
    "\<forall> a. commandedByCharity a \<longrightarrow> directedTo a finalGood"
  shows "\<exists> x y. x \<noteq> y \<and> directedTo x finalGood \<and> directedTo y finalGood"
  using assms by blast

end
