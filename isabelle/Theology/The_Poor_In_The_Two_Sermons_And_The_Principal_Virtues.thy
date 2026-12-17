theory The_Poor_In_The_Two_Sermons_And_The_Principal_Virtues
  imports Moral_Cardinal_Virtues Moral_Intellectual_Virtues Two_Natural_Principles_And_The_Measure_Of_Grace
begin

lemma a_craftsman_with_an_unrectified_aim_exhibits_the_limit_of_capacity_as_a_cardinal_condition:
  fixes facility directsUse principal :: "'h \<Rightarrow> bool"
  assumes ability: "facility art" and choice: "\<not> directsUse art" and chief: "\<forall>h. principal h \<longrightarrow> directsUse h"
  shows "(facility art \<and> \<not> principal art) \<and> \<not> (\<forall>h. facility h \<longrightarrow> principal h)"
proof -
  have limit: "facility art \<and> \<not> principal art" by (rule mere_facility_does_not_meet_the_cardinal_condition[where facility=facility and directsUse=directsUse and principal=principal and art=art, OF ability choice chief])
  show ?thesis using limit by blast
qed

lemma excellence_of_an_intellectual_subject_does_not_make_every_intellectual_ability_prudence:
  fixes craft right prudent :: "'p \<Rightarrow> bool"
  assumes art: "craft artisan" and defect: "\<not> right artisan" and criterion: "\<forall>x. prudent x \<longrightarrow> right x" and prudential: "prudent goodJudge"
  shows "(craft artisan \<and> \<not> prudent artisan) \<and> (prudent goodJudge \<and> right goodJudge) \<and> \<not> (\<forall>x. craft x \<longrightarrow> right x)"
proof -
  have contrast: "craft artisan \<and> \<not> prudent artisan" by (rule art_and_prudence_require_different_dispositions[where craft=craft and rightAppetite=right and prudent=prudent and artisan=artisan, OF art defect criterion])
  show ?thesis using contrast criterion prudential defect by blast
qed

lemma equality_in_a_univocal_account_and_priority_in_an_analogical_account_are_distinct_comparisons:
  "((\<lambda>_::bool. ()) True = (\<lambda>_::bool. ()) False \<and> (if False then (2::nat) else 1) < (if True then 2 else 1)) \<and>
   \<not> (\<forall>a b::bool. (\<lambda>_::bool. ()) a = (\<lambda>_::bool. ()) b \<longrightarrow> (if a then (2::nat) else 1) = (if b then 2 else 1))"
  by (auto split: if_splits)

lemma the_supernatural_end_can_exceed_the_comparison_in_which_a_human_virtue_is_principal:
  fixes natural principal :: "'p \<Rightarrow> bool" and directs :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and withinNature :: "'g \<Rightarrow> bool"
  assumes inScope: "natural humanChief \<and> principal humanChief" and beyond: "\<not> withinNature beatitude"
    and proportion: "\<forall>p g. natural p \<longrightarrow> directs p g \<longrightarrow> withinNature g" and gift: "\<exists>p. directs p beatitude"
  shows "(natural humanChief \<and> principal humanChief) \<and> (\<exists>p. directs p beatitude \<and> \<not> natural p) \<and> \<not> directs humanChief beatitude"
proof -
  have higher: "(\<exists>p. directs p beatitude \<and> \<not> natural p) \<and> \<not> (\<forall>p. directs p beatitude \<longrightarrow> natural p)" by (rule the_gift_for_a_supernatural_end_requires_a_principle_beyond_the_natural_measure[where natural=natural and directs=directs and withinNature=withinNature and beatitude=beatitude, OF beyond proportion gift])
  show ?thesis using higher inScope beyond proportion by blast
qed

lemma ambroses_common_interpretation_leaves_distinct_the_wording_of_the_two_gospel_lemmas:
  fixes reading :: "'l \<Rightarrow> 'i" and expressesSpirit :: "'l \<Rightarrow> bool"
  assumes common: "reading luke = reading matthew" and first: "\<not> expressesSpirit luke" and second: "expressesSpirit matthew"
  shows "(reading luke = reading matthew \<and> luke \<noteq> matthew) \<and> \<not> (\<forall>x y. reading x = reading y \<longrightarrow> (expressesSpirit x = expressesSpirit y))"
  using assms by metis

datatype gospel_blessing = BPoor | BHungry | BWeeping | BHatedForFaith
fun ambrosian_reading :: "gospel_blessing \<Rightarrow> cardinal_virtue" where
  "ambrosian_reading BPoor = Temperance" | "ambrosian_reading BHungry = Justice"
| "ambrosian_reading BWeeping = Prudence" | "ambrosian_reading BHatedForFaith = Fortitude"

lemma the_four_blessings_named_by_ambrose_correspond_to_the_four_cardinal_virtues_and_their_tasks:
  "(\<exists>b. ambrosian_reading b = v \<and> (\<forall>c. ambrosian_reading c = v \<longrightarrow> c = b)) \<and>
   (\<exists>t. chief_virtue t = v \<and> (\<forall>u. chief_virtue u = v \<longrightarrow> u = t))"
proof -
  have inj: "\<And>x y. ambrosian_reading x = ambrosian_reading y \<Longrightarrow> x = y" by (case_tac x; case_tac y) simp_all
  have sur: "\<exists>b. ambrosian_reading b = v" by (cases v) (metis ambrosian_reading.simps)+
  show ?thesis using inj sur four_tasks_distinguish_four_virtues[of v] by blast
qed

lemma hostility_without_its_cause_cannot_identify_ambroses_instance_of_fortitude:
  fixes hated forFaith witness :: "'p \<Rightarrow> bool"
  assumes faith: "hated faithful \<and> forFaith faithful" and other: "hated offender \<and> \<not> forFaith offender"
    and witnessTest: "\<forall>p. witness p = (hated p \<and> forFaith p)"
  shows "witness faithful \<and> (hated offender \<and> \<not> witness offender) \<and> \<not> (\<forall>p. hated p \<longrightarrow> witness p)"
  using assms by blast

end
