theory Moral_Cardinal_Virtues
  imports Moral_Virtue_Species
begin

lemma mere_facility_does_not_meet_the_cardinal_condition:
  fixes facility directsUse principal :: "'h \<Rightarrow> bool"
    and art :: "'h"
  assumes "facility art"
    "\<not> directsUse art"
    "\<forall> h. principal h \<longrightarrow> directsUse h"
  shows "facility art \<and> \<not> principal art"
  using assms by blast

datatype cardinal_task = Discern | RenderDue | RestrainImpulse | WithstandWithdrawal
datatype cardinal_virtue = Prudence | Justice | Temperance | Fortitude
fun chief_virtue :: "cardinal_task \<Rightarrow> cardinal_virtue" where
  "chief_virtue Discern = Prudence"
| "chief_virtue RenderDue = Justice"
| "chief_virtue RestrainImpulse = Temperance"
| "chief_virtue WithstandWithdrawal = Fortitude"

lemma four_tasks_distinguish_four_virtues:
  fixes v :: cardinal_virtue
  shows "\<exists>a. chief_virtue a = v \<and> (\<forall>b. chief_virtue b = v \<longrightarrow> b = a)"
proof -
  have inj: "\<And>a b. chief_virtue a = chief_virtue b \<Longrightarrow> a = b"
    by (metis cardinal_task.exhaust chief_virtue.simps cardinal_virtue.distinct)
  have onto: "\<exists>a. chief_virtue a = v" by (cases v) (metis chief_virtue.simps)+
  show ?thesis using inj onto by blast
qed

lemma special_case_exemplifies_wider_fortitude:
  fixes mortalDanger firm difficult exemplifies :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "mortalDanger a"
    "firm a"
    "\<forall> x. mortalDanger x \<longrightarrow> difficult x"
    "\<forall> x. difficult x \<longrightarrow> firm x \<longrightarrow> exemplifies x"
  shows "exemplifies a"
  using assms by blast

lemma special_matter_distinguishes_cardinal_habits:
  fixes firm :: "'h \<Rightarrow> bool"
    and matter :: "'h \<Rightarrow> 'o"
    and courage temperance :: "'h"
  assumes "firm courage"
    "firm temperance"
    "matter courage \<noteq> matter temperance"
  shows "firm courage \<and> firm temperance \<and> courage \<noteq> temperance"
  using assms by metis

lemma purification_and_attainment_name_different_stages:
  fixes approaching attained imitates :: "'a \<Rightarrow> bool"
    and traveler blessed :: "'a"
  assumes "approaching traveler"
    "\<forall> x. approaching x \<longrightarrow> \<not> attained x"
    "attained blessed"
    "\<forall> x. attained x \<longrightarrow> imitates x"
  shows "traveler \<noteq> blessed \<and> imitates blessed"
  using assms by metis

end
