theory The_Seven_And_Eight_Circumstances
  imports Moral_Circumstances
begin

datatype rhetorical_heading = HWho | HWhat | HWhere | HInstruments | HWhy | HManner | HWhen

fun rhetorical_head :: "circumstance \<Rightarrow> rhetorical_heading" where
  "rhetorical_head Who = HWho" | "rhetorical_head Result = HWhat"
| "rhetorical_head WhereAt = HWhere" | "rhetorical_head Instruments = HInstruments"
| "rhetorical_head Why = HWhy" | "rhetorical_head Manner = HManner"
| "rhetorical_head WhenAt = HWhen" | "rhetorical_head AboutWhat = HWhat"

fun representative :: "rhetorical_heading \<Rightarrow> circumstance" where
  "representative HWho = Who" | "representative HWhat = Result"
| "representative HWhere = WhereAt" | "representative HInstruments = Instruments"
| "representative HWhy = Why" | "representative HManner = Manner" | "representative HWhen = WhenAt"

lemma every_rhetorical_heading_has_a_representative_and_only_the_patient_adds_a_case:
  "(\<forall>h. rhetorical_head (representative h) = h) \<and>
   (\<forall>c. representative (rhetorical_head c) \<noteq> c \<longleftrightarrow> c = AboutWhat) \<and>
   (\<forall>c. rhetorical_head c = HWhat \<longleftrightarrow> c = AboutWhat \<or> c = Result)"
proof (intro conjI allI)
  fix h show "rhetorical_head (representative h) = h" by (cases h) simp_all
next
  fix c show "representative (rhetorical_head c) \<noteq> c \<longleftrightarrow> c = AboutWhat" by (cases c) simp_all
next
  fix c show "rhetorical_head c = HWhat \<longleftrightarrow> c = AboutWhat \<or> c = Result" by (cases c) simp_all
qed

lemma the_acts_manner_defeats_restriction_to_its_two_measures:
  "bearing_of Manner = Action \<and> \<not> (\<forall>c. bearing_of c = Action \<longrightarrow> c = WhereAt \<or> c = WhenAt)"
proof -
  have manner: "bearing_of Manner = Action" using effect_or_action[where c=Manner] by blast
  then have counter: "\<not> (\<forall>c. bearing_of c = Action \<longrightarrow> c = WhereAt \<or> c = WhenAt)"
    by (metis circumstance.distinct)
  from manner counter show ?thesis by blast
qed

lemma a_particular_manner_of_performance_does_not_alone_determine_its_moral_assessment:
  fixes firstWalk secondWalk :: "'act"
    and speed :: "'act \<Rightarrow> 'measure"
    and good :: "'act \<Rightarrow> bool"
  assumes samePace: "speed firstWalk = speed secondWalk"
    and well: "good firstWalk"
    and badly: "\<not> good secondWalk"
  shows "\<not> ((\<forall> a b. speed a = speed b \<longrightarrow> (good a \<longleftrightarrow> good b)))"
proof
  assume h: "\<forall>a b. speed a = speed b \<longrightarrow> (good a \<longleftrightarrow> good b)"
  then have "good firstWalk \<longleftrightarrow> good secondWalk" using samePace by blast
  with well badly show False by blast
qed

lemma being_anothers_property_and_the_amount_taken_have_different_roles_in_theft:
  fixes small large :: "'act"
    and theft alien highValue :: "'act \<Rightarrow> bool"
  assumes instances: "theft small \<and> theft large"
    and essence: "(\<forall> a. theft a \<longrightarrow> alien a)"
    and lesser: "\<not> highValue small"
    and greater: "highValue large"
  shows "(alien small \<and> alien large) \<and> \<not> ((\<forall> a. theft a \<longrightarrow> highValue a)) \<and> \<not> ((\<forall> a. theft a \<longrightarrow> \<not> highValue a))"
using assms by blast

lemma two_washings_can_share_the_immediate_effect_while_their_incidental_effects_differ:
  fixes warm cool :: "'act"
    and washes cleans warms :: "'act \<Rightarrow> bool"
  assumes casesOfWashing: "washes warm \<and> washes cool"
    and effectRule: "(\<forall> a. washes a \<longrightarrow> cleans a)"
    and extra: "warms warm"
    and other: "\<not> warms cool"
  shows "(cleans warm \<and> warms warm) \<and> (cleans cool \<and> \<not> warms cool) \<and> \<not> ((\<forall> a. cleans a \<longrightarrow> warms a))"
using assms by blast

lemma the_good_of_fortitude_can_specify_an_act_while_civic_deliverance_is_a_further_end:
  fixes defence endurance :: "'act"
    and courageous forFortitude forCity :: "'act \<Rightarrow> bool"
  assumes both: "courageous defence \<and> courageous endurance"
    and formalEnd: "(\<forall> a. courageous a \<longrightarrow> forFortitude a)"
    and civic: "forCity defence"
    and otherEnd: "\<not> forCity endurance"
  shows "(forFortitude defence \<and> forCity defence) \<and> (forFortitude endurance \<and> \<not> forCity endurance) \<and> \<not> ((\<forall> a. courageous a \<longrightarrow> forCity a))"
using assms by blast

end
