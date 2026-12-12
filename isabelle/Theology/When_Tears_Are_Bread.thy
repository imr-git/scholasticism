theory When_Tears_Are_Bread
  imports Moral_Delight_Causes Moral_Hatred Lombard_Resurrection_Memory_And_Suffrages_Arguments
begin

lemma the_reading_of_tears_as_bread_can_mediate_between_grief_and_refreshment:
  assumes "produces grief tears" "refreshes tears refreshment" "\<not> direct grief refreshment"
  shows "(\<exists>link. produces grief link \<and> refreshes link refreshment) \<and> \<not> direct grief refreshment"
  using assms by blast

lemma a_beloved_absent_in_fact_can_be_present_in_the_thought_aroused_by_grief:
  assumes "loved friend" "missing friend" "\<And>g. loved g \<Longrightarrow> missing g \<Longrightarrow> grieves g"
    "\<And>g. grieves g \<Longrightarrow> remembers g" "\<And>g. loved g \<Longrightarrow> remembers g \<Longrightarrow> glad g"
  shows "grieves friend \<and> remembers friend \<and> glad friend \<and> \<not> (\<forall>g. glad g \<longrightarrow> \<not> missing g)"
  using assms by blast

lemma one_can_remember_suffering_with_gratitude_without_suffering_it_again:
  assumes past: "remembers e" and safe: "escaped e" and healed: "\<not> painNow e"
    and recognition: "\<forall>x. remembers x \<longrightarrow> escaped x \<longrightarrow> aware x"
    and relief: "\<forall>x. aware x \<longrightarrow> glad x" and thanks: "\<And>x. aware x \<Longrightarrow> grateful x"
  shows "glad e \<and> grateful e \<and> \<not> painNow e \<and> \<not> (\<forall>x. remembers x \<longrightarrow> painNow x)"
proof -
  have joy: "glad e" by (rule remembered_sorrow_can_cause_present_delight[where remembers=remembers and
    escaped=escaped and awareOfSafety=aware and rejoices=glad and e=e, OF past safe recognition relief])
  from joy past safe healed recognition thanks show ?thesis by blast
qed

lemma recollecting_what_was_painful_can_gladden_and_recollecting_what_was_pleasant_can_grieve:
  shows "\<exists>(onceGlad::bool \<Rightarrow> bool) nowGlad escaped lost.
    (\<not> onceGlad False \<and> escaped False \<and> nowGlad False) \<and>
    (onceGlad True \<and> lost True \<and> \<not> nowGlad True) \<and> \<not> (\<forall>x. nowGlad x \<longleftrightarrow> onceGlad x)"
  by (rule exI[of _ id], rule exI[of _ Not], rule exI[of _ Not], rule exI[of _ id]) auto

lemma a_shared_aversion_can_occasion_friendship_while_each_hatred_presupposes_a_loved_good:
  fixes hates loves fitting :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and obstructs :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes repels: "\<forall>p g. hates p g \<longrightarrow> (\<exists>z. obstructs g z \<and> fitting p z)"
    and affection: "\<forall>p z. fitting p z \<longrightarrow> loves p z" and one: "hates first bad" and two: "hates second bad"
    and occasion: "hates first bad \<Longrightarrow> hates second bad \<Longrightarrow> bonds first second"
  shows "(\<exists>g. loves first g \<and> obstructs bad g) \<and> (\<exists>g. loves second g \<and> obstructs bad g) \<and> bonds first second"
proof -
  have a: "\<exists>g. loves first g \<and> obstructs bad g"
    by (rule hatred_presupposes_a_loved_good[where hates=hates and loves=loves and fitting=fitting
      and obstructs=obstructs and p=first and bad=bad, OF repels affection one])
  have b: "\<exists>g. loves second g \<and> obstructs bad g"
    by (rule hatred_presupposes_a_loved_good[where hates=hates and loves=loves and fitting=fitting
      and obstructs=obstructs and p=second and bad=bad, OF repels affection two])
  from a b occasion one two show ?thesis by blast
qed

lemma a_report_that_tears_cause_delight_does_not_alone_ascribe_delight_to_the_tears:
  shows "\<exists>(pleasant::bool \<Rightarrow> bool) causes.
    causes False True \<and> pleasant True \<and> \<not> pleasant False \<and>
    \<not> (\<forall>e f. causes e f \<longrightarrow> pleasant f \<longrightarrow> pleasant e)"
  by (rule exI[of _ id], rule exI[of _ "\<lambda>e f. \<not> e \<and> f"]) auto

lemma the_praise_of_mercy_can_preserve_knowledge_of_affliction_together_with_grateful_joy:
  assumes song: "praises saint" and memory: "\<forall>p. praises p \<longrightarrow> remembers p"
    and glory: "blessed saint" and peace: "\<forall>p. blessed p \<longrightarrow> \<not> afflicted p"
    and gratitude: "\<And>p. praises p \<Longrightarrow> remembers p \<Longrightarrow> thankful p"
    and joy: "\<And>p. thankful p \<Longrightarrow> glad p"
  shows "remembers saint \<and> \<not> afflicted saint \<and> thankful saint \<and> glad saint"
proof -
  have h: "remembers saint \<and> \<not> afflicted saint"
    by (rule remembered_misery_can_explain_praise_without_renewing_the_affliction[where saint=saint and
      celebratesMercy=praises and recallsMisery=remembers and blessed=blessed and afflicted=afflicted, OF song memory glory peace])
  from h song gratitude joy show ?thesis by blast
qed

end
