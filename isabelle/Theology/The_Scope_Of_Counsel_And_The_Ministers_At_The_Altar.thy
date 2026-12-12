theory The_Scope_Of_Counsel_And_The_Ministers_At_The_Altar
  imports Lombard_Fraction_Sacrifice_And_Minister_Arguments
begin

lemma gennadiuss_sunday_counsel_for_a_person_free_of_attachment_does_not_commend_every_actual_reception:
  fixes prepared attached :: "'p"
    and persists eligible receives burdened :: "'p \<Rightarrow> bool"
  assumes "\<not> persists prepared"
    "persists attached"
    "\<forall> p. \<not> persists p \<longrightarrow> eligible p"
    "\<forall> p. eligible p \<longrightarrow> \<not> persists p"
    "receives attached"
    "\<forall> p. persists p \<longrightarrow> receives p \<longrightarrow> burdened p"
  shows "eligible prepared \<and> burdened attached \<and> \<not> (\<forall> p. receives p \<longrightarrow> eligible p)"
proof -
  have bounds: "(eligible prepared \<and> \<not> eligible attached \<and> burdened attached) \<and> \<not> (\<forall> p. receives p \<longrightarrow> eligible p)"
    by (rule the_sunday_counsel_and_the_warning_about_remaining_intent_govern_different_cases_in_the_two_forms_of_gennadiuss_text[where freeFromAttachment=prepared and attached=attached and persists=persists and eligibleOnSundays=eligible and receives=receives and burdened=burdened, OF assms(1-6)])
  from bounds show ?thesis by blast
qed

lemma the_heading_about_those_serving_at_the_altar_does_not_establish_a_daily_precept_for_every_baptized_person:
  fixes minister lay :: "'p"
    and consecration :: "'e"
    and serves covers :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and impeded annual :: "'p \<Rightarrow> bool"
  assumes "\<forall> p e. covers p e \<longleftrightarrow> serves p e"
    "serves minister consecration"
    "\<not> serves lay consecration"
    "\<not> impeded lay"
    "\<forall> p. \<not> impeded p \<longrightarrow> annual p"
  shows "(covers minister consecration \<and> annual lay) \<and> \<not> (\<forall> p. annual p \<longrightarrow> covers p consecration)"
proof -
  have scope: "(covers minister consecration \<and> \<not> covers lay consecration \<and> annual lay) \<and> \<not> (\<forall> p. annual p \<longrightarrow> covers p consecration)"
    by (rule the_rule_for_ministers_at_the_altar_does_not_by_itself_impose_communion_at_every_consecration_upon_every_lay_recipient[where minister=minister and lay=lay and consecration=consecration and serves=serves and coversMinister=covers and impeded=impeded and annualNorm=annual, OF assms(1-5)])
  from scope show ?thesis by blast
qed

end
