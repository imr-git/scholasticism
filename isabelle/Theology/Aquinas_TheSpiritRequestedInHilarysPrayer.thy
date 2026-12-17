theory Aquinas_TheSpiritRequestedInHilarysPrayer
  imports Aquinas_AngelicAndHumanUnderstandingAndTheGradesOfIntellectualNature Lombard_Spirit_And_Origin_Arguments
begin

lemma the_short_form_of_the_prayer_preserves_mediation_and_the_petition_but_does_not_express_every_clause_of_hilarys_profession:
  fixes spirit creature :: "'kind"
    and fromFather throughSon requested searches alien created longText shortText :: "'kind \<Rightarrow> bool"
  assumes "requested spirit"
    "longText spirit"
    "\<forall> x. longText x \<longleftrightarrow> (fromFather x \<and> throughSon x)"
    "\<forall> x. shortText x \<longleftrightarrow> throughSon x"
    "searches spirit"
    "\<forall> x. searches x \<longrightarrow> \<not> alien x"
    "\<forall> x. created x \<longrightarrow> alien x"
    "created creature"
  shows "(requested spirit \<and> fromFather spirit \<and> throughSon spirit) \<and> (shortText spirit \<and> \<not> created spirit) \<and> (\<forall> x. longText x \<longrightarrow> shortText x)"
  proof -
  note h = the_shorter_citation_of_hilarys_prayer_retains_the_son_as_mediator_while_the_full_text_also_names_the_father_as_source[where spirit=spirit and creature=creature and fromFather=fromFather and throughSon=throughSon and requested=requested and searches=searches and alien=alien and created=created and longText=longText and shortText=shortText, OF assms]
  show ?thesis using h by blast
qed

end
