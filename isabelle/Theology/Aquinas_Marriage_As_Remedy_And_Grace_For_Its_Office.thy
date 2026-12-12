theory Aquinas_Marriage_As_Remedy_And_Grace_For_Its_Office
  imports Aquinas_SupplementMarriageGraceAndPerfection Lombard_Institution_And_Prefiguration_Arguments
begin

lemma the_remedy_alone_classification_and_the_third_opinion_on_assistance_disagree_for_marriage_contracted_in_christs_faith:
  fixes baptism marriage eucharist orders :: 'rite
    and masterRemedy masterAssistance strengthens :: "'rite \<Rightarrow> bool"
    and wedding :: 'celebration and riteOf :: "'celebration \<Rightarrow> 'rite"
    and inFaith entrusted :: "'celebration \<Rightarrow> bool"
    and supplied fits :: "'celebration \<Rightarrow> 'help \<Rightarrow> bool"
    and includesGrace :: "'help \<Rightarrow> bool"
  assumes baptismal: "masterRemedy baptism \<and> masterAssistance baptism"
    and marital: "masterRemedy marriage \<and> \<not> masterAssistance marriage"
    and support: "strengthens eucharist \<and> strengthens orders"
    and married: "riteOf wedding = marriage" and christian: "inFaith wedding"
    and institution: "\<forall>c. riteOf c = marriage \<longrightarrow> inFaith c \<longrightarrow> entrusted c"
    and provision: "\<forall>c. entrusted c \<longrightarrow> (\<exists>h. supplied c h \<and> fits c h)"
    and necessary: "\<forall>h. fits wedding h \<longrightarrow> includesGrace h"
  shows "(inFaith wedding \<and> masterRemedy (riteOf wedding) \<and> \<not> masterAssistance (riteOf wedding)) \<and>
        (\<exists>h. supplied wedding h \<and> includesGrace h) \<and>
        \<not> (\<forall>c. inFaith c \<longrightarrow> (masterAssistance (riteOf c) \<longleftrightarrow> (\<exists>h. supplied c h \<and> includesGrace h)))"
proof -
  note classification = marriage_is_a_remedy_in_lombards_classification_while_the_assisting_grace_attributed_to_baptism_has_a_distinct_scope
    [where marriage=marriage and baptism=baptism and eucharist=eucharist and orders=orders
       and remedy=masterRemedy and assists=masterAssistance and strengthens=strengthens,
     OF baptismal marital support]
  have office: "entrusted wedding" using married christian institution by blast
  note aid = a_divinely_provided_aid_must_include_grace_when_the_office_requires_it_for_fitting_exercise
    [where marriageOffice=wedding and entrusted=entrusted and supplied=supplied and fits=fits and includesGrace=includesGrace,
     OF office provision necessary]
  from classification married christian aid show ?thesis by auto
qed

end
