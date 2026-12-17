theory Aquinas_Creation_By_Ministry
  imports Aquinas_Creation Lombard_Baptismal_Ministry_And_Confirmation_Arguments
begin

lemma a_dispositive_instrument_needs_a_subject_for_its_proper_operation:
  fixes instrumental :: "'agent \<Rightarrow> bool"
    and disposesBy :: "'agent \<Rightarrow> 'operation \<Rightarrow> bool"
    and usesSubject :: "'agent \<Rightarrow> 'matter \<Rightarrow> bool"
  assumes properOperation: "\<forall>a. instrumental a \<longrightarrow> (\<exists>opn. disposesBy a opn)"
    and presupposition: "\<forall>a opn. disposesBy a opn \<longrightarrow> (\<exists>m. usesSubject a m)"
  shows "\<forall>a. instrumental a \<longrightarrow> (\<exists>m. usesSubject a m)"
  using properOperation presupposition by blast

lemma aquinas_excludes_lombards_possible_creative_ministry_on_the_dispositive_account_of_instruments:
  fixes god servant :: "'agent" and author :: "'ord \<Rightarrow> 'agent"
    and worksThrough :: "'ord \<Rightarrow> 'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and creates instrumental :: "'ord \<Rightarrow> 'agent \<Rightarrow> bool"
    and disposesBy :: "'ord \<Rightarrow> 'agent \<Rightarrow> 'operation \<Rightarrow> bool"
    and usesSubject :: "'ord \<Rightarrow> 'agent \<Rightarrow> 'matter \<Rightarrow> bool"
  assumes distinct: "servant \<noteq> god"
    and authorship: "\<forall>w a m. worksThrough w a m \<longrightarrow> author w = a"
    and ministerReading: "\<forall>w a. serves_in_creation author worksThrough w a \<longrightarrow>
      creates w a \<and> instrumental w a"
    and modes: "\<forall>w a. creates w a \<longrightarrow> a = author w \<or> instrumental w a"
    and fromNothing: "\<forall>w a m. creates w a \<longrightarrow> \<not> usesSubject w a m"
    and presupposition: "\<forall>w a opn. disposesBy w a opn \<longrightarrow> (\<exists>m. usesSubject w a m)"
  shows "((\<exists>w. worksThrough w god servant) \<longrightarrow>
    (\<exists>w. author w = god \<and> creates w servant \<and> instrumental w servant \<and>
      (\<forall>m. \<not> usesSubject w servant m))) \<and>
    ((\<forall>w a. instrumental w a \<longrightarrow> (\<exists>opn. disposesBy w a opn)) \<longrightarrow>
      \<not> (\<exists>w. worksThrough w god servant))"
proof -
  have proposal: "(\<exists>w. worksThrough w god servant) \<Longrightarrow>
    \<exists>w. author w = god \<and> creates w servant \<and> instrumental w servant \<and> (\<forall>m. \<not> usesSubject w servant m)"
  proof -
    assume possible: "\<exists>w. worksThrough w god servant"
    obtain w where source: "author w = god" and ministry: "serves_in_creation author worksThrough w servant"
      using lombards_possible_creation_through_a_minister_preserves_the_divine_author[where god=god and servant=servant and author=author and worksThrough=worksThrough, OF distinct authorship possible] by blast
    show ?thesis using source ministry ministerReading fromNothing by blast
  qed
  have rejection: "(\<forall>w a. instrumental w a \<longrightarrow> (\<exists>opn. disposesBy w a opn)) \<Longrightarrow>
    \<not> (\<exists>w. worksThrough w god servant)"
  proof
    assume properOperation: "\<forall>w a. instrumental w a \<longrightarrow> (\<exists>opn. disposesBy w a opn)"
      and possible: "\<exists>w. worksThrough w god servant"
    obtain w where source: "author w = god" and creative: "creates w servant"
      using proposal[OF possible] by blast
    have requiresSubject: "\<forall>a. instrumental w a \<longrightarrow> (\<exists>m. usesSubject w a m)"
      by (rule a_dispositive_instrument_needs_a_subject_for_its_proper_operation[where instrumental="instrumental w" and disposesBy="disposesBy w" and usesSubject="usesSubject w"]; use properOperation presupposition in blast)
    have soleCreator: "\<forall>a. creates w a \<longrightarrow> a = god"
      by (rule creation_excludes_an_independently_creating_instrument[where god=god and creates="creates w" and principal="\<lambda>a. a = author w" and instrumental="instrumental w" and usesSubstrate="usesSubject w"]; use modes source requiresSubject fromNothing in blast)
    show False using soleCreator creative distinct by blast
  qed
  show ?thesis using proposal rejection by blast
qed

end
