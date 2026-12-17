theory The_John_Eight_Objection_And_Ritual_Purification
  imports Lombard_Remission_And_Power_Of_The_Keys_Arguments The_Practices_Of_Daily_Penance_And_The_Scope_Of_Ritual_Cleansing
begin

lemma the_grave_fault_in_the_john_eight_objection_follows_only_on_a_premise_extending_the_ceremonies_to_every_lighter_fault:
  fixes accuser eligible :: "'p \<Rightarrow> bool"
    and remains cleared :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and lighter grave :: "'f \<Rightarrow> bool"
    and person :: "'p"
    and impurity fault :: "'f"
    and legal :: "'f \<Rightarrow> bool"
    and riteClears :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<forall> p. accuser p \<longrightarrow> (\<exists> f. remains p f)"
    "\<forall> f. lighter f \<or> grave f"
    "\<forall> p f. accuser p \<longrightarrow> lighter f \<longrightarrow> cleared p f"
    "\<forall> p f. cleared p f \<longrightarrow> \<not> remains p f"
    "\<forall> p. eligible p \<longrightarrow> \<not> (\<exists> f. grave f \<and> remains p f)"
    "\<forall> p. eligible p \<longrightarrow> accuser p"
    "riteClears person impurity"
    "legal impurity \<and> \<not> legal fault"
    "\<forall> x. riteClears person x \<longrightarrow> legal x"
  shows "(\<forall> p. accuser p \<longrightarrow> (\<exists> f. grave f \<and> remains p f)) \<and> (riteClears person impurity \<and> \<not> riteClears person fault)"
proof -
  note source = the_accusers_remaining_fault_in_john_is_criminal_on_the_quoted_premise_that_the_ceremonies_have_removed_every_venial_one[where accuser=accuser and eligible=eligible and remains=remains and cleared=cleared and criminal=grave and venial=lighter, OF assms(1-6)]
  have reading: "(riteClears person impurity \<and> \<not> riteClears person fault) \<and> impurity \<noteq> fault"
    by (rule the_legal_impurity_removed_by_the_ceremony_can_differ_from_the_moral_fault_whose_pardon_requires_grace[where person=person and impurity=impurity and fault=fault and legal=legal and cleared=riteClears, OF assms(7-9)])
  from source reading show ?thesis by blast
qed

end
