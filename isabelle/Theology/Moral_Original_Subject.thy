theory Moral_Original_Subject
  imports Moral_Original_Disorder
begin

lemma transmission_by_the_body_does_not_make_flesh_a_subject_of_fault:
  fixes transmits subjectOfFault capableOfFault :: "'p \<Rightarrow> bool"
    and flesh :: "'p"
  assumes "transmits flesh"
    "\<not> capableOfFault flesh"
    "\<forall> x. subjectOfFault x \<longrightarrow> capableOfFault x"
  shows "transmits flesh \<and> \<not> subjectOfFault flesh"
  using assms by blast

lemma origin_first_reaches_the_soul_as_form_of_the_body:
  fixes formOfBody firstReached primarySubject :: "'p \<Rightarrow> bool"
    and essence :: "'p"
  assumes "formOfBody essence"
    "\<forall> x. formOfBody x \<longrightarrow> firstReached x"
    "\<forall> x. firstReached x \<longrightarrow> primarySubject x"
  shows "primarySubject essence"
  using assms by blast

lemma priority_among_powers_follows_priority_of_inclination:
  fixes firstInclination firstPower primaryInherence :: "'p \<Rightarrow> bool"
    and will essence :: "'p"
  assumes "firstInclination will"
    "\<forall> p. firstInclination p \<longrightarrow> firstPower p"
    "primaryInherence essence"
  shows "firstPower will \<and> primaryInherence essence"
  using assms by blast

lemma transmissive_language_specially_designates_powers_of_generation:
  fixes participates transmits speciallyNamed :: "'p \<Rightarrow> bool"
    and power :: "'p"
  assumes "participates power"
    "\<forall> x. participates x \<longrightarrow> transmits x"
    "\<forall> x. transmits x \<longrightarrow> speciallyNamed x"
  shows "speciallyNamed power"
  using assms by blast

end
