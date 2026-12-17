theory CausesXVI
  imports Main
begin

text \<open>DM XVI.1, paragraphs 4, 9–10, 21–24. Warmth makes a body warm through its union with the
    body. Suárez distinguishes a property with some reality of its own from a mode, which is
    itself a way its bearer is. Simply acquiring a description through a change elsewhere
    supplies neither sort of internal modification.\<close>
lemma dm_16_01_accidental_information:
    fixes propertyUnitedToBearer directlyModifiesBearer makesAnInternalDifferenceTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and f mode label s :: "'a"
    assumes premise_full: "propertyUnitedToBearer f s"
      and premise_modal: "directlyModifiesBearer mode s"
      and premise_external: "\<not> propertyUnitedToBearer label s \<and> \<not> directlyModifiesBearer label s"
      and premise_formal: "\<forall> x. makesAnInternalDifferenceTo x s \<longleftrightarrow> propertyUnitedToBearer x s \<or> directlyModifiesBearer x s"
    shows "makesAnInternalDifferenceTo f s \<and> makesAnInternalDifferenceTo mode s \<and> \<not> makesAnInternalDifferenceTo label s"
  using assms by blast

text \<open>DM XVI.2, paragraphs 2–6, 12–18. When an action produces a property in an existing subject,
    that property depends on the subject both to come into existence and to continue existing
    there. Suárez calls this production from the subject eduction. It can require divine power if
    it exceeds the subject’s natural capacities. A separately created property and a property
    arising together with its bearer require distinct accounts.\<close>
lemma dm_16_02_eduction_of_accidents:
    fixes properProductionIn dependsInBecoming dependsInBeing producedFromSubject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and createdFromNothing :: "'a \<Rightarrow> bool"
      and f s :: "'a"
    assumes premise_production: "properProductionIn f s"
      and premise_dependence: "properProductionIn f s \<longrightarrow> dependsInBecoming f s \<and> dependsInBeing f s"
      and premise_eduction: "properProductionIn f s \<and> dependsInBecoming f s \<and> dependsInBeing f s \<longrightarrow> producedFromSubject f s"
      and premise_creation: "createdFromNothing f \<longrightarrow> \<not> dependsInBecoming f s"
    shows "producedFromSubject f s \<and> \<not> createdFromNothing f"
  using assms by blast

text \<open>DM XVI.2, paragraphs 12–16, 18. Even a property that only divine power can produce in a
    subject is produced from that subject when the action presupposes it. An action that creates
    a property separately presupposes no bearer. A property that arises together with its bearer
    also need not have a separate action of production.\<close>
lemma dm_16_02_separated_and_concreated_accidents:
    fixes producedInSubjectBeyondNaturalPower presupposesSubject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and drawnFromSubjectByDistinctAction createdOutsideAllSubjects :: "'a \<Rightarrow> bool"
      and grace separate s :: "'a"
    assumes premise_reception: "producedInSubjectBeyondNaturalPower grace s"
      and premise_subject: "producedInSubjectBeyondNaturalPower grace s \<longrightarrow> presupposesSubject grace s"
      and premise_eduction: "producedInSubjectBeyondNaturalPower grace s \<longrightarrow> drawnFromSubjectByDistinctAction grace"
      and premise_creation: "\<forall> x. createdOutsideAllSubjects x \<longrightarrow> \<not> (\<exists> y. presupposesSubject x y)"
      and premise_separation: "createdOutsideAllSubjects separate"
      and premise_requirement: "drawnFromSubjectByDistinctAction separate \<longrightarrow> (\<exists> y. presupposesSubject separate y)"
    shows "drawnFromSubjectByDistinctAction grace \<and> \<not> createdOutsideAllSubjects grace \<and> \<not> drawnFromSubjectByDistinctAction separate"
  using assms by blast

end
