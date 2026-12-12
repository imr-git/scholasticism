theory CausesXXV
  imports Main
begin

text \<open>DM XXV.1, paragraphs 10, 26–32. An external image can prompt a maker to conceive what to
    make. The exemplar that directly guides production is the maker’s own conception of the work.
    The maker can use the design without making that conception itself the object of a second act
    of reflection.\<close>
lemma dm_25_01_intellectual_exemplar:
    fixes promptsFormationOfDesign guidingConceptionOf directsProduction exemplarFor explicitlyThinksAbout :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and maker image plan work :: "'a"
    assumes premise_external: "promptsFormationOfDesign image plan"
      and premise_plan_rule: "guidingConceptionOf plan maker \<and> directsProduction plan work"
      and premise_criterion: "exemplarFor plan work \<longleftrightarrow> guidingConceptionOf plan maker \<and> directsProduction plan work"
      and premise_reflection: "\<not> explicitlyThinksAbout maker plan"
    shows "exemplarFor plan work \<and> promptsFormationOfDesign image plan \<and> \<not> explicitlyThinksAbout maker plan"
  using assms by blast

text \<open>DM XXV.1, paragraphs 10, 26–32. An external model can teach the maker how the work should be
    made. The conception that directly guides making must be present in the maker. This
    distinguishes the object from which the maker learns from the design the maker uses.\<close>
lemma dm_25_01_distinct_external_model:
    fixes intrinsicallyIn conceptionPresentIn occasionsKnowledgeFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and intrinsicExemplarFor :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and externalModel maker work :: "'a"
    assumes premise_outside: "\<not> intrinsicallyIn externalModel maker"
      and premise_exemplarity: "intrinsicExemplarFor externalModel maker work \<longrightarrow> conceptionPresentIn externalModel maker"
      and premise_inherence: "conceptionPresentIn externalModel maker \<longrightarrow> intrinsicallyIn externalModel maker"
      and premise_model: "occasionsKnowledgeFor externalModel maker"
    shows "occasionsKnowledgeFor externalModel maker \<and> \<not> intrinsicExemplarFor externalModel maker work"
  using assms by blast

text \<open>DM XXV.2, paragraphs 3, 9–15. The maker’s design specifies what the maker produces. It
    therefore contributes through the maker’s productive activity. The very object represented in
    the design can also be an end if wanting that object explains why the maker acts. Specifying
    the product and motivating the maker are distinct contributions.\<close>
lemma dm_25_02_exemplar_and_efficiency:
    fixes determinesExecution :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and constitutesProductivePrinciple belongsToEfficientOrder intrinsicConstituent physicallyInforms :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and plan art work :: "'a"
    assumes premise_direction: "determinesExecution plan art work"
      and premise_constitution: "determinesExecution plan art work \<longrightarrow> constitutesProductivePrinciple plan art"
      and premise_efficiency: "constitutesProductivePrinciple plan art \<longrightarrow> belongsToEfficientOrder plan work"
      and premise_external: "\<not> intrinsicConstituent plan work"
      and premise_formal: "physicallyInforms plan work \<longrightarrow> intrinsicConstituent plan work"
    shows "belongsToEfficientOrder plan work \<and> \<not> physicallyInforms plan work"
  using assms by blast

end
