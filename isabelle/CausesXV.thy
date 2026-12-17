theory CausesXV
  imports Main
begin

text \<open>DM XV.1, paragraphs 5, 14–18. A body exists as a substance of a particular kind. Its matter
    can receive alternative forms, and its properties already presuppose an existing substance.
    An intrinsic principle must therefore account for its being this complete substance. The
    coordination of its activities gives Suárez further evidence for such a form.\<close>
lemma dm_15_01_substantial_completion:
    fixes completeBody fullyConstitutedByMatterAlone fullyConstitutedByProperties :: "'a \<Rightarrow> bool"
      and substantialFormOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and body :: "'a"
    assumes premise_body_rule: "completeBody body"
      and premise_completion: "completeBody body \<longrightarrow> fullyConstitutedByMatterAlone body \<or> fullyConstitutedByProperties body \<or> (\<exists> f. substantialFormOf f body)"
      and premise_potentiality: "\<not> fullyConstitutedByMatterAlone body"
      and premise_presupposition: "\<not> fullyConstitutedByProperties body"
    shows "\<exists> f. substantialFormOf f body"
  using assms by blast

text \<open>DM XV.2, paragraphs 10–17. A material form comes into existence through production in matter
    already available. Suárez calls this eduction. A rational soul can exist in its own right, so
    he argues that God creates it, even though matter can naturally receive it. In his celestial
    example, the form and its matter are created together.\<close>
lemma dm_15_02_eduction_and_creation:
    fixes producedIn dependsInBecoming producedFromMatter :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and created :: "'a \<Rightarrow> bool"
      and f m soul :: "'a"
    assumes premise_material_origin: "producedIn f m \<and> dependsInBecoming f m"
      and premise_eduction: "\<forall> x. producedFromMatter x m \<longleftrightarrow> producedIn x m \<and> dependsInBecoming x m"
      and premise_soul_rule: "\<not> dependsInBecoming soul m"
      and premise_production: "created soul \<or> producedFromMatter soul m"
    shows "producedFromMatter f m \<and> created soul \<and> \<not> producedFromMatter soul m"
  using assms by blast

text \<open>DM XV.3, paragraphs 4–11. A subject can be prior as something a process requires even if it
    does not exist earlier in time. Matter and the first form of an element may accordingly begin
    together through distinct actions. Suárez applies related, qualified senses of production
    from a subject to modes and to the union of soul and body.\<close>
lemma dm_15_03_natural_priority:
    fixes producedByDistinctAction dependsInBecoming priorByDependence producedFromMatter beginsAtSameTimeAs temporallyPrior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m f :: "'a"
    assumes premise_actions: "producedByDistinctAction f m \<and> dependsInBecoming f m"
      and premise_dependence: "dependsInBecoming f m \<longrightarrow> priorByDependence m f"
      and premise_eduction: "producedByDistinctAction f m \<and> priorByDependence m f \<longrightarrow> producedFromMatter f m"
      and premise_first_instant: "beginsAtSameTimeAs m f"
      and premise_time: "beginsAtSameTimeAs m f \<longrightarrow> \<not> temporallyPrior m f"
    shows "producedFromMatter f m \<and> \<not> temporallyPrior m f"
  using assms by blast

text \<open>DM XV.4, paragraphs 3–6. One process produces a substance by giving its matter a particular
    form. The form specifies what the process brings about, and the complete substance is its
    product taken as a whole. The form thus comes into being together with the composite. Suárez
    extends this distinction to the acquisition of properties.\<close>
lemma dm_15_04_formal_and_adequate_terminus:
    fixes producesForm producesTheComposite comesIntoBeingSeparatelyThrough :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and unitesTo :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and g f m whole :: "'a"
    assumes premise_dependence: "producesForm g f \<longrightarrow> unitesTo g f m"
      and premise_generation: "producesForm g f"
      and premise_whole_rule: "unitesTo g f m \<longrightarrow> producesTheComposite g whole"
      and premise_separate: "comesIntoBeingSeparatelyThrough f g \<longrightarrow> \<not> unitesTo g f m"
    shows "producesTheComposite g whole \<and> \<not> comesIntoBeingSeparatelyThrough f g"
  using assms by blast

text \<open>DM XV.5, paragraphs 1–3. A substantial form counts as a substance in an incomplete sense. It
    is a simple constituent that makes matter into a substance of a particular kind. Matter
    receives this determination. An accidental form accounts for a feature of a substance that
    already exists.\<close>
lemma dm_15_05_substantial_form:
    fixes substantialAct merelyReceptive accidentalFormOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and constitutesEssentially :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and incompleteSubstance :: "'a \<Rightarrow> bool"
      and f m whole :: "'a"
    assumes premise_form: "substantialAct f m \<and> constitutesEssentially f m whole"
      and premise_distinction: "substantialAct f m \<longrightarrow> incompleteSubstance f \<and> \<not> merelyReceptive f m"
      and premise_accident: "accidentalFormOf f whole \<longrightarrow> \<not> constitutesEssentially f m whole"
    shows "incompleteSubstance f \<and> \<not> merelyReceptive f m \<and> \<not> accidentalFormOf f whole"
  using assms by blast

text \<open>DM XV.6, paragraphs 2–7, 9–10. A form acts as a formal cause when it is united to suitably
    disposed matter. The soul illustrates the need for that condition. On Suárez’s account a
    separated rational soul exists, yet its mere existence does not suffice for it to constitute
    an actual living body.\<close>
lemma dm_15_06_union_as_formal_causality:
    fixes formallyCauses actuallyGivesFormTo unitedTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and formExists :: "'a \<Rightarrow> bool"
      and f m :: "'a"
    assumes premise_exercise: "formallyCauses f m \<longleftrightarrow> actuallyGivesFormTo f m"
      and premise_union: "actuallyGivesFormTo f m \<longleftrightarrow> unitedTo f m"
      and premise_separated: "formExists f \<and> \<not> unitedTo f m"
    shows "(formallyCauses f m \<longleftrightarrow> unitedTo f m) \<and> formExists f \<and> \<not> formallyCauses f m"
  using assms by blast

text \<open>DM XV.7, paragraphs 2–5, 8–10. One union accounts both for matter’s having a particular form
    and for the existence of the resulting substance. The complete substance is the whole effect.
    Describing how its matter is determined gives a second description of the work of that union.\<close>
lemma dm_15_07_one_formal_union:
    fixes unites determinesMatterThroughUnion composedFrom constitutesThrough :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and u f m whole :: "'a"
    assumes premise_union: "unites u f m"
      and premise_actuation: "unites u f m \<longrightarrow> determinesMatterThroughUnion f m u"
      and premise_composite: "composedFrom whole m f"
      and premise_constitution: "determinesMatterThroughUnion f m u \<and> composedFrom whole m f \<longrightarrow> constitutesThrough f whole u"
    shows "\<exists> v. determinesMatterThroughUnion f m v \<and> constitutesThrough f whole v"
  using assms by blast

text \<open>DM XV.8, paragraphs 7–9, 13, 17–21. Matter retains its own existence as a constituent when
    one form replaces another. Suárez favors the view that having some form is a necessary
    natural condition of matter’s existence. That requirement alone leaves open whether the form
    also actively sustains matter in existence.\<close>
lemma dm_15_08_natural_dependence_on_form:
    fixes canRemainAfterLoss suppliesExistenceAsAConstituent informedBy :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and naturallyExists :: "'a \<Rightarrow> bool"
      and m f :: "'a"
    assumes premise_persistence: "canRemainAfterLoss m f"
      and premise_gift: "suppliesExistenceAsAConstituent f m \<longrightarrow> \<not> canRemainAfterLoss m f"
      and premise_natural_order: "naturallyExists m \<longrightarrow> (\<exists> g. informedBy m g)"
      and premise_existence: "naturallyExists m"
    shows "\<not> suppliesExistenceAsAConstituent f m \<and> (\<exists> g. informedBy m g)"
  using assms by blast

text \<open>DM XV.9, paragraphs 1, 3–7, 10. Matter has a reality distinct from form. If its need for a
    form is a natural condition that God can supply, God can sustain it separately. Material
    forms may likewise be preserved supernaturally. A rational soul has a natural capacity to
    exist separately.\<close>
lemma dm_15_09_separate_conservation:
    fixes distinctEntities godSuppliesNaturalDependence canSustainSeparately cannotPossiblyExistApart :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m f :: "'a"
    assumes premise_distinct: "distinctEntities m f"
      and premise_dependence: "godSuppliesNaturalDependence m f"
      and premise_preservation: "distinctEntities m f \<and> godSuppliesNaturalDependence m f \<longrightarrow> canSustainSeparately m f"
      and premise_necessary: "cannotPossiblyExistApart m f \<longrightarrow> \<not> canSustainSeparately m f"
    shows "canSustainSeparately m f \<and> \<not> cannotPossiblyExistApart m f"
  using assms by blast

text \<open>DM XV.9, paragraphs 1, 3–7. For the rational soul, separate existence follows from its own
    nature. A material form or matter could exist separately only if God supplied a dependence
    normally met through union. This exception leaves their ordinary natural dependence in place.\<close>
lemma dm_15_09_distinct_modes_of_separation:
    fixes rationalSoul materialForm :: "'a \<Rightarrow> bool"
      and canExistApartByNature godCanSupplyNaturalDependence godCanSustainSeparately :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and soul form matter :: "'a"
    assumes premise_immaterial: "rationalSoul soul"
      and premise_subsistence: "rationalSoul soul \<longrightarrow> canExistApartByNature soul matter"
      and premise_created_form: "materialForm form \<and> godCanSupplyNaturalDependence form matter"
      and premise_divine_power: "godCanSupplyNaturalDependence form matter \<longrightarrow> godCanSustainSeparately form matter"
      and premise_natural_need: "materialForm form \<longrightarrow> \<not> canExistApartByNature form matter"
    shows "canExistApartByNature soul matter \<and> godCanSustainSeparately form matter \<and> \<not> canExistApartByNature form matter"
  using assms by blast

text \<open>DM XV.10, paragraphs 1, 19–26, 43–48, 58–60. A complete substantial form already makes a body
    a substance of a determinate kind. In the ordinary natural order, this excludes a second
    complete form in the same matter. Suárez allows parts with the same kind of form and leaves
    room for an extraordinary union through divine power.\<close>
lemma dm_15_10_unity_of_substantial_form:
    fixes naturalCompleteFormOf makesCompleteMemberOfKind :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and f g m :: "'a"
    assumes premise_completion: "naturalCompleteFormOf f m \<longrightarrow> makesCompleteMemberOfKind f m"
      and premise_first: "naturalCompleteFormOf f m"
      and premise_exclusive: "\<forall> x. makesCompleteMemberOfKind f m \<and> naturalCompleteFormOf x m \<longrightarrow> x = f"
      and premise_second: "naturalCompleteFormOf g m"
    shows "g = f"
  using assms by blast

text \<open>DM XV.10, paragraphs 59–60. A second complete form has no naturally available subject in
    matter already constituted as a substance. Suárez nevertheless allows an extraordinary second
    union under the hypothesis of God’s absolute power. What nature precludes and what God could
    bring about are separate claims.\<close>
lemma dm_15_10_natural_and_extraordinary_union:
    fixes hasCompleteForm canNaturallyAddCompleteForm permitsDistinctExtraordinaryUnion canBeDivinelyUnited :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m f g :: "'a"
    assumes premise_actual: "hasCompleteForm m f \<and> g \<noteq> f"
      and premise_nature: "hasCompleteForm m f \<and> g \<noteq> f \<longrightarrow> \<not> canNaturallyAddCompleteForm m g"
      and premise_extraordinary: "permitsDistinctExtraordinaryUnion m g"
      and premise_divine: "permitsDistinctExtraordinaryUnion m g \<longrightarrow> canBeDivinelyUnited m g"
    shows "\<not> canNaturallyAddCompleteForm m g \<and> canBeDivinelyUnited m g"
  using assms by blast

text \<open>DM XV.11, paragraphs 3–8, 12–18, 20–24. The complete essence describes what the whole
    substance is. Formal causation within nature requires a form that determines a distinct
    receptive subject. Neither the essence predicated of the whole nor its defining specific
    difference plays that role. Dividing a definition into genus and difference analyzes its
    content.\<close>
lemma dm_15_11_metaphysical_form:
    fixes physicallyInforms givesFormToDistinctSubject completeEssenceOf specificDifferenceOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and nature difference thing :: "'a"
    assumes premise_physical: "\<forall> x. physicallyInforms x thing \<longrightarrow> givesFormToDistinctSubject x thing"
      and premise_whole: "completeEssenceOf nature thing \<and> \<not> givesFormToDistinctSubject nature thing"
      and premise_logical: "specificDifferenceOf difference thing \<and> \<not> givesFormToDistinctSubject difference thing"
    shows "\<not> physicallyInforms nature thing \<and> \<not> physicallyInforms difference thing"
  using assms by blast

text \<open>DM XV.11, paragraphs 20–24, 28. A species has a determinate complete essence. If each
    defining difference required a further defining difference without end, the definition could
    never specify that essence completely. The argument concerns essential differences within the
    definition of that species.\<close>
lemma dm_15_11_termination_of_essential_differences:
    fixes hasDeterminateEssence canHaveCompleteDefinition requiresEndlessDefiningDifferences :: "'a \<Rightarrow> bool"
      and species :: "'a"
    assumes premise_essence: "hasDeterminateEssence species"
      and premise_definition: "hasDeterminateEssence species \<longrightarrow> canHaveCompleteDefinition species"
      and premise_regress: "requiresEndlessDefiningDifferences species \<longrightarrow> \<not> canHaveCompleteDefinition species"
    shows "\<not> requiresEndlessDefiningDifferences species"
  using assms by blast

end
