theory CausesXIII
  imports Main
begin

text \<open>DM XIII.1, paragraphs 4–5, 8, 10–12. If one substance really becomes another, something must
    persist through the change. Suárez also assumes that the search for what underlies each
    candidate subject comes to an end. Together these premises yield a subject that requires no
    deeper material subject. He calls it prime matter.\<close>
lemma dm_13_01_first_subject:
    fixes subject underlies supports firstMatterOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and change :: "'a"
    assumes premise_change_subject: "\<exists> x. subject x change"
      and premise_termination: "\<forall> x. subject x change \<longrightarrow> (\<exists> y. underlies y change \<and> \<not> (\<exists> z. supports z y))"
      and premise_first_subject: "\<forall> y. underlies y change \<and> \<not> (\<exists> z. supports z y) \<longrightarrow> firstMatterOf y change"
    shows "\<exists> y. firstMatterOf y change"
  using assms by blast

text \<open>DM XIII.2, paragraphs 6–9. If two substances can change into each other, the matter available
    to each must be of the same kind. This gives terrestrial substances a common kind of matter.
    Their different substantial forms account for the differences between the complete
    substances.\<close>
lemma dm_13_02_one_kind_of_matter:
    fixes interconvertible materialKindOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a b :: "'a"
    assumes premise_convertible: "interconvertible a b"
      and premise_persistence: "interconvertible a b \<longrightarrow> (\<exists> m. materialKindOf m a \<and> materialKindOf m b)"
      and premise_determination: "\<forall> m n x. materialKindOf m x \<and> materialKindOf n x \<longrightarrow> m = n"
    shows "\<forall> m n. materialKindOf m a \<and> materialKindOf n b \<longrightarrow> m = n"
  using assms by metis

text \<open>DM XIII.3, paragraphs 6–9, 13, 17–19, 23. Any complete body has a form that makes it a
    particular kind of substance. Prime matter can survive the loss of any such form.
    Consequently neither an element nor an underlying body with an invariable bodily form can
    play the role of prime matter. What persists is matter’s own nature as a subject of change.\<close>
lemma dm_13_03_incomplete_subject:
    fixes primeMatter completeBody alreadyHasPermanentBodilyForm :: "'a \<Rightarrow> bool"
      and permanentSubstantialForm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m :: "'a"
    assumes premise_first_subject: "primeMatter m"
      and premise_stripping: "primeMatter m \<longrightarrow> \<not> (\<exists> f. permanentSubstantialForm f m)"
      and premise_complete_body: "completeBody m \<longrightarrow> (\<exists> f. permanentSubstantialForm f m)"
      and premise_generic_form: "alreadyHasPermanentBodilyForm m \<longrightarrow> (\<exists> f. permanentSubstantialForm f m)"
    shows "\<not> completeBody m \<and> \<not> alreadyHasPermanentBodilyForm m"
  using assms by blast

text \<open>DM XIII.4, paragraphs 9, 13, 15–17. Generation requires matter already available to undergo
    change. It cannot account for the first material subject. Since that subject actually exists
    and owes its existence to God, Suárez concludes that it is created. It can remain dependent
    on its creator throughout every natural transformation.\<close>
lemma dm_13_04_matter_created:
    fixes reallyUnderliesChange actuallyExists generated producedByGod created :: "'a \<Rightarrow> bool"
      and priorSubject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m :: "'a"
    assumes premise_first_subject: "reallyUnderliesChange m \<and> \<not> (\<exists> y. priorSubject y m)"
      and premise_actual_subject: "reallyUnderliesChange m \<longrightarrow> actuallyExists m"
      and premise_generation: "generated m \<longrightarrow> (\<exists> y. priorSubject y m)"
      and premise_contingency: "actuallyExists m \<longrightarrow> producedByGod m"
      and premise_production: "producedByGod m \<longrightarrow> generated m \<or> created m"
    shows "actuallyExists m \<and> created m \<and> \<not> generated m"
  using assms by blast

text \<open>DM XIII.4, paragraphs 13, 15–17. When a natural substance comes into or goes out of
    existence, its matter survives the exchange of forms. Generating or destroying that very
    subject would exceed what such a natural change can do. Throughout the change, matter
    continues to depend on its creator.\<close>
lemma dm_13_04_natural_incorruptibility:
    fixes isNaturalSubstantialChange createdSubject dependsOnFirst :: "'a \<Rightarrow> bool"
      and exchangesFormsIn persistsThrough isNaturallyDestroyedIn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m change :: "'a"
    assumes premise_change_of_form: "isNaturalSubstantialChange change \<longrightarrow> exchangesFormsIn change m"
      and premise_substratum: "exchangesFormsIn change m \<longrightarrow> persistsThrough m change"
      and premise_loss_of_subject: "isNaturallyDestroyedIn m change \<longrightarrow> \<not> persistsThrough m change"
      and premise_occurrence: "isNaturalSubstantialChange change"
      and premise_origin: "createdSubject m \<longrightarrow> dependsOnFirst m"
      and premise_created: "createdSubject m"
    shows "persistsThrough m change \<and> \<not> isNaturallyDestroyedIn m change \<and> dependsOnFirst m"
  using assms by blast

text \<open>DM XIII.5, paragraphs 7, 9–14. Something must actually exist to receive a form. Calling prime
    matter pure potentiality describes its contribution to a substance. It supplies the capacity
    for a substantial form and contains no substantial form of its own.\<close>
lemma dm_13_05_pure_receptive_potency:
    fixes realSubject onlyReceivesForm actuallyExists contributesOnlyCapacityToReceiveForm :: "'a \<Rightarrow> bool"
      and intrinsicallyIncludesAct :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m :: "'a"
    assumes premise_matter: "realSubject m \<and> onlyReceivesForm m"
      and premise_reality: "realSubject m \<longrightarrow> actuallyExists m"
      and premise_receptivity: "onlyReceivesForm m \<longrightarrow> \<not> (\<exists> f. intrinsicallyIncludesAct m f)"
      and premise_purity: "contributesOnlyCapacityToReceiveForm m \<longleftrightarrow> onlyReceivesForm m \<and> \<not> (\<exists> f. intrinsicallyIncludesAct m f)"
    shows "actuallyExists m \<and> contributesOnlyCapacityToReceiveForm m"
  using assms by blast

text \<open>DM XIII.6, paragraphs 1–4. A real material subject can itself be an object of knowledge.
    Humans normally infer its existence from change and understand it partly through what it
    lacks. Knowing matter completely would also require knowing the form that it is by nature
    capable of receiving.\<close>
lemma dm_13_06_knowledge_of_matter:
    fixes realSubject directlyKnowable inferredFromChanges canFormASpecificConceptOf fullyUnderstood understoodInRelationToForm :: "'a \<Rightarrow> bool"
      and m :: "'a"
    assumes premise_reality: "realSubject m \<longrightarrow> directlyKnowable m"
      and premise_matter: "realSubject m"
      and premise_inference: "inferredFromChanges m \<longrightarrow> canFormASpecificConceptOf m"
      and premise_experience: "inferredFromChanges m"
      and premise_comprehension: "fullyUnderstood m \<longrightarrow> understoodInRelationToForm m"
      and premise_limitation: "\<not> understoodInRelationToForm m"
    shows "directlyKnowable m \<and> canFormASpecificConceptOf m \<and> \<not> fullyUnderstood m"
  using assms by blast

text \<open>DM XIII.7, paragraphs 3–5, 8–9. Matter supports a substantial change and the material form
    that results. The complete thing produced is the substance composed of matter and form. A
    rational soul also needs matter to give form to a body, although its own continued existence
    has a different explanation.\<close>
lemma dm_13_07_effects_of_matter:
    fixes inheresIn producedFromSubject isMaterialConstituentOf materiallyCauses :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m g f whole :: "'a"
    assumes premise_generation: "inheresIn g m"
      and premise_form: "producedFromSubject f m"
      and premise_composition: "isMaterialConstituentOf m whole"
      and premise_support: "\<forall> x. inheresIn x m \<or> producedFromSubject x m \<or> isMaterialConstituentOf m x \<longrightarrow> materiallyCauses m x"
    shows "materiallyCauses m g \<and> materiallyCauses m f \<and> materiallyCauses m whole"
  using assms by blast

text \<open>DM XIII.7, paragraphs 3–5, 8–9. A material form drawn from matter depends on that matter for
    coming to exist. The rational soul depends on matter in a more limited respect. It needs a
    body to exercise its role as that body’s form. The claim about forming a body therefore
    cannot establish dependence for the soul’s own existence.\<close>
lemma dm_13_07_soul_as_informing:
    fixes subsistsApartFrom informs producedFromSubject dependsForExistenceOn needsMatterToFormBody :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and soul material m :: "'a"
    assumes premise_soul_rule: "subsistsApartFrom soul m \<and> informs soul m"
      and premise_form: "producedFromSubject material m"
      and premise_production: "producedFromSubject material m \<longrightarrow> dependsForExistenceOn material m"
      and premise_subsistence: "subsistsApartFrom soul m \<longrightarrow> \<not> dependsForExistenceOn soul m"
      and premise_information: "informs soul m \<longrightarrow> needsMatterToFormBody soul m"
    shows "dependsForExistenceOn material m \<and> needsMatterToFormBody soul m \<and> \<not> dependsForExistenceOn soul m"
  using assms by blast

text \<open>DM XIII.8, paragraphs 4–10. If an incidental feature alone joined matter to a substantial
    form, the resulting unity would itself be incidental. Suárez concludes that actually existing
    matter receives the form through its own nature. Matter must be intimately present to the
    form, and quantity adds no universal requirement.\<close>
lemma dm_13_08_reception_by_essence:
    fixes receivesThroughItsOwnNature receivesThroughAnAddedProperty receivesThroughAnAdditionalMode accidentalUnion :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and canLoseItsCapacityToReceive :: "'a \<Rightarrow> bool"
      and m f :: "'a"
    assumes premise_alternatives: "receivesThroughItsOwnNature m f \<or> receivesThroughAnAddedProperty m f \<or> receivesThroughAnAdditionalMode m f"
      and premise_accident_mediates: "receivesThroughAnAddedProperty m f \<longrightarrow> accidentalUnion m f"
      and premise_substantial: "\<not> accidentalUnion m f"
      and premise_mode_separable: "receivesThroughAnAdditionalMode m f \<longrightarrow> canLoseItsCapacityToReceive m"
      and premise_receptive_essence: "\<not> canLoseItsCapacityToReceive m"
    shows "receivesThroughItsOwnNature m f"
  using assms by blast

text \<open>DM XIII.8, paragraphs 7–10. A subject may have the capacity to receive a form while doing
    nothing to constitute a particular substance. For matter actually to make that contribution,
    it must exist and be immediately united to the form it receives.\<close>
lemma dm_13_08_proximity_and_existence:
    fixes materiallyCauses actuallyReceives directlyPresentToForm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and actuallyExists :: "'a \<Rightarrow> bool"
      and m f :: "'a"
    assumes premise_exercise: "materiallyCauses m f \<longrightarrow> actuallyReceives m f"
      and premise_actuality: "actuallyReceives m f \<longrightarrow> actuallyExists m"
      and premise_inherence: "actuallyReceives m f \<longrightarrow> directlyPresentToForm m f"
    shows "materiallyCauses m f \<longrightarrow> actuallyExists m \<and> directlyPresentToForm m f"
  using assms by blast

text \<open>DM XIII.9, paragraphs 5–10, 13, 15–16. During generation, matter receives the new form. Once
    the substance exists, the form continues to depend on its union with that matter. The same
    union can account for the composite, so the account leaves open the further dispute about how
    many distinct modes of union to recognize.\<close>
lemma dm_13_09_material_causality:
    fixes changeTakesPlaceIn servesAsMaterialSubjectOfChange :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and unites composedFrom sustainsThrough constitutesThrough :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m f whole g u :: "'a"
    assumes premise_coming_to_be: "changeTakesPlaceIn g m \<longrightarrow> servesAsMaterialSubjectOfChange m g"
      and premise_generation: "changeTakesPlaceIn g m"
      and premise_constituted: "unites u f m \<and> composedFrom whole f m"
      and premise_union: "unites u f m \<longrightarrow> sustainsThrough m f u"
      and premise_whole_rule: "composedFrom whole f m \<and> sustainsThrough m f u \<longrightarrow> constitutesThrough m whole u"
    shows "servesAsMaterialSubjectOfChange m g \<and> sustainsThrough m f u \<and> constitutesThrough m whole u"
  using assms by blast

text \<open>DM XIII.10, paragraphs 8–11. Suárez reasons by analogy from naturally extended bodies to the
    supposedly incorruptible heavenly bodies of his astronomy. If natural extension requires a
    material subject, the heavens too have matter and form. The inference leaves open the
    absolute possibility of an extended substance without material parts.\<close>
lemma dm_13_10_celestial_composition:
    fixes spatiallyExtendedByNature materialSubjectRequired :: "'a \<Rightarrow> bool"
      and constitutedFrom :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and sky :: "'a"
    assumes premise_celestial_body: "spatiallyExtendedByNature sky"
      and premise_analogy: "spatiallyExtendedByNature sky \<longrightarrow> materialSubjectRequired sky"
      and premise_substantial_whole: "materialSubjectRequired sky \<longrightarrow> (\<exists> m f. constitutedFrom sky m f)"
    shows "\<exists> m f. constitutedFrom sky m f"
  using assms by blast

text \<open>DM XIII.11, paragraphs 8–14, 18, 23–26. Two portions of matter of the same kind should be
    capable of receiving the same alternative forms. If heavenly bodies cannot naturally undergo
    the transformations terrestrial bodies undergo, their matter may therefore differ in kind.
    Suárez regards the astronomical premise as probable and distinguishes it from the scriptural
    account of creation.\<close>
lemma dm_13_11_diversity_of_material_powers:
    fixes sameMaterialKind :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and receivesAlternativeForm :: "'a \<Rightarrow> bool"
      and sky earth :: "'a"
    assumes premise_same_power: "sameMaterialKind sky earth \<longrightarrow> receivesAlternativeForm earth \<longrightarrow> receivesAlternativeForm sky"
      and premise_elementary: "receivesAlternativeForm earth"
      and premise_incorruptible: "\<not> receivesAlternativeForm sky"
    shows "\<not> sameMaterialKind sky earth"
  using assms by blast

text \<open>DM XIII.12, paragraphs 3–6. Within the preceding astronomical hypothesis, Suárez ranks a
    capacity to receive a more perfect, inseparable form above a capacity open even to the least
    perfect form. The comparison depends on the kind of fulfillment available to the matter. A
    larger range of alternatives alone does not determine its rank.\<close>
lemma dm_13_12_perfection_of_matter:
    fixes receivesMorePerfectInseparableForm capacityAlsoForLeastPerfectForm :: "'a \<Rightarrow> bool"
      and hasHigherRankedReceptiveCapacity morePerfectMatter :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and sky earth :: "'a"
    assumes premise_celestial: "receivesMorePerfectInseparableForm sky"
      and premise_elementary: "capacityAlsoForLeastPerfectForm earth"
      and premise_rank: "receivesMorePerfectInseparableForm sky \<and> capacityAlsoForLeastPerfectForm earth \<longrightarrow> hasHigherRankedReceptiveCapacity sky earth"
      and premise_measure: "hasHigherRankedReceptiveCapacity sky earth \<longrightarrow> morePerfectMatter sky earth"
    shows "morePerfectMatter sky earth"
  using assms by blast

text \<open>DM XIII.13, paragraphs 1–3, 5–6. Creating a celestial body as a whole requires no material
    subject already available to God. Within the same creative action the form still depends on
    the matter it informs. Dependence within the created whole therefore gives no reason to
    classify the creation of the whole as generation from prior matter.\<close>
lemma dm_13_13_total_and_partial_creation:
    fixes presupposes producesFormIn materiallyDepends :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and generation :: "'a \<Rightarrow> bool"
      and whole part m :: "'a"
    assumes premise_creation: "\<not> (\<exists> x. presupposes whole x)"
      and premise_generation_rule: "generation whole \<longrightarrow> (\<exists> x. presupposes whole x)"
      and premise_concreation: "producesFormIn part m"
      and premise_reception: "producesFormIn part m \<longrightarrow> materiallyDepends part m"
    shows "\<not> generation whole \<and> materiallyDepends part m"
  using assms by blast

text \<open>DM XIII.14, paragraphs 8–11, 14–17. Matter would have to contribute something to the
    existence or activity of an incorporeal substance. Suárez argues that a complete spiritual
    substance needs no material subject to exist, to understand, or to change location. Its
    status as a creature alone supplies no reason to give it material parts.\<close>
lemma dm_13_14_incorporeal_substances:
    fixes completeCreatedSpirit :: "'a \<Rightarrow> bool"
      and naturalMaterialFunction substantialMatterOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and spirit :: "'a"
    assumes premise_spiritual: "completeCreatedSpirit spirit"
      and premise_independence: "completeCreatedSpirit spirit \<longrightarrow> \<not> (\<exists> m. naturalMaterialFunction m spirit)"
      and premise_teleology: "\<forall> m. substantialMatterOf m spirit \<longrightarrow> naturalMaterialFunction m spirit"
    shows "completeCreatedSpirit spirit \<and> \<not> (\<exists> m. substantialMatterOf m spirit)"
  using assms by blast

text \<open>DM XIII.14, paragraphs 14–16. For complete natural substances, Suárez connects material
    composition with a natural capacity for bodily dimensions. The argument uses both the
    exclusion of matter from spiritual substances and the bodily character of natural quantity.
    Different kinds of matter can still share this connection.\<close>
lemma dm_13_14_matter_and_connatural_quantity:
    fixes completeSubstance corporeal incorporeal materiallyComposite naturallyHasBodilyDimensions :: "'a \<Rightarrow> bool"
      and x :: "'a"
    assumes premise_division: "completeSubstance x \<longrightarrow> corporeal x \<or> incorporeal x"
      and premise_created: "completeSubstance x"
      and premise_spirit: "incorporeal x \<longrightarrow> \<not> materiallyComposite x"
      and premise_body: "corporeal x \<longleftrightarrow> naturallyHasBodilyDimensions x"
      and premise_quantified_body: "naturallyHasBodilyDimensions x \<longrightarrow> materiallyComposite x"
    shows "materiallyComposite x \<longleftrightarrow> naturallyHasBodilyDimensions x"
  using assms by blast

end
