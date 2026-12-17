import Scholasticism.Aquinas.KindsAndInstancesInTheComparisonOfProdigalityDisputed
import Scholasticism.Aquinas.EquityAndTheLetter
import Scholasticism.Aquinas.MoralForceOfLaw

namespace Aquinas.EquityLegislativeIntentionAndTheScopeOfJudgmentDisputed

/-- II-II.120.1, arg. 1. The objector takes equity to remove what is just by law and to oppose severity. To exclude it as a virtue one must identify what the written rule determines with what justice requires in this case. -/
theorem the_charge_that_equity_displaces_a_virtue_presupposes_that_departure_from_the_letter_is_departure_from_justice
    {A : Type}
    (departsLetter defeatsJustice virtuous : A → Prop)
    (act : A)
    (exceptional : departsLetter act)
    (identification : ∀ a, departsLetter a → defeatsJustice a)
    (compatibility : ∀ a, virtuous a → ¬ defeatsJustice a) :
    ¬ virtuous act := fun h => compatibility act h (identification act exceptional)

/-- II-II.120.1, arg. 2. The objection cites Augustine’s distinction between deciding what law to enact and administering an enacted law. The earlier passage proves its narrower claim about revision. Whether equity amounts to revision remains the question. -/
theorem augustines_distinction_between_applying_an_established_law_and_revising_it_survives_in_the_objection
    {P R : Type}
    (chargedWithApplication mayRevise : P → R → Prop)
    (judge : P)
    (law : R)
    (office : chargedWithApplication judge law)
    (limitation : ¬ mayRevise judge law) :
    ¬ (∀ p r, chargedWithApplication p r → mayRevise p r) := Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed.augustine_distinguishes_the_decision_to_institute_a_temporal_law_from_a_judges_commission_to_apply_it chargedWithApplication mayRevise judge law office limitation

/-- II-II.120.1, arg. 3. The passage cites the imperial code on the ruler’s interpretive office. Its conclusion depends on including every act of equity within that reserved activity. -/
theorem the_objection_from_reserved_interpretation_requires_every_equitable_application_to_count_as_authoritative_interpretation
    {A : Type}
    (equitable reservedInterpretation authorized : A → Prop)
    (decisionAct : A)
    (act : equitable decisionAct)
    (inclusion : ∀ a, equitable a → reservedInterpretation a)
    (reservation : ∀ a, reservedInterpretation a → authorized a) :
    authorized decisionAct := reservation decisionAct (inclusion decisionAct act)

/-- II-II.120.1, s. c.. The contrary cites Ethics 5 for its treatment of equity as a virtue. The grounds concerning particular cases and the common good belong to the answer. -/
theorem aristotles_classification_in_ethics_five_treats_equity_as_a_virtue
    {V : Type}
    (presentedAsVirtue countedAmongVirtues : V → Prop)
    (equity : V)
    (ethics : presentedAsVirtue equity)
    (reading : ∀ v, presentedAsVirtue v → countedAmongVirtues v) :
    countedAmongVirtues equity := reading equity ethics

/-- II-II.120.1, ad 1. Aquinas distinguishes strict justice from the determination usually made in the letter. The earlier treatise on law proves a sufficient instance of his distinction, an urgent case where literal compliance would harm the common end and consultation is unavailable. -/
theorem a_literal_application_harming_the_common_end_can_fall_under_the_earlier_urgent_exception
    {A : Type}
    (literalHarms urgent cannotConsult exemptLiteral : A → Prop)
    (caseAct : A)
    (harm : literalHarms caseAct)
    (immediacy : urgent caseAct)
    (haste : ∀ a, urgent a → cannotConsult a)
    (commonEnd : ∀ a, literalHarms a → cannotConsult a → exemptLiteral a) :
    exemptLiteral caseAct := Aquinas.MoralForceOfLaw.urgent_exception_follows_the_purpose_of_the_common_rule literalHarms urgent cannotConsult exemptLiteral caseAct harm immediacy haste commonEnd

/-- II-II.120.1, ad 2. The reply distinguishes judgment on the goodness of the enactment from judgment about its application here. The conjunction of a sound general enactment with a divergent particular purpose suffices to make the distinction precise. -/
theorem a_counterexample_to_an_unrestricted_literal_ruling_is_consistent_with_the_general_justification_of_the_statute
    {C : Type}
    (conformsToCommonEnd literalCompliance : C → Prop)
    (lawWellEnacted : Prop)
    (exceptional : C)
    (law : lawWellEnacted)
    (letter : literalCompliance exceptional)
    (purpose : ¬ conformsToCommonEnd exceptional) :
    lawWellEnacted ∧ ¬ (∀ c, literalCompliance c → conformsToCommonEnd c) := ⟨law,fun h => purpose (h exceptional letter)⟩

/-- II-II.120.1, ad 3. Aquinas reserves departure in doubtful matters for determination by the ruler and describes manifest cases as matters of execution. The proof shows that the rule requiring an interpretive determination in doubt need not reach a manifest case. -/
theorem manifest_application_and_authoritative_interpretation_in_doubt_have_different_conditions
    {C : Type}
    (manifest doubtful requiresInterpretation : C → Prop)
    (caseAct : C)
    (clearCase : manifest caseAct)
    (distinct : ∀ c, manifest c → ¬ doubtful c)
    (domain : ∀ c, requiresInterpretation c → doubtful c) :
    ¬ requiresInterpretation caseAct := fun h => distinct caseAct clearCase (domain caseAct h)

/-- II-II.120.2, arg. 1. The objector says that equity ranges more broadly than particular justice but can go beyond written law. The exclusion works only if the proposed division is exhaustive under those very senses. -/
theorem elimination_of_particular_and_legal_justice_depends_on_a_narrow_sense_of_legality
    {A : Type}
    (justice particular literalLegal : A → Prop)
    (equity : A)
    (division : ∀ a, justice a → particular a ∨ literalLegal a)
    (broadReach : ¬ particular equity)
    (beyondLetter : ¬ literalLegal equity) :
    ¬ justice equity := fun h => (division equity h).elim broadReach beyondLetter

/-- II-II.120.2, arg. 2. The objection takes the priority suggested by the name of equity to contradict its being a part. The argument presupposes the sense of part appropriate to a subordinate virtue. -/
theorem the_rank_objection_assumes_every_part_of_a_virtue_to_be_a_secondary_associate
    {V : Type}
    (partOf rankedLower : V → V → Prop)
    (equity justice : V)
    (subordination : ∀ v w, partOf v w → rankedLower v w)
    (allegedPriority : ¬ rankedLower equity justice) :
    ¬ partOf equity justice := fun h => allegedPriority (subordination equity justice h)

/-- II-II.120.2, arg. 3. The objector appeals to the Latin modestia and Greek epieikeia in Philippians 4. To transfer a classification under temperance one needs the relevant senses to identify the same virtue. -/
theorem a_shared_translation_in_philippians_implies_identity_of_virtues_only_under_a_one_to_one_semantics
    {V W : Type}
    (namedBy : V → W → Prop)
    (equity modesty : V)
    (word : W)
    (equityWord : namedBy equity word)
    (modestyWord : namedBy modesty word)
    (uniqueness : ∀ v w n, namedBy v n → namedBy w n → v = w) :
    equity = modesty := uniqueness equity modesty word equityWord modestyWord

/-- II-II.120.2, s. c.. The contrary cites the equitable as a kind of just thing. The article’s argument explains how it can fall within justice and direct a particular use of the legal rule. -/
theorem aristotles_classification_as_a_kind_of_justice_allows_equity_to_direct_an_application_of_the_letter
    {A : Type}
    (equitable servesDueRight isJustice directsLetter : A → Prop)
    (decisionAct : A)
    (equity : equitable decisionAct)
    (due : ∀ a, equitable a → servesDueRight a)
    (genus : ∀ a, servesDueRight a → isJustice a)
    (priority : ∀ a, equitable a → directsLetter a) :
    isJustice decisionAct ∧ directsLetter decisionAct := Aquinas.EquityAndTheLetter.equity_can_be_justice_and_govern_a_particular_application_of_the_letter equitable servesDueRight isJustice directsLetter decisionAct equity due genus priority

/-- II-II.120.2, ad 1. Aquinas includes equity under legal justice in the wide sense and distinguishes it from observance of the letter alone. An exceptional case satisfying the intended end exhibits the precise difference in extension. -/
theorem obedience_to_the_laws_intended_end_yields_a_broader_class_than_obedience_to_its_words_alone
    {C : Type}
    (followsWords followsEnd legalBroad : C → Prop)
    (caseAct : C)
    (wide : ∀ c, legalBroad c ↔ followsWords c ∨ followsEnd c)
    (purpose : followsEnd caseAct)
    (diverges : ¬ followsWords caseAct) :
    legalBroad caseAct ∧ ¬ followsWords caseAct := ⟨(wide caseAct).mpr (Or.inr purpose),diverges⟩

/-- II-II.120.2, ad 2. Aquinas points out that equity is itself a kind of justice. If strict superiority is irreflexive, equity cannot outrank every instance of justice, whatever its priority over literal legal justice. -/
theorem being_better_than_one_kind_of_justice_does_not_make_equity_better_than_every_kind_of_justice
    {V : Type}
    (justice : V → Prop)
    (better : V → V → Prop)
    (equity : V)
    (included : justice equity)
    (irreflexive : ∀ v, ¬ better v v) :
    ¬ (∀ v, justice v → better equity v) := fun h => irreflexive equity (h equity included)

/-- II-II.120.2, ad 3. Aquinas understands the translation in Philippians through a likeness among kinds of moderation. Observance of legal words and the outward ordering of life are the respective objects specified in the reply. -/
theorem moderation_of_legal_observance_and_moderation_of_outward_comportment_can_have_distinct_objects
    {V O : Type}
    (objectOf : V → O)
    (equity modesty : V)
    (legalWords outwardConduct : O)
    (one : objectOf equity = legalWords)
    (other : objectOf modesty = outwardConduct)
    (distinct : legalWords ≠ outwardConduct) :
    equity ≠ modesty := fun h => distinct (one.symm.trans ((congrArg objectOf h).trans other))

end Aquinas.EquityLegislativeIntentionAndTheScopeOfJudgmentDisputed
