import Scholasticism.Aquinas.ConsentTheSubjectOfVirtueAndPaulsMetaphorOfFidelityDisputed

namespace Aquinas.OneSenseDifferentEndsAndTheMoralInterpretationOfAnOutwardSignDisputed

/-- II-II.151.3, arg. 1. The objection takes the common sense of touch to give a single genus for the two moral practices. A difference in operation despite the common modality supplies a counterexample to the assumed identification. -/
theorem a_common_sense_modality_does_not_identify_the_operations_to_which_two_pleasures_belong
    {A S E : Type}
    (modality : A → S)
    (operationEnd : A → E)
    (first second : A)
    (singleSense : modality first = modality second)
    (difference : operationEnd first ≠ operationEnd second) :
    ¬ (∀ x y, modality x = modality y → operationEnd x = operationEnd y) := fun h => difference (h first second singleSense)

/-- II-II.151.3, arg. 2. The objector invokes Aristotle on the analogy of childhood and the shared need for restraint. A common rationale can link distinct habits without showing that having that feature is sufficient to be the same habit. -/
theorem a_common_analogy_of_education_or_restraint_is_insufficient_to_identify_the_two_habits_it_illuminates
    {V : Type}
    (requiresRestraint : V → Prop)
    (first second : V)
    (firstCase : requiresRestraint first)
    (secondCase : requiresRestraint second)
    (distinct : first ≠ second) :
    ¬ (∀ x y, requiresRestraint x → requiresRestraint y → x = y) := fun h => distinct (h first second firstCase secondCase)

/-- II-II.151.3, arg. 3. The objection uses Jerome’s image of allied vices and compares the relation of certain other senses to touch. An orientation of one act to another virtue’s end can coexist with the distinctive proper end of the first virtue. -/
theorem the_ordering_of_one_virtue_to_another_can_be_a_relation_of_service_between_distinct_virtues
    {V E : Type}
    (serves : V → E → Prop)
    (properEnd : V → E)
    (abstinence chastity : V)
    (further : serves abstinence (properEnd chastity))
    (other : properEnd abstinence ≠ properEnd chastity) :
    serves abstinence (properEnd chastity) ∧ abstinence ≠ chastity := ⟨further,fun h => other (congrArg properEnd h)⟩

/-- II-II.151.3, s. c.. The contrary reads 2 Corinthians 6 as distinguishing the two. Aquinas grounds the distinction in the operations perfected by the pleasures, nourishment of the individual and generation for the preservation of the species. -/
theorem pauls_distinction_of_fasting_and_chastity_agrees_with_the_distinction_by_the_ends_of_their_respective_operations
    {V E : Type}
    (properEnd : V → E)
    (abstinence chastity : V)
    (nourishment generation : E)
    (first : properEnd abstinence = nourishment)
    (second : properEnd chastity = generation)
    (distinction : nourishment ≠ generation) :
    abstinence ≠ chastity := Aquinas.ChastityAndSignification.different_operations_and_ends_differentiate_chastity_from_abstinence properEnd abstinence chastity nourishment generation first second distinction

/-- II-II.151.3, ad 1. The reply locates the difference in the use of the tangible thing rather than in the sensory capacity judging it. The earlier classification distinguishes habits by their ends even while the same sense is involved. -/
theorem one_sensory_judgment_can_accompany_different_uses_whose_ends_order_the_associated_virtues
    {V E : Type}
    (properEnd : V → E)
    (usesTouch : V → Prop)
    (abstinence chastity : V)
    (nourishment generation : E)
    (touch : usesTouch abstinence ∧ usesTouch chastity)
    (first : properEnd abstinence = nourishment)
    (second : properEnd chastity = generation)
    (different : nourishment ≠ generation) :
    usesTouch abstinence ∧ usesTouch chastity ∧ abstinence ≠ chastity := ⟨touch.1,touch.2,Aquinas.ChastityAndSignification.different_operations_and_ends_differentiate_chastity_from_abstinence properEnd abstinence chastity nourishment generation first second different⟩

/-- II-II.151.3, ad 2. Aquinas attributes an especially strong pressure on attention to a particular desire and quotes Augustine’s Soliloquies. Only given this ranking and the stated naming principle can the comparison explain the distinctive name. -/
theorem the_relative_strength_aquinas_assigns_to_an_attraction_can_explain_an_emphatic_use_of_a_name_without_changing_its_general_meaning
    {D : Type}
    (stronger needsGreaterRestraint : D → D → Prop)
    (first second : D)
    (aquinas : stronger first second)
    (comparison : ∀ x y, stronger x y → needsGreaterRestraint x y) :
    needsGreaterRestraint first second := comparison first second aquinas

/-- II-II.151.3, ad 3. The reply distinguishes independent ordering to individual preservation from additional assistance to a further end. A practice can exemplify both relations without treating the ultimate recipient of help as its only direct end. -/
theorem a_means_of_serving_a_further_virtue_can_have_an_independent_proximate_end
    {V E : Type}
    (serves : V → E → Prop)
    (properEnd : V → E)
    (abstinence : V)
    (preservation chastityEnd : E)
    (immediate : properEnd abstinence = preservation)
    (further : serves abstinence chastityEnd)
    (distinct : preservation ≠ chastityEnd) :
    serves abstinence chastityEnd ∧ properEnd abstinence ≠ chastityEnd := ⟨further,fun h => distinct (immediate.symm.trans h)⟩

/-- II-II.151.4, arg. 1. The objection relies on a term occurring as the name of a virtue to infer a numerically different virtue. Two names may refer to one habit. Identity of referent has to be decided from use. -/
theorem augustines_use_of_the_name_pudicitia_for_a_virtue_of_the_soul_does_not_alone_make_it_a_distinct_virtue_from_chastity
    {W V : Type}
    (denotes : W → V)
    (first second : W)
    (differentWords : first ≠ second)
    (synonymous : denotes first = denotes second) :
    ¬ (∀ x y, x ≠ y → denotes x ≠ denotes y) := fun h => h first second differentWords synonymous

/-- II-II.151.4, arg. 2. The objector appeals to Damascene’s account of shame and the baseness of every vice. A common predicate need not be exemplified in equal degree in every case. -/
theorem shame_before_every_base_deed_would_make_modesty_equally_related_to_every_virtue_only_if_degree_and_matter_were_irrelevant
    {V : Type}
    (base : V → Prop)
    (perceivedDisgrace : V → Nat)
    (first second : V)
    (shared : base first ∧ base second)
    (degree : perceivedDisgrace first ≠ perceivedDisgrace second) :
    ¬ (∀ x y, base x → base y → perceivedDisgrace x = perceivedDisgrace y) := fun h => degree (h first second shared.1 shared.2)

/-- II-II.151.4, arg. 3. The objection appeals to Aristotle on all forms of intemperance. A general classification alongside a specially marked case cannot imply that every case shares that particular ground. -/
theorem the_general_reproach_of_intemperance_does_not_by_itself_exclude_a_specific_address_to_a_subclass
    {V : Type}
    (intemperate speciallyMarked : V → Prop)
    (first other : V)
    (shared : intemperate first ∧ intemperate other)
    (mark : speciallyMarked first ∧ ¬ speciallyMarked other) :
    (∃ v, intemperate v ∧ speciallyMarked v) ∧ (∃ v, intemperate v ∧ ¬ speciallyMarked v) := ⟨⟨first,shared.1,mark.1⟩,⟨other,shared.2,mark.2⟩⟩

/-- II-II.151.4, s. c.. The contrary invokes an Augustinian exhortation and identifies the relevant field of action. The earlier account derives the connection of an outward sign and a disposition of reserve to the end of chastity. -/
theorem augustines_link_between_modesty_and_chastity_can_be_expressed_as_the_order_of_an_outward_sign_to_a_virtue
    {A : Type}
    (outward restrained orderedToChastity : A → Prop)
    (gesture : A)
    (visible : outward gesture)
    (measure : restrained gesture)
    (connection : ∀ a, outward a → restrained a → orderedToChastity a) :
    orderedToChastity gesture := Aquinas.ChastityAndSignification.reserve_about_outward_signs_can_express_a_circumstance_of_chastity outward restrained orderedToChastity gesture visible measure connection

/-- II-II.151.4, ad 1. The reply reads the two names as referring to the same virtue in Augustine’s usage. Substitution of equivalent names preserves a predicate of the referent, without forcing that equivalence into all uses of the terms. -/
theorem augustines_substitution_of_the_general_name_explains_why_pudicitia_can_be_called_a_virtue_in_that_passage
    {W V : Type}
    (denotes : W → V)
    (virtue : V → Prop)
    (pudicitia castitas : W)
    (text : denotes pudicitia = denotes castitas)
    (status : virtue (denotes castitas)) :
    virtue (denotes pudicitia) := text ▸ status

/-- II-II.151.4, ad 2. Aquinas appeals to the earlier account of moral beauty and reproach. If a specific wrong obscures rational measure and grounds reproach, the general attribution of some baseness to every wrongdoing does not remove that ground. -/
theorem the_general_baseness_of_fault_and_the_special_reproach_aquinas_associates_with_intemperance_can_coexist
    {A : Type}
    (obscures lacksBeauty reproachable : A → Prop)
    (excess : A)
    (matter : obscures excess)
    (order : ∀ a, obscures a → lacksBeauty a)
    (principle : ∀ a, lacksBeauty a → reproachable a) :
    reproachable excess := Aquinas.FailuresOfTemperance.the_loss_of_rational_measure_explains_a_ground_of_reproach obscures lacksBeauty reproachable excess matter order principle

/-- II-II.151.4, ad 3. The reply cites two grounds, the partial independence of certain bodily movements from voluntary command and the degree of absorption of attention he attributes to the pleasure. These premises qualify the inference and do not make an involuntary movement a fault. -/
theorem the_explanation_aquinas_gives_for_special_reserve_depends_on_claims_about_bodily_motion_and_attention
    {A : Type}
    (motionOutsideControl absorbsAttention specialReasonForReserve : A → Prop)
    (caseAtIssue : A)
    (motion : motionOutsideControl caseAtIssue)
    (attention : absorbsAttention caseAtIssue)
    (reading : ∀ a, motionOutsideControl a → absorbsAttention a → specialReasonForReserve a) :
    specialReasonForReserve caseAtIssue := reading caseAtIssue motion attention

end Aquinas.OneSenseDifferentEndsAndTheMoralInterpretationOfAnOutwardSignDisputed
