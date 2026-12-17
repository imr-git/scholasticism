import Scholasticism.Aquinas.RolesInAQuarrelAndTheCausesOfAngerDisputed
import Scholasticism.Aquinas.CharityAndCivicUnity

namespace Aquinas.CivilAndEcclesialUnityDisputed

/-- II-II.42.1, arg. 1. Isidore describes the sedition-maker as producing discord. The objection adds an identity of kind between what occasions a fault and the fault it occasions. -/
theorem the_objection_from_isidore_requires_causing_discord_and_the_discord_caused_to_have_the_same_moral_kind
    {A K : Type}
    (causes : A → A → Prop)
    (kind : A → K)
    (sedition discord : A)
    (isidore : causes sedition discord)
    (identityByCause : ∀ a b, causes a b → kind a = kind b) :
    kind sedition = kind discord := identityByCause sedition discord isidore

/-- II-II.42.1, arg. 2. The objection assimilates the two terms because both signify division. Its inference needs a premise assigning one kind to all actions sharing that description. -/
theorem a_shared_description_as_division_would_identify_schism_and_sedition_only_if_it_fixed_their_kind
    {A K : Type}
    (divides : A → Prop)
    (kind : A → K)
    (schism sedition : A)
    (church : divides schism)
    (civil : divides sedition)
    (determination : ∀ a b, divides a → divides b → kind a = kind b) :
    kind schism = kind sedition := determination schism sedition church civil

/-- II-II.42.1, arg. 3. The objector observes that sedition is named neither as a capital vice nor among the named daughters, treating the double enumeration as exhaustive. -/
theorem omission_from_gregorys_capital_list_excludes_a_distinct_kind_only_if_both_levels_exhaust_the_kinds
    {V : Type}
    (namedCapital namedDaughter specialKind : V → Prop)
    (sedition : V)
    (missing : ¬ namedCapital sedition ∧ ¬ namedDaughter sedition)
    (exhaustive : ∀ v, specialKind v → namedCapital v ∨ namedDaughter v) :
    ¬ specialKind sedition := fun h => (exhaustive sedition h).elim missing.1 missing.2

/-- II-II.42.1, s. c.. The argument takes the separate mention of seditions in Second Corinthians 12 as classificatory in this context. -/
theorem the_separate_name_in_second_corinthians_supports_the_opposing_reading_of_a_distinct_kind
    {V : Type}
    (separatelyNamed indicatesKind : V → Prop)
    (sedition : V)
    (paul : separatelyNamed sedition)
    (reading : ∀ v, separatelyNamed v → indicatesKind v) :
    indicatesKind sedition := reading sedition paul

/-- II-II.42.1, ad 1. Aquinas restricts the discord at issue to parts of one community. The earlier proof by distinction of objects separates the loss of civic unity from a merely private quarrel. -/
theorem the_division_is_specified_by_the_common_good_of_the_parts_whose_unity_is_lost
    {A G : Type}
    (opposedGood : A → G)
    (privateQuarrel civicBreach : A)
    (privateAccord civicUnity : G)
    (privateSide : opposedGood privateQuarrel = privateAccord)
    (civicSide : opposedGood civicBreach = civicUnity)
    (scope : privateAccord ≠ civicUnity) :
    privateQuarrel ≠ civicBreach := Aquinas.CharityAndCivicUnity.civil_peace_is_a_distinct_good_whose_rupture_has_a_distinct_object opposedGood privateQuarrel civicBreach privateAccord civicUnity privateSide civicSide scope

/-- II-II.42.1, ad 2. The reply distinguishes the spiritual unity of ecclesial communion from a polity’s temporal unity. The reading selects the difference of objects as sufficient for the distinction. -/
theorem the_ecclesial_and_civic_objects_of_unity_distinguish_a_scission_in_each_community
    {A G : Type}
    (opposedGood : A → G)
    (schism sedition : A)
    (churchUnity civicUnity : G)
    (ecclesial : opposedGood schism = churchUnity)
    (temporal : opposedGood sedition = civicUnity)
    (kindsOfUnity : churchUnity ≠ civicUnity) :
    schism ≠ sedition := fun h => kindsOfUnity (ecclesial.symm.trans ((congrArg opposedGood h).trans temporal))

/-- II-II.42.1, ad 3. Aquinas places both schism and sedition under discord among parts of a multitude. The genus need not exhaust their specific differences. -/
theorem co_membership_in_the_general_kind_of_discord_does_not_identify_two_specifically_different_ruptures
    {A : Type}
    (divisionAmongParts discord : A → Prop)
    (schism sedition : A)
    (church : divisionAmongParts schism)
    (civil : divisionAmongParts sedition)
    (genus : ∀ a, divisionAmongParts a → discord a)
    (distinction : schism ≠ sedition) :
    discord schism ∧ discord sedition ∧ schism ≠ sedition := ⟨genus schism church, genus sedition civil, distinction⟩

/-- II-II.42.2, arg. 1. The objection invokes a case taken as permissible in a broader class. Inclusion of that same instance in the specific kind is a further premise. -/
theorem the_objection_from_the_larger_class_requires_a_permissible_example_to_share_the_specific_object_at_issue
    {A : Type}
    (disputedAct sedition mortal : A → Prop)
    (act : A)
    (wider : disputedAct act ∧ ¬ mortal act)
    (inclusion : sedition act) :
    ¬ (∀ a, sedition a → mortal a) := fun h => wider.2 (h act inclusion)

/-- II-II.42.2, arg. 2. The objection argues from the possibility of innocent discord. Whether that witness has the narrower civic object remains an additional condition. -/
theorem the_objection_from_innocent_disagreement_requires_an_innocent_case_of_the_relevant_species
    {A : Type}
    (disagrees faultsCivicUnity wrongful : A → Prop)
    (dissent : A)
    (difference : disagrees dissent)
    (permissible : ¬ wrongful dissent)
    (narrowerClaim : ∀ a, disagrees a → faultsCivicUnity a) :
    ∃ a, faultsCivicUnity a ∧ ¬ wrongful a := ⟨dissent, narrowerClaim dissent difference, permissible⟩

/-- II-II.42.2, arg. 3. The objector takes a praiseworthy concern for a community and its internal differences as a counterexample by equating disagreement among members with sedition. -/
theorem the_objection_about_tyranny_pivots_on_identifying_any_disagreement_in_a_population_with_a_fault_against_its_common_good
    {A : Type}
    (involvesDisagreement seeksCommonGood seditious wrongful : A → Prop)
    (civicAct : A)
    (community : involvesDisagreement civicAct)
    (concern : seeksCommonGood civicAct)
    (distinction : ¬ wrongful civicAct)
    (proposedDefinition : ∀ a, involvesDisagreement a → seditious a) :
    ∃ a, seeksCommonGood a ∧ seditious a ∧ ¬ wrongful a := ⟨civicAct, concern, proposedDefinition civicAct community, distinction⟩

/-- II-II.42.2, s. c.. The contrary argument reads Second Corinthians 12 as including sedition among the prohibited kinds to which the article attaches mortal gravity. -/
theorem the_contrary_authority_reads_the_paulinian_prohibition_in_the_company_of_mortal_faults
    {V : Type}
    (inCondemnedGroup graveInKind : V → Prop)
    (sedition : V)
    (paul : inCondemnedGroup sedition)
    (interpretation : ∀ v, inCondemnedGroup v → graveInKind v) :
    graveInKind sedition := interpretation sedition paul

/-- II-II.42.2, ad 1. Aquinas locates the fault in opposition to a common good. The earlier criterion leaves room for disagreement directed toward preserving that good. -/
theorem acting_for_common_utility_and_intending_its_rupture_receive_different_descriptions
    {A : Type}
    (disputes intendsRupture seditious : A → Prop)
    (caseAtIssue : A)
    (difference : disputes caseAtIssue)
    (care : ¬ intendsRupture caseAtIssue)
    (specificObject : ∀ a, seditious a → intendsRupture a) :
    disputes caseAtIssue ∧ ¬ seditious caseAtIssue := Aquinas.CharityAndCivicUnity.disagreement_alone_does_not_establish_opposition_to_the_common_good disputes intendsRupture seditious caseAtIssue difference care specificObject

/-- II-II.42.2, ad 2. The reply distinguishes uncertainty about what is good from deliberate disagreement with a manifest good, and applies the latter description to the formal object under review. -/
theorem an_innocent_disagreement_over_a_doubtful_good_does_not_cover_rejection_of_a_manifest_common_good
    {A : Type}
    (opposesManifestGood doubtfulMatter certainlyWrong : A → Prop)
    (civicRupture disputedMeans : A)
    (commonUtility : opposesManifestGood civicRupture)
    (doubt : doubtfulMatter disputedMeans)
    (distinction : ∀ a, doubtfulMatter a → ¬ opposesManifestGood a)
    (norm : ∀ a, opposesManifestGood a → certainlyWrong a) :
    certainlyWrong civicRupture ∧ ¬ opposesManifestGood disputedMeans := ⟨norm civicRupture commonUtility, distinction disputedMeans doubt⟩

/-- II-II.42.2, ad 3. Aquinas appeals to Aristotle and distinguishes a constitutional order aimed at common utility from rule ordered to the private advantage of the ruler. The reading isolates that criterion of justice. -/
theorem the_private_advantage_of_a_ruler_and_the_common_good_of_a_community_are_distinct_criteria_for_judging_a_regime
    {R : Type}
    (onlyPrivateBenefit orderedToCommonGood justRegime : R → Prop)
    (regime : R)
    (privateEnd : onlyPrivateBenefit regime)
    (distinction : ∀ r, onlyPrivateBenefit r → ¬ orderedToCommonGood r)
    (justice : ∀ r, justRegime r → orderedToCommonGood r) :
    ¬ justRegime regime := fun h => distinction regime privateEnd (justice regime h)

end Aquinas.CivilAndEcclesialUnityDisputed
