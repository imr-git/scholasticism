import Scholasticism.Aquinas.TheSabbathAsMoralCommandAndSignDisputed
import Scholasticism.Aquinas.MoralMerit

namespace Aquinas.ParentageAndTheGeneralClaimsOfNeighborsInTheDecalogueDisputed

/-- II-II.122.5, arg. 1. The objection groups observance, gratitude and piety as parts of justice. Passing from the omission of one to the omission of another needs a rule giving every part the same claim to an explicit command. -/
theorem omitting_a_dedicated_command_on_gratitude_excludes_one_on_piety_only_under_a_parity_assumption
    {V : Type}
    (part named : V → Prop)
    (piety gratitude : V)
    (members : part piety ∧ part gratitude)
    (omitted : ¬ named gratitude)
    (parity : ∀ u v, part u → part v → named u → named v) :
    ¬ named piety := fun h => omitted (parity piety gratitude members.1 members.2 h)

/-- II-II.122.5, arg. 2. The objector asks how a precept naming father and mother could cover all piety. A relative to whom piety is due who is not a parent witnesses the difference in extension. -/
theorem kinship_supplies_a_counterexample_to_an_exhaustive_parent_only_definition_of_piety
    {P : Type}
    (parent owedPiety : P → Prop)
    (relative : P)
    (duty : owedPiety relative)
    (otherKin : ¬ parent relative) :
    ¬ (∀ p, owedPiety p → parent p) := fun h => otherKin (h relative duty)

/-- II-II.122.5, arg. 3. The objection points to support alongside reverence. Its inference that the command omits a duty requires a further premise excluding support from what the command to honor covers. -/
theorem naming_honor_alone_appears_insufficient_if_material_support_cannot_be_included_under_the_principal_obligation
    {A : Type}
    (owed fallsUnderHonor : A → Prop)
    (maintenance : A)
    (debt : owed maintenance)
    (separateScope : ¬ fallsUnderHonor maintenance) :
    ∃ a, owed a ∧ ¬ fallsUnderHonor a := ⟨maintenance,debt,separateScope⟩

/-- II-II.122.5, arg. 4. The objection adduces a dutiful child who dies young and an undutiful child who lives long. The two cases defeat each direction of a purported universal rule linking filial honor and long life. -/
theorem the_two_cases_of_longevity_prevent_reading_the_promise_as_a_universal_empirical_equivalence
    {P : Type}
    (honorsParents longLived : P → Prop)
    (first second : P)
    (shortLife : honorsParents first ∧ ¬ longLived first)
    (longLife : longLived second ∧ ¬ honorsParents second) :
    ¬ (∀ p, honorsParents p → longLived p) ∧ ¬ (∀ p, longLived p → honorsParents p) := ⟨fun h => shortLife.2 (h first shortLife.1),fun h => longLife.2 (h second longLife.1)⟩

/-- II-II.122.5, s. c.. The contrary invokes scriptural authority. The article identifies the command honoring father and mother and explains its position after the commands concerning God. The proof reconstructs the particular origin of the human person as a ground of special debt. -/
theorem the_scriptural_precept_of_honoring_parents_reaches_a_neighbor_under_a_special_debt_of_origin
    {P : Type}
    (proximateOrigin neighbor specialDebt : P → Prop)
    (parent : P)
    (origin : proximateOrigin parent)
    (human : neighbor parent)
    (piety : ∀ p, proximateOrigin p → specialDebt p) :
    ∃ p, neighbor p ∧ specialDebt p := Aquinas.DecalogueAndJustice.the_parental_precept_connects_the_first_table_to_neighbor_love proximateOrigin neighbor specialDebt parent origin human piety

/-- II-II.122.5, ad 1. The reply distinguishes the common ground of filial duties from the special circumstances of other parts of justice. Under the stated model, someone can be bound by the parental relation without having received this particular favor. -/
theorem a_common_relation_of_origin_and_a_debt_arising_only_from_a_particular_favor_have_different_scopes
    {P : Type}
    (bearsFilialDebt receivedThisFavor bearsThisGratitudeDebt : P → Prop)
    (person : P)
    (commonOrigin : ∀ p, bearsFilialDebt p)
    (noFavor : ¬ receivedThisFavor person)
    (specialGround : ∀ p, bearsThisGratitudeDebt p → receivedThisFavor p) :
    ∃ p, bearsFilialDebt p ∧ ¬ bearsThisGratitudeDebt p := ⟨person,commonOrigin person,fun h => noFavor (specialGround person h)⟩

/-- II-II.122.5, ad 2. Aquinas treats parentage as prior in the order of origin to relation by blood or country. He explains inclusion of the derivative duty under the first precept by the relation of secondary to principal. -/
theorem an_obligation_derived_from_family_origin_can_be_taught_under_the_principal_command_of_filial_piety
    {D : Type}
    (dependsOn includedUnder : D → D → Prop)
    (kinship parentage : D)
    (origin : dependsOn kinship parentage)
    (inclusion : ∀ d p, dependsOn d p → includedUnder d p) :
    includedUnder kinship parentage := inclusion kinship parentage origin

/-- II-II.122.5, ad 3. Aquinas explicitly refers back to the treatment of piety. Being a parent grounds honor directly, while need supplies a further title to support. In the case where both grounds obtain, both duties follow. -/
theorem the_priority_of_honor_in_the_parental_command_leaves_material_support_due_when_need_arises
    {P : Type}
    (parent inNeed owedHonor owedSupport : P → Prop)
    (person : P)
    (kinship : parent person)
    (poverty : inNeed person)
    (honor : ∀ p, parent p → owedHonor p)
    (support : ∀ p, parent p → inNeed p → owedSupport p) :
    owedHonor person ∧ owedSupport person := Aquinas.PietyAndRelations.need_can_add_support_to_the_honor_owed_a_parent parent inNeed owedHonor owedSupport person kinship poverty honor support

/-- II-II.122.5, ad 4. Aquinas cites 1 Timothy 4 concerning the promise of present and future life. Bodily life is received through parents and its preservation is fitting in his account of gratitude. The earlier theorem on temporal goods makes that recompense conditional on its relation to the end. It implies no prediction of an individual lifespan. -/
theorem the_longevity_promised_for_filial_honor_is_a_qualified_good_ordered_to_final_recompense
    {G : Type}
    (servesEnd qualifiedReward ultimateReward temporal : G → Prop)
    (longevity : G)
    (finiteGood : temporal longevity)
    (order : servesEnd longevity)
    (recompense : ∀ x, servesEnd x → qualifiedReward x)
    (finalEnd : ∀ x, temporal x → ¬ ultimateReward x) :
    qualifiedReward longevity ∧ ¬ ultimateReward longevity := Aquinas.MoralMerit.temporal_goods_can_be_rewards_under_a_qualified_end servesEnd qualifiedReward ultimateReward temporal longevity finiteGood order recompense finalEnd

/-- II-II.122.6, arg. 1. The objection reads Romans 13 as requiring payment of what is owed. In a case with an unpaid debt, a negative command against injury alone, taken narrowly as the objector takes it, cannot establish that every positive debt has been discharged. -/
theorem the_duty_of_paying_what_is_owed_cannot_be_inferred_from_an_absence_of_injury_alone
    {P : Type}
    (avoidsInjury hasPaidWhatIsDue : P → Prop)
    (debtor : P)
    (restraint : avoidsInjury debtor)
    (unpaid : ¬ hasPaidWhatIsDue debtor) :
    ¬ (∀ p, avoidsInjury p → hasPaidWhatIsDue p) := fun h => unpaid (h debtor restraint)

/-- II-II.122.6, arg. 2. The objection distinguishes an express enumeration from all the harms that fall under its terms. One independently identified wrong outside the literal enumeration refutes the claim that each wrong receives its own name. -/
theorem a_neighbor_can_be_wronged_in_a_way_not_expressly_named_in_the_last_six_precepts
    {A : Type}
    (harmsNeighbor expresslyNamed : A → Prop)
    (wrong : A)
    (injury : harmsNeighbor wrong)
    (unlisted : ¬ expresslyNamed wrong) :
    ¬ (∀ a, harmsNeighbor a → expresslyNamed a) := fun h => unlisted (h wrong injury)

/-- II-II.122.6, arg. 3. Wisdom 6 and James 4 supply two uses of desire. Taking a first movement as automatically violating a grave command would classify even an unconsented movement as mortal. The objector also asks why desire would merit separate wording if it means will, which is involved in every sin. -/
theorem the_objection_to_the_commands_against_desire_distinguishes_a_first_motion_from_a_voluntary_act
    {A : Type}
    (firstMotion mortalFault : A → Prop)
    (stirring : A)
    (movement : firstMotion stirring)
    (nonmortal : ¬ mortalFault stirring) :
    ¬ (∀ a, firstMotion a → mortalFault a) := fun h => nonmortal (h stirring movement)

/-- II-II.122.6, arg. 4. The objection ranks homicide as graver than theft or adultery. It assumes that giving a special command about desire for a lesser wrong must entail giving one for a graver wrong. -/
theorem priority_of_gravity_alone_would_force_the_objection_to_transfer_a_distinct_command_against_desire
    {A : Type}
    (graver : A → A → Prop)
    (namedDesire : A → Prop)
    (graverWrong lesserWrong : A)
    (severity : graver graverWrong lesserWrong)
    (noDistinctCommand : ¬ namedDesire graverWrong)
    (priority : ∀ a b, graver a b → namedDesire b → namedDesire a) :
    ¬ namedDesire lesserWrong := fun h => noDistinctCommand (priority graverWrong lesserWrong severity h)

/-- II-II.122.6, s. c.. The contrary appeals to Scripture. The answer distinguishes the remaining commands by their application to every neighbor, extending the order of instruction beyond those owed something on grounds of parental relationship. -/
theorem the_common_claim_of_justice_in_the_scriptural_commands_extends_to_the_unrelated_neighbor
    {P : Type}
    (neighbor relative owedOrdinaryJustice : P → Prop)
    (stranger : P)
    (human : neighbor stranger)
    (unrelated : ¬ relative stranger)
    (common : ∀ p, neighbor p → owedOrdinaryJustice p) :
    ∃ p, owedOrdinaryJustice p ∧ ¬ relative p := Aquinas.DecalogueAndJustice.general_justice_extends_to_neighbors_without_a_special_family_tie neighbor relative owedOrdinaryJustice stranger human unrelated common

/-- II-II.122.6, ad 1. The reply contrasts harm prohibited toward every neighbor with particular acts of service owed to different people in different circumstances. A universally applicable prohibition and a restricted positive duty can accordingly hold together. -/
theorem a_universal_duty_to_refrain_from_injury_can_coexist_with_a_positive_service_owed_only_to_some
    {P : Type}
    (neighbor protectedFromInjury owedThisService : P → Prop)
    (recipient other : P)
    (protection : ∀ p, neighbor p → protectedFromInjury p)
    (both : neighbor recipient ∧ neighbor other)
    (specific : owedThisService recipient ∧ ¬ owedThisService other) :
    (protectedFromInjury recipient ∧ protectedFromInjury other) ∧ ¬ (∀ p, neighbor p → owedThisService p) := ⟨⟨protection recipient both.1,protection other both.2⟩,fun h => specific.2 (h other both.2)⟩

/-- II-II.122.6, ad 2. Aquinas gives four principal headings for harms concerning the neighbor, personal relations, property, and speech. Following his fourth example, detraction falls under the heading of false witness in a broad classification. The earlier formal result on specification makes the inference explicit without equating the two acts. -/
theorem a_speech_wrong_can_fall_under_the_heading_of_false_witness_by_specification
    {A : Type}
    (detraction underWitnessCommand prohibited : A → Prop)
    (act : A)
    (speechWrong : detraction act)
    (heading : ∀ a, detraction a → underWitnessCommand a)
    (command : ∀ a, underWitnessCommand a → prohibited a) :
    prohibited act := Aquinas.MoralDecalogue.a_further_moral_precept_can_specify_false_witness detraction underWitnessCommand prohibited act speechWrong heading command

/-- II-II.122.6, ad 3. Aquinas reads the precept against coveting as directly prohibiting consent to the act or to its delight. A movement remaining at the level of sense falls short of that consent, by the earlier distinction between disturbance and completed consent. -/
theorem a_first_motion_without_consent_to_act_or_to_delight_falls_outside_the_direct_prohibition_of_consent
    {A : Type}
    (firstMotion consentToActOrDelight completedFault : A → Prop)
    (motion : A)
    (stirring : firstMotion motion)
    (noConsent : ¬ consentToActOrDelight motion)
    (completion : ∀ a, completedFault a → consentToActOrDelight a) :
    firstMotion motion ∧ ¬ completedFault motion := Aquinas.CharityAndScandal.a_first_disturbance_can_stop_short_of_completed_consent firstMotion consentToActOrDelight completedFault motion stirring noConsent completion

/-- II-II.122.6, ad 4. Aquinas identifies an aspect under which the object of desire can appear good, pleasant in the case of adultery and useful in the case of theft. This supplies his rationale for separately naming desire. It is a judgment about the apparent good and the wording of the commands. -/
theorem the_representation_of_a_wrong_as_pleasant_or_useful_explains_the_distinct_address_to_desire
    {A : Type}
    (appearsPleasant appearsUseful appearsGood : A → Prop)
    (first second : A)
    (pleasure : appearsPleasant first)
    (utility : appearsUseful second)
    (aspect : ∀ a, appearsPleasant a ∨ appearsUseful a → appearsGood a) :
    appearsGood first ∧ appearsGood second := ⟨aspect first (Or.inl pleasure),aspect second (Or.inr utility)⟩

end Aquinas.ParentageAndTheGeneralClaimsOfNeighborsInTheDecalogueDisputed
