import Scholasticism.Aquinas.TimeIntentionAndTheFreeExcessOfAThankfulReturnDisputed
import Scholasticism.Aquinas.IngratitudeAndReturn

namespace Aquinas.RecognitionAcknowledgmentAndTheLimitsOfReturnDisputed

/-- II-II.107.1, arg. 1. The objection gives a case of assistance in wrongdoing. Calling the recipient ungrateful for refusing to reciprocate requires counting even such aid as a benefit properly repaid in kind. -/
theorem declining_to_return_a_wrongful_favor_tests_a_definition_based_on_all_unreturned_assistance
    {A : Type}
    (assistance notReturned faultyOmission : A → Prop)
    (harmfulFavor : A)
    (aided : assistance harmfulFavor)
    (declined : notReturned harmfulFavor)
    (rightfulRefusal : ¬ faultyOmission harmfulFavor) :
    ¬ (∀ a, assistance a → notReturned a → faultyOmission a) := fun h => rightfulRefusal (h harmfulFavor aided declined)

/-- II-II.107.1, arg. 2. The objector joins Augustine on avoidability with Seneca on forgetting a benefit. If there is a lapse wholly beyond control, treating every lapse as a culpable omission requires a further account of negligence. -/
theorem an_involuntary_failure_of_memory_would_be_a_counterexample_to_classifying_every_lapse_as_culpable
    {P : Type}
    (forgets couldAvoid guilty : P → Prop)
    (person : P)
    (lapse : forgets person)
    (involuntary : ¬ couldAvoid person)
    (imputability : ∀ p, guilty p → couldAvoid p) :
    ¬ (∀ p, forgets p → guilty p) := fun h => involuntary (imputability person (h person lapse))

/-- II-II.107.1, arg. 3. The objection juxtaposes Romans 13 with Seneca’s reluctance to owe. Identifying the debt of love and the debt one rightly wishes to discharge would remove the qualification on Paul’s sentence. -/
theorem pauls_exhortation_to_owe_nothing_conflicts_with_seneca_only_if_every_kind_of_debt_is_included
    {D : Type}
    (shouldDischarge shouldRetain : D → Prop)
    (love : D)
    (exceptionalDebt : shouldRetain love)
    (incompatibility : ∀ d, shouldRetain d → ¬ shouldDischarge d) :
    ¬ (∀ d, shouldDischarge d) := fun all => incompatibility love exceptionalDebt (all love)

/-- II-II.107.1, s. c.. The contrary cites 2 Timothy 3. Its immediate evidential claim concerns the classification of the listed conduct, while the response supplies the account of its debt under virtue. -/
theorem second_timothy_places_ingratitude_in_its_list_of_faults
    {A : Type}
    (listedAsIngratitude listedAmongFaults : A → Prop)
    (conduct : A)
    (paulineList : listedAsIngratitude conduct ∧ listedAmongFaults conduct) :
    ∃ a, listedAsIngratitude a ∧ listedAmongFaults a := ⟨conduct, paulineList⟩

/-- II-II.107.1, ad 1. Aquinas distinguishes harmful assistance from a benefit. Even if the helper mistakenly meant well, what might be recognized is that intention. It supplies no duty to repay the harmful act in kind. -/
theorem a_mistaken_will_to_help_can_be_acknowledged_without_owing_a_return_in_the_same_harmful_kind
    {A : Type}
    (intendsGood harmful owesLikeReturn : A → Prop)
    (mistaken : A)
    (intention : intendsGood mistaken)
    (harm : harmful mistaken)
    (criterion : ∀ a, owesLikeReturn a → ¬ harmful a) :
    intendsGood mistaken ∧ ¬ owesLikeReturn mistaken := ⟨intention, fun h => criterion mistaken h harm⟩

/-- II-II.107.1, ad 2. The answer refers back to sufficiency of a grateful will when material return is impossible. This reproduces the earlier case of the poor recipient. The separate answer on memory distinguishes natural deficiency from negligence. -/
theorem a_grateful_recipient_without_material_means_can_still_begin_to_make_a_return
    {P : Type}
    (gratefulReception hasMaterialMeans beginsReturn : P → Prop)
    (poor : P)
    (gratitude : gratefulReception poor)
    (poverty : ¬ hasMaterialMeans poor)
    (firstReturn : ∀ p, gratefulReception p → beginsReturn p) :
    beginsReturn poor ∧ ¬ hasMaterialMeans poor := Aquinas.ParticularBenefactorsTwoMeasuresOfGiftAndTheRecipientsWillDisputed.a_poor_recipient_can_begin_to_return_a_benefit_by_gratefully_receiving_it gratefulReception hasMaterialMeans beginsReturn poor gratitude poverty firstReturn

/-- II-II.107.1, ad 3. The reply explains the debt of gratitude through the continuing debt of charity, the exception in Romans 13. The earlier argument shows that the continued debt of love need not signify failure to have made a return. -/
theorem the_debt_of_love_can_remain_even_after_a_return_has_been_made_to_the_benefactor
    {T : Type}
    (returnMade debtOfLoveContinues : T → Prop)
    (occasion : T)
    (recompense : returnMade occasion)
    (charity : debtOfLoveContinues occasion) :
    ¬ (∀ t, returnMade t → ¬ debtOfLoveContinues t) := Aquinas.TimeIntentionAndTheFreeExcessOfAThankfulReturnDisputed.an_ongoing_obligation_from_charity_is_compatible_with_a_finite_act_of_repayment returnMade debtOfLoveContinues occasion recompense charity

/-- II-II.107.2, arg. 1. The objector proceeds from God as the supreme benefactor to every sin as ingratitude. The generalization requires a move from a wrong against the giver to contempt for the benefit as such. -/
theorem calling_every_sin_an_act_against_the_supreme_benefactor_makes_ingratitude_general_only_on_an_extra_formal_identification
    {A : Type}
    (sin againstBenefactor formalIngratitude : A → Prop)
    (giver : ∀ a, sin a → againstBenefactor a)
    (identification : ∀ a, againstBenefactor a → formalIngratitude a) :
    ∀ a, sin a → formalIngratitude a := fun a h => identification a (giver a h)

/-- II-II.107.2, arg. 2. The objection adduces diverse wrongs done to a benefactor. Their material variety challenges unity of species only if sharing the formal ground of ingratitude entails material sameness. -/
theorem different_material_kinds_exclude_a_single_formal_wrong_only_if_the_formal_ground_fixes_the_material_kind
    {A K : Type}
    (materialKind : A → K)
    (againstBenefactor : A → Prop)
    (first second : A)
    (different : materialKind first ≠ materialKind second)
    (sameObject : againstBenefactor first ∧ againstBenefactor second) :
    ¬ (∀ a b, againstBenefactor a → againstBenefactor b → materialKind a = materialKind b) := fun h => different (h first second sameObject.1 sameObject.2)

/-- II-II.107.2, arg. 3. The objection compares not returning, not acknowledging, and forgetting. An inference from distinct descriptions to distinct species needs a principle excluding grades within a single species. -/
theorem senecas_three_descriptions_challenge_unity_of_species_only_if_different_failures_cannot_be_grades
    {A D K : Type}
    (description : A → D)
    (kind : A → K)
    (omission forgetting : A)
    (difference : description omission ≠ description forgetting)
    (strictClass : ∀ a b, kind a = kind b → description a = description b) :
    kind omission ≠ kind forgetting := fun h => difference (strictClass omission forgetting h)

/-- II-II.107.2, s. c.. The contrary reasons from the virtue to its corresponding defect. The opposition principle, together with the special virtue previously identified, carries the inference. -/
theorem a_specific_virtue_of_gratitude_provides_the_contrarys_ground_for_classifying_its_opposed_defect
    {V F : Type}
    (specialVirtue : V → Prop)
    (contraryTo : F → V → Prop)
    (specificFault : F → Prop)
    (gratitude : V)
    (ingratitude : F)
    (special : specialVirtue gratitude)
    (opposition : contraryTo ingratitude gratitude)
    (specification : ∀ f v, contraryTo f v → specialVirtue v → specificFault f) :
    specificFault ingratitude := specification ingratitude gratitude opposition special

/-- II-II.107.2, ad 1. Aquinas explicitly limits the formal description by actual contempt of the benefit. A materially related wrong with another object therefore need not be formal ingratitude. -/
theorem a_wrong_against_the_benefactor_is_materially_related_to_ingratitude_while_formal_ingratitude_requires_contempt_for_the_benefit
    {A : Type}
    (againstBenefactor contemnsBenefit formalFault : A → Prop)
    (otherWrong : A)
    (material : againstBenefactor otherWrong)
    (otherAim : ¬ contemnsBenefit otherWrong)
    (scope : ∀ a, formalFault a → contemnsBenefit a) :
    againstBenefactor otherWrong ∧ ¬ formalFault otherWrong := ⟨material, fun h => otherAim (scope otherWrong h)⟩

/-- II-II.107.2, ad 2. The reply gives a positive compatibility claim: unity of a formal description and difference of material kind classify different features of acts and can coexist. -/
theorem a_single_formal_reason_for_ingratitude_can_be_present_in_materially_different_wrongs
    {A K : Type}
    (materialKind : A → K)
    (contemptForBenefit : A → Prop)
    (first second : A)
    (one : contemptForBenefit first)
    (other : contemptForBenefit second)
    (materialDifference : materialKind first ≠ materialKind second) :
    ∃ a b, contemptForBenefit a ∧ contemptForBenefit b ∧ materialKind a ≠ materialKind b := ⟨first, second, one, other, materialDifference⟩

/-- The three omissions in the order of increasing loss specified in II-II.107.2. -/
inductive GradeOfIngratitude where
  | failsToReturn | failsToAcknowledge | failsToRecognize

/-- Tracks recognition, outward acknowledgment, and return. -/
def survivingActs : GradeOfIngratitude → Bool × Bool × Bool
  | .failsToReturn => (true, true, false)
  | .failsToAcknowledge => (true, false, false)
  | .failsToRecognize => (false, false, false)

/-- II-II.107.2, ad 3. The three grades retain different stages within one kind of failure. -/
theorem lack_of_return_lack_of_acknowledgment_and_lack_of_recognition_can_be_modeled_as_ordered_grades_of_one_fault :
    survivingActs .failsToReturn = (true, true, false) ∧
    survivingActs .failsToAcknowledge = (true, false, false) ∧
    survivingActs .failsToRecognize = (false, false, false) := by decide

end Aquinas.RecognitionAcknowledgmentAndTheLimitsOfReturnDisputed
