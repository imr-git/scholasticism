import Scholasticism.Aquinas.ClaimsStewardshipAndDistributionDisputed
import Scholasticism.Aquinas.CharityAndCorrection

namespace Aquinas.CorrectionOfficeAndOccasionDisputed

/-- II-II.33.1, arg. 1. The objection reads the Gloss on Matthew 18 as assigning correction to justice. It appeals to the distinction between justice and charity. -/
theorem the_gloss_on_zeal_for_justice_excludes_charity_only_if_the_two_attributions_are_exclusive
    {A H : Type}
    (actOf : A → H → Prop)
    (admonition : A)
    (justice charity : H)
    (gloss : actOf admonition justice)
    (distinct : justice ≠ charity)
    (exclusive : ∀ a h k, actOf a h → actOf a k → h = k) :
    ¬ actOf admonition charity := fun h => distinct (exclusive admonition justice charity gloss h)

/-- II-II.33.1, arg. 2. The objector identifies a private admonition as counsel and invokes Ethics VI about counsel belonging to prudence. -/
theorem the_deliberative_role_of_prudence_places_private_advice_with_prudence_under_the_objectors_description
    {A : Type}
    (privateAdvice counsel directedByPrudence : A → Prop)
    (correction : A)
    (form : privateAdvice correction)
    (deliberation : ∀ a, privateAdvice a → counsel a)
    (prudence : ∀ a, counsel a → directedByPrudence a) :
    directedByPrudence correction := prudence correction (deliberation correction form)

/-- II-II.33.1, arg. 3. Galatians 6 assigns bearing burdens to the law of charity. Taken as contrary acts under a single description, correction and forbearance would then be classified separately. -/
theorem the_objection_from_bearing_burdens_needs_correction_and_forbearance_to_be_contrary_in_the_same_respect
    {A : Type}
    (charitable : A → Prop)
    (opposed : A → A → Prop)
    (correction forbearance : A)
    (galatians : charitable forbearance)
    (opposition : opposed correction forbearance)
    (exclusion : ∀ a b, opposed a b → charitable b → ¬ charitable a) :
    ¬ charitable correction := exclusion correction forbearance opposition galatians

/-- II-II.33.1, s. c.. Aquinas’s opposing argument invokes the preceding question’s account of alms as a work of mercy derived from charity. -/
theorem fraternal_correction_as_a_spiritual_work_of_mercy_is_attributable_to_charity_through_the_motive_of_mercy
    {A H : Type}
    (movedBy : A → H → Prop)
    (springsFrom : H → H → Prop)
    (correction : A)
    (mercy charity : H)
    (spiritualAlms : movedBy correction mercy)
    (source : springsFrom mercy charity)
    (mediation : ∀ a h k, movedBy a h → springsFrom h k → movedBy a k) :
    movedBy correction charity := Aquinas.CharityAndAlms.mercy_mediates_the_reference_of_almsgiving_to_charity movedBy springsFrom correction mercy charity spiritualAlms source mediation

/-- II-II.33.1, ad 1. Aquinas first takes the Gloss to refer to correction for the common good. As an alternative he takes justice in its universal sense. The proof reconstructs the first interpretation. -/
theorem the_justice_addressing_a_common_injury_and_the_charity_seeking_personal_amendment_have_distinct_immediate_ends
    {A G : Type}
    (endOf : A → G)
    (fraternal judicial : A)
    (amendment commonRight : G)
    (care : endOf fraternal = amendment)
    (office : endOf judicial = commonRight)
    (ends : amendment ≠ commonRight) :
    fraternal ≠ judicial := Aquinas.CharityAndCorrection.correcting_for_the_persons_good_and_for_the_community_have_different_ends endOf fraternal judicial amendment commonRight care office ends

/-- II-II.33.1, ad 2. The reply gives charity the principal attribution according to the end and prudence an executive and directive role regarding the means. -/
theorem charitys_end_and_prudences_direction_of_means_can_apply_to_one_admonition
    {A : Type}
    (seeksAmendment wellAdvised directedByPrudence commandedByCharity : A → Prop)
    (warning : A)
    (endGood : seeksAmendment warning)
    (means : wellAdvised warning)
    (principal : ∀ a, seeksAmendment a → commandedByCharity a)
    (direction : ∀ a, wellAdvised a → directedByPrudence a) :
    commandedByCharity warning ∧ directedByPrudence warning := ⟨principal warning endGood, direction warning means⟩

/-- II-II.33.1, ad 3. Aquinas treats forbearance as the retention of benevolence toward the person, from which an attempt at helpful correction can proceed. -/
theorem bearing_with_a_person_can_preserve_the_goodwill_that_leads_one_to_seek_their_amendment
    {P : Type}
    (bearsWith keepsGoodwill seeksAmendment : P → P → Prop)
    (one other : P)
    (patience : bearsWith one other)
    (continuedCare : ∀ p q, bearsWith p q → keepsGoodwill p q)
    (remedy : ∀ p q, keepsGoodwill p q → seeksAmendment p q) :
    keepsGoodwill one other ∧ seeksAmendment one other := ⟨continuedCare one other patience, remedy one other (continuedCare one other patience)⟩

/-- II-II.33.2, arg. 1. Jerome’s maxim on possibility and the reading of Ecclesiastes 7 give the objection. It identifies carrying out the precept with successfully changing the recipient. -/
theorem the_objection_from_an_uncorrectable_person_requires_the_command_to_guarantee_the_persons_amendment
    {P : Type}
    (canBringToAmendment mustCorrect : P → Prop)
    (recipient : P)
    (limit : ¬ canBringToAmendment recipient)
    (requirement : ∀ p, mustCorrect p → canBringToAmendment p) :
    ¬ mustCorrect recipient := fun h => limit (requirement recipient h)

/-- II-II.33.2, arg. 2. The objection raises for fraternal correction the same explicit-membership test already examined for alms. -/
theorem absence_of_an_express_mention_of_correction_is_conclusive_only_if_decalogue_membership_must_be_literal
    {A : Type}
    (explicitlyListed underPrecept : A → Prop)
    (correction : A)
    (list : ¬ explicitlyListed correction)
    (literalReading : ∀ a, underPrecept a → explicitlyListed a) :
    ¬ underPrecept correction := Aquinas.GiftsProportionAndProvisionDisputed.absence_of_an_explicit_alms_clause_in_the_decalogue_excludes_a_precept_only_on_a_literal_membership_test explicitlyListed underPrecept correction list literalReading

/-- II-II.33.2, arg. 3. The objection reads Augustine on holy persons omitting correction alongside their avoidance of grave fault. The two data challenge a uniform classification of omissions. -/
theorem a_holy_persons_omission_challenges_only_a_rule_that_makes_every_omission_grave
    {P : Type}
    (omits graveFault : P → Prop)
    (person : P)
    (augustine : omits person)
    (standing : ¬ graveFault person) :
    ¬ (∀ p, omits p → graveFault p) := fun h => standing (h person augustine)

/-- II-II.33.2, arg. 4. The objector compares a specific creditor with everyone in need of correction. A single inaccessible recipient challenges the resulting universal search requirement. -/
theorem the_objection_from_debt_needs_an_unqualified_duty_to_seek_every_person_to_whom_assistance_might_be_due
    {P : Type}
    (needsHelp reachable : P → Prop)
    (person : P)
    (need : needsHelp person)
    (scope : ¬ reachable person) :
    ¬ (∀ p, needsHelp p → reachable p) := fun h => scope (h person need)

/-- II-II.33.2, s. c.. The opposing authority faults negligent omission. The inference takes such negligence as falling under a precept. -/
theorem augustines_comparison_of_negligent_omission_presupposes_an_obligation_in_the_case_it_concerns
    {S : Type}
    (culpableOmission preceptApplies : S → Prop)
    (occasion : S)
    (augustine : culpableOmission occasion)
    (norm : ∀ s, culpableOmission s → preceptApplies s) :
    ∃ s, preceptApplies s := ⟨occasion, norm occasion augustine⟩

/-- II-II.33.2, ad 1. Aquinas cites Augustine on ignorance of predestination and calls for goodwill to all in hope of divine assistance. The available human act is distinguished from certain efficacy. -/
theorem a_duty_to_offer_help_can_extend_to_a_person_whose_ultimate_outcome_the_adviser_does_not_know
    {P : Type}
    (mayOfferHelp knownToAmend : P → Prop)
    (person : P)
    (available : mayOfferHelp person)
    (uncertainty : ¬ knownToAmend person) :
    ¬ (∀ p, mayOfferHelp p → knownToAmend p) := fun h => uncertainty (h person available)

/-- II-II.33.2, ad 2. Aquinas explicitly invokes the preceding argument that assistance to a neighbor falls under the command to honor parents. -/
theorem fraternal_assistance_can_fall_under_the_decalogue_through_the_broader_precept_of_piety
    {A K : Type}
    (expresses : A → K → Prop)
    (coveredByDecalogue : K → Prop)
    (correction : A)
    (piety : K)
    (aid : expresses correction piety)
    (command : coveredByDecalogue piety) :
    ∃ k, expresses correction k ∧ coveredByDecalogue k := Aquinas.GiftsProportionAndProvisionDisputed.the_appeal_to_piety_in_first_timothy_connects_alms_to_the_decalogue_by_an_including_precept expresses coveredByDecalogue correction piety aid command

inductive ReasonForDelay where
  | awaitsHelpfulOccasion | fearTakesPrecedence | hesitatesButRetainsPriority
  deriving DecidableEq

inductive OmissionJudgment where
  | meritorious | grave | venial
  deriving DecidableEq

def assessDelay : ReasonForDelay → OmissionJudgment
  | .awaitsHelpfulOccasion => .meritorious
  | .fearTakesPrecedence => .grave
  | .hesitatesButRetainsPriority => .venial

/-- II-II.33.2, ad 3. Aquinas distinguishes charitable deferral, fear preferred to a likely opportunity to help, and delay through a fear that remains subordinate to charity. A finite case analysis records the different judgments. -/
theorem three_reasons_for_omitting_correction_give_three_distinct_evaluations_in_augustines_case :
    (∀ r, assessDelay r = .grave ↔ r = .fearTakesPrecedence) ∧
    (∀ r, assessDelay r = .venial ↔ r = .hesitatesButRetainsPriority) ∧
    (∀ r, assessDelay r = .meritorious ↔ r = .awaitsHelpfulOccasion) := by
  constructor
  · intro r
    cases r <;> decide
  constructor <;> intro r <;> cases r <;> decide

/-- II-II.33.2, ad 4. Aquinas distinguishes pastoral responsibility for a person already entrusted from the general duty when an occasion presents itself. He invokes Proverbs against searching for wrongdoing in another’s house. -/
theorem the_duty_to_seek_a_specific_charge_and_the_duty_to_help_those_encountered_have_different_domains
    {P : Type}
    (entrusted encountered mustSeek mustAssist : P → Prop)
    (one other : P)
    (office : entrusted one)
    (opportunity : encountered other)
    (definite : ∀ p, entrusted p → mustSeek p)
    (general : ∀ p, encountered p → mustAssist p) :
    mustSeek one ∧ mustAssist other := ⟨definite one office, general other opportunity⟩

/-- II-II.33.3, arg. 1. The objection takes Jerome’s injunction to priests as restricting the recipients of the general precept to officeholders. -/
theorem jeromes_address_to_priests_limits_fraternal_correction_to_them_only_on_an_exclusivity_reading
    {P : Type}
    (addressed priest mustAdmonish : P → Prop)
    (reading : ∀ p, mustAdmonish p → addressed p)
    (scope : ∀ p, addressed p → priest p) :
    ∀ p, mustAdmonish p → priest p := fun p h => scope p (reading p h)

/-- II-II.33.3, arg. 2. The objection moves from the possession of bodily means for alms to spiritual means for admonition and identifies spiritual superiority with prelacy. -/
theorem the_analogy_of_riches_with_spiritual_superiority_identifies_competence_with_office_in_the_objection
    {P : Type}
    (givesCorrection spirituallyEquipped holdsOffice : P → Prop)
    (analogy : ∀ p, givesCorrection p → spirituallyEquipped p)
    (identification : ∀ p, spirituallyEquipped p → holdsOffice p) :
    ∀ p, givesCorrection p → holdsOffice p := fun p h => identification p (analogy p h)

/-- II-II.33.3, arg. 3. The objector describes admonition as moving another to the good and uses an unrestricted ranking of mover and moved. -/
theorem the_analogy_from_natural_motion_requires_the_one_who_helps_to_be_superior_without_qualification
    {P : Type}
    (admonishes movesToGood superior : P → P → Prop)
    (act : ∀ p q, admonishes p q → movesToGood p q)
    (motion : ∀ p q, movesToGood p q → superior p q) :
    ∀ p q, admonishes p q → superior p q := fun p q h => motion p q (act p q h)

/-- II-II.33.3, s. c.. The opposing authority names both priests and the other faithful. The case of a lay believer tests the proposed restriction to officeholders. -/
theorem the_canonical_exhortation_includes_a_lay_believer_in_the_duty_of_fraternal_care
    {P : Type}
    (office helpsFraternally : P → Prop)
    (layBeliever : P)
    (lay : ¬ office layBeliever)
    (care : helpsFraternally layBeliever) :
    ¬ (∀ p, helpsFraternally p → office p) := Aquinas.CharityAndCorrection.seeking_a_neighbors_good_can_extend_beyond_holders_of_office office helpsFraternally layBeliever lay care

/-- II-II.33.3, ad 1. Aquinas interprets Jerome through Augustine. A specific pastoral charge imposes a greater care without confining fraternal care to those who hold it. -/
theorem a_heightened_pastoral_responsibility_can_coexist_with_a_general_duty_of_care
    {P : Type}
    (faithful office generalDuty greaterResponsibility : P → Prop)
    (prelate layperson : P)
    (cases : faithful layperson ∧ office prelate)
    (lay : ¬ office layperson)
    (common : ∀ p, faithful p → generalDuty p)
    (particular : ∀ p, office p → greaterResponsibility p) :
    greaterResponsibility prelate ∧ (∃ p, generalDuty p ∧ ¬ office p) := ⟨particular prelate cases.2, layperson, common layperson cases.1, lay⟩

/-- II-II.33.3, ad 2. The reply interprets the analogical wealth as the relevant ability to assist. A person with sound judgment in a given matter has this limited superiority. -/
theorem the_possession_of_sound_judgment_supplies_the_relevant_capacity_to_help_in_a_particular_case
    {P M : Type}
    (soundIn canAssistIn : P → M → Prop)
    (person : P)
    (matter : M)
    (judgment : soundIn person matter)
    (competence : ∀ p m, soundIn p m → canAssistIn p m) :
    ∃ m, soundIn person m ∧ canAssistIn person m := ⟨matter, judgment, competence person matter judgment⟩

/-- II-II.33.3, ad 3. Aquinas appeals to mutual action in nature. A difference of actuality in one matter can support correction without implying an unqualified hierarchy. -/
theorem two_people_can_each_have_a_capacity_the_other_lacks_under_different_respects
    {P M : Type}
    (competent : P → M → Prop)
    (one other : P)
    (first second : M)
    (oneAdvantage : competent one first ∧ ¬ competent other first)
    (otherAdvantage : competent other second ∧ ¬ competent one second) :
    ¬ (∀ m, competent one m → competent other m) ∧ ¬ (∀ m, competent other m → competent one m) := ⟨fun h => oneAdvantage.2 (h first oneAdvantage.1), fun h => otherAdvantage.2 (h second otherAdvantage.1)⟩

end Aquinas.CorrectionOfficeAndOccasionDisputed
