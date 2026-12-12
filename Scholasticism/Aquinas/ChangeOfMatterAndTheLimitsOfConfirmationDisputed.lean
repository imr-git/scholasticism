import Scholasticism.Aquinas.SincereIntentionAndTheTwoDebtsOfAnOathDisputed

namespace Aquinas.ChangeOfMatterAndTheLimitsOfConfirmationDisputed

/-- II-II.89.9, arg. 1. The objector compares the truth required of assertions about the past with performance of promises. A rule forbidding a change in prior fact reaches future matter only if that matter is also immutable. -/
theorem the_parallel_with_past_truth_depends_on_treating_future_matter_as_equally_fixed
    {A : Type}
    (fixedMatter mayChangeItsMatter : A → Prop)
    (futureUndertaking : A)
    (analogy : fixedMatter futureUndertaking)
    (fixedRule : ∀ a, fixedMatter a → ¬ mayChangeItsMatter a) :
    ¬ mayChangeItsMatter futureUndertaking := fixedRule futureUndertaking analogy

/-- II-II.89.9, arg. 2. The objector argues from the beneficiary to every other person. The argument needs every power of release in another person to imply the same power in the beneficiary. -/
theorem the_objection_from_the_beneficiarys_own_inability_to_release_needs_a_comparison_of_authority
    {P : Type}
    (canRelease : P → Prop)
    (beneficiary : P)
    (proposedLimit : ¬ canRelease beneficiary)
    (comparative : ∀ p, canRelease p → canRelease beneficiary) :
    ¬ (∃ p, canRelease p) := fun ⟨p, h⟩ => proposedLimit (comparative p h)

/-- II-II.89.9, arg. 3. The objection tests an analogy with vows against canonical jurisdiction. An instance where one bishop lacks competence is consistent with another having competence in the case. -/
theorem a_limit_on_the_power_of_every_bishop_does_not_by_itself_exclude_each_authorized_release
    {P A : Type}
    (hasCompetence : P → A → Prop)
    (bishop superior : P)
    (matter : A)
    (limit : ¬ hasCompetence bishop matter)
    (authority : hasCompetence superior matter) :
    (¬ (∀ p, hasCompetence p matter)) ∧ (∃ p, hasCompetence p matter) := ⟨fun h => limit (h bishop), ⟨superior, authority⟩⟩

/-- II-II.89.9, s. c.. The contrary argues from the prior comparison with vows. The dispensable case transfers only under a rule linking the strength compared to the scope of release. -/
theorem the_contrary_transfers_dispensability_from_a_vow_under_a_comparison_of_obligations
    {A : Type}
    (stronger : A → A → Prop)
    (dispensable : A → Prop)
    (vow oath : A)
    (priorComparison : stronger vow oath)
    (possible : dispensable vow)
    (lesser : ∀ a b, stronger a b → dispensable a → dispensable b) :
    dispensable oath := lesser vow oath priorComparison possible

/-- II-II.89.9, ad 1. Aquinas expressly applies his answer about vows to the future matter of an oath. Removing a particular matter can preserve the general norm over what the oath still includes. -/
theorem the_dispensation_argument_for_vows_applies_to_the_changed_matter_of_a_promissory_oath
    {A : Type}
    (remainsWithinOath dueInFidelity : A → Prop)
    (alteredCase : A)
    (general : ∀ a, remainsWithinOath a → dueInFidelity a)
    (changed : ¬ remainsWithinOath alteredCase) :
    (∀ a, remainsWithinOath a → dueInFidelity a) ∧ ¬ (∀ a, remainsWithinOath a) := Aquinas.DispensationCommutationAndTheOfficeOfTheStewardDisputed.removing_a_case_from_the_matter_of_a_vow_preserves_the_general_duty_to_perform_what_it_still_covers remainsWithinOath dueInFidelity alteredCase general changed

/-- II-II.89.9, ad 2. The reply distinguishes service for the promisee from a pious undertaking made for God or for others. An express condition can reserve the promisee’s decision even when the principal benefit is another’s. -/
theorem waiving_ones_own_benefit_and_waiving_a_promise_made_for_another_are_different_title_claims
    {A : Type}
    (ownBenefit reservesDecision mayRelease : A → Prop)
    (service alms conditioned : A)
    (serviceTitle : ownBenefit service)
    (otherBeneficiary : ¬ ownBenefit alms)
    (unrestricted : ¬ reservesDecision alms)
    (condition : reservesDecision conditioned)
    (title : ∀ a, mayRelease a ↔ (ownBenefit a ∨ reservesDecision a)) :
    mayRelease service ∧ ¬ mayRelease alms ∧ mayRelease conditioned := ⟨(title service).2 (Or.inl serviceTitle), fun h => ((title alms).1 h).elim otherBeneficiary unrestricted, (title conditioned).2 (Or.inr condition)⟩

/-- II-II.89.9, ad 3. Aquinas distinguishes a plainly wrongful act, a doubt about a particular case, and substitution of a better act for a lawful one. An obligation to do what is plainly wrongful already fails his condition of justice. -/
theorem a_manifestly_unjust_undertaking_requires_no_intervening_dispensation_to_exclude_its_performance
    {A : Type}
    (fittingMatter dutyOfFidelity : A → Prop)
    (plainlyWrong : A)
    (wrong : ¬ fittingMatter plainlyWrong)
    (integrity : ∀ a, dutyOfFidelity a → fittingMatter a) :
    ¬ dutyOfFidelity plainlyWrong := Aquinas.DispensationCommutationAndTheOfficeOfTheStewardDisputed.fidelity_does_not_impose_a_work_that_fails_the_conditions_of_fitting_vowed_matter fittingMatter dutyOfFidelity plainlyWrong wrong integrity

/-- II-II.89.10, arg. 1. The objection appeals to Hebrews 6. Moving from the value of confirming one’s speech to license to swear requires confirmation by oath to be suitable whenever speech can be confirmed. -/
theorem the_general_value_of_confirmation_entails_unrestricted_swearing_only_if_every_situation_calls_for_this_means
    {S : Type}
    (mayConfirm maySwear : S → Prop)
    (general : ∀ s, mayConfirm s)
    (assumedMeans : ∀ s, mayConfirm s → maySwear s) :
    ∀ s, maySwear s := fun s => assumedMeans s (general s)

/-- II-II.89.10, arg. 2. The objection reasons from ordinary swearing by God to swearing on the Gospels. Frequency entails permission only under a premise licensing that practice, before comparison with the less exalted sign. -/
theorem ordinary_practice_and_the_relative_rank_of_invoked_objects_are_separate_premises_in_the_objection
    {A : Type}
    (customary allowable : A → Prop)
    (byGod onGospels : A)
    (practice : customary byGod)
    (bridge : ∀ a, customary a → allowable a)
    (comparison : allowable byGod → allowable onGospels) :
    allowable onGospels := comparison (bridge byGod practice)

/-- II-II.89.10, arg. 3. The objection invokes the maxim about contrary causes. One effect is excluded on one ground and another contrary ground only if those grounds cannot independently exclude it. -/
theorem opposed_grounds_of_exemption_require_disjoint_effects_only_under_the_objectors_extra_assumption
    {P : Type}
    (insufficientAuthority eminentAuthority exempt : P → Prop)
    (young minister : P)
    (insufficient : insufficientAuthority young)
    (eminent : eminentAuthority minister)
    (first : ∀ p, insufficientAuthority p → exempt p)
    (second : ∀ p, eminentAuthority p → exempt p) :
    exempt young ∧ exempt minister := ⟨first young insufficient, second minister eminent⟩

/-- II-II.89.10, arg. 4. The objector combines Matthew 11 and Revelation 10. Angelic dignity and an actual oath show an instance compatible with high dignity, and the further inference concerning human beings requires an analogy of occasions. -/
theorem the_angels_oath_in_revelation_gives_a_comparison_only_if_the_reason_for_swearing_transfers
    {P : Type}
    (exalted swears : P → Prop)
    (angel : P)
    (matthew : exalted angel)
    (revelation : swears angel) :
    ¬ (∀ p, exalted p → ¬ swears p) := fun h => h angel matthew revelation

/-- II-II.89.10, s. c.. The contrary cites a historical canonical alternative. If such an answer is admissible, a sworn answer cannot be the sole admissible way of answering in this case. -/
theorem the_cited_canonical_inquiry_allows_a_priest_to_answer_by_his_consecration_in_place_of_an_oath
    {A : Type}
    (admissible sworn : A → Prop)
    (answerByConsecration : A)
    (canon : admissible answerByConsecration)
    (substitute : ¬ sworn answerByConsecration) :
    ¬ (∀ a, admissible a → sworn a) := fun h => substitute (h answerByConsecration canon)

/-- II-II.89.10, ad 1. Aquinas gives two reasons an oath may be set aside. In one case the speaker cannot supply the confirmation. In another case the speaker’s word is already adequate and needs no confirmation. -/
theorem the_ability_to_supply_confirmation_and_the_need_to_supply_it_are_independent_conditions
    {P : Type}
    (canConfirm needsConfirmation mayRequireOath : P → Prop)
    (unable alreadyTrusted : P)
    (capacity : ¬ canConfirm unable)
    (trust : ¬ needsConfirmation alreadyTrusted)
    (grounds : ∀ p, mayRequireOath p → canConfirm p ∧ needsConfirmation p) :
    ¬ mayRequireOath unable ∧ ¬ mayRequireOath alreadyTrusted := ⟨fun h => capacity (grounds unable h).1, fun h => trust (grounds alreadyTrusted h).2⟩

/-- II-II.89.10, ad 2. The reply invokes Augustine on the object of the oath and distinguishes deliberate ceremony from a casual expression. The two comparisons can point in opposite directions in the same pair of cases. -/
theorem ranking_by_the_object_invoked_can_differ_from_ranking_by_the_deliberateness_of_the_speakers_manner
    {A : Type}
    (higherObject moreDeliberate : A → A → Prop)
    (byGod onGospels : A)
    (objectRank : higherObject byGod onGospels)
    (mannerRank : moreDeliberate onGospels byGod)
    (asymmetry : ∀ a b, moreDeliberate a b → ¬ moreDeliberate b a) :
    ¬ (∀ a b, higherObject a b → moreDeliberate a b) := fun h => asymmetry onGospels byGod mannerRank (h byGod onGospels objectRank)

/-- II-II.89.10, ad 3. The three ranks model the shape of the medieval comparison. -/
inductive WitnessAuthority where | lacking | adequate | exceptional

def requiresOrdinaryConfirmation : WitnessAuthority → Prop
  | .adequate => True
  | .lacking | .exceptional => False

theorem excess_and_defect_can_both_lie_outside_the_interval_in_which_an_oath_is_to_be_required :
    ¬ requiresOrdinaryConfirmation .lacking ∧
    requiresOrdinaryConfirmation .adequate ∧ ¬ requiresOrdinaryConfirmation .exceptional :=
  ⟨id, True.intro, id⟩

/-- II-II.89.10, ad 4. The reply reads Revelation 10 with Hebrews 6. The angel’s oath manifests the firmness of the divine disposition. Its use need not bespeak doubt about the angel’s own assertion. -/
theorem the_angels_oath_can_signify_an_immutable_disposition_without_signifying_a_defect_in_the_angels_credibility
    {A : Type}
    (signifiesFirmDisposition presupposesUnreliableSpeaker : A → Prop)
    (angelsOath : A)
    (revelation : signifiesFirmDisposition angelsOath)
    (credibility : ¬ presupposesUnreliableSpeaker angelsOath) :
    ¬ (∀ a, signifiesFirmDisposition a → presupposesUnreliableSpeaker a) := fun h => credibility (h angelsOath revelation)

end Aquinas.ChangeOfMatterAndTheLimitsOfConfirmationDisputed
