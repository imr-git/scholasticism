import Scholasticism.Aquinas.ReputationTrueExcellenceAndTheMotiveOfABoastDisputed
import Scholasticism.Aquinas.UnderstatementAndTruth

namespace Aquinas.StandardsOfWisdomAndMotiveInUnderstatementDisputed

/-- II-II.113.1, arg. 1. The objection appeals to Proverbs 30 and Amos 7. Its inference from divinely strengthened speech presupposes its classification as false self-depreciation, a reading Aquinas contests. -/
theorem the_examples_in_proverbs_and_amos_challenge_the_blame_of_understatement_only_if_their_speakers_deny_what_they_know_to_be_true
    {A : Type}
    (inspired falseSelfDepreciation fault : A → Prop)
    (utterance : A)
    (source : inspired utterance)
    (disputedSense : falseSelfDepreciation utterance)
    (incompatibility : ∀ a, inspired a → ¬ fault a) :
    ¬ (∀ a, falseSelfDepreciation a → fault a) := fun h => incompatibility utterance source (h utterance disputedSense)

/-- II-II.113.1, arg. 2. The objection cites Gregory on discerning one’s faults even where ordinary culpability is absent. It would still need to establish that the recognition was made contrary to the speaker’s judgment. -/
theorem gregorys_praise_of_a_sensitive_conscience_does_not_yet_class_its_judgment_as_a_known_falsehood
    {A : Type}
    (belowPerfection knowinglyFalse : A → Prop)
    (avowal : A)
    (acknowledgesShortfall : belowPerfection avowal)
    (furtherPremise : ∀ a, belowPerfection a → knowinglyFalse a) :
    knowinglyFalse avowal := furtherPremise avowal acknowledgesShortfall

/-- II-II.113.1, arg. 3. Aristotle is cited on avoiding inflated self-assertion. The objection transfers the goodness of a purpose to the entire act, which is precisely the proposed inference the reply challenges. -/
theorem a_good_aim_of_avoiding_pride_would_exempt_every_understatement_only_if_it_rectified_any_chosen_act
    {A : Type}
    (aimsAtHumility permissible : A → Prop)
    (act : A)
    (purpose : aimsAtHumility act)
    (sufficiency : ∀ a, aimsAtHumility a → permissible a) :
    permissible act := sufficiency act purpose

/-- II-II.113.1, s. c.. The contrary cites Augustine on lying in pursuit of humility. The earlier moral argument applies once a statement is identified as willfully contrary to one’s mind, whatever its further end. -/
theorem augustines_case_of_lying_for_humility_inherits_the_defect_of_false_signification
    {A : Type}
    (lies hasDueSignification goodAct : A → Prop)
    (statement : A)
    (lie : lies statement)
    (unsuitable : ∀ a, lies a → ¬ hasDueSignification a)
    (integrity : ∀ a, goodAct a → hasDueSignification a) :
    ¬ goodAct statement := Aquinas.LyingAndSignification.a_good_purpose_cannot_supply_a_missing_due_object lies hasDueSignification goodAct unsuitable integrity statement lie

/-- II-II.113.1, ad 1. Aquinas distinguishes worldly wisdom and wisdom relative to God in Proverbs and reads Amos 7 as denying descent from a prophetic line. A divine calling need not presuppose that descent. The proof isolates the reading of Amos. -/
theorem denial_of_prophetic_descent_is_compatible_with_a_prophetic_call
    {P : Type}
    (prophetByDescent called : P → Prop)
    (amos : P)
    (ancestry : ¬ prophetByDescent amos)
    (vocation : called amos) :
    ¬ (∀ p, called p → prophetByDescent p) := fun h => ancestry (h amos vocation)

/-- II-II.113.1, ad 2. The reply distinguishes common justice from its perfection. In the proposed case one genuinely falls short of the further good while meeting the ordinary demand. This supports a candid acknowledgment under the specified measure. -/
theorem failure_against_a_standard_of_perfection_can_be_acknowledged_while_the_ordinary_standard_is_met
    {A : Type}
    (meetsOrdinary meetsPerfect : A → Prop)
    (act : A)
    (ordinary : meetsOrdinary act)
    (further : ¬ meetsPerfect act) :
    ∃ a, meetsOrdinary a ∧ ¬ meetsPerfect a := ⟨act,ordinary,further⟩

/-- II-II.113.1, ad 3. Aquinas cites Augustine and Gregory on preserving truth when avoiding arrogance. The result on the benevolent end of an act also applies when the further purpose is avoiding pride. -/
theorem the_rule_against_using_false_signification_for_a_good_end_applies_when_the_proposed_end_is_humility
    {A : Type}
    (lie dueSignification goodAct aimsToAvoidPride : A → Prop)
    (act : A)
    (falsehood : lie act)
    (purpose : aimsToAvoidPride act)
    (defect : ∀ a, lie a → ¬ dueSignification a)
    (wholeness : ∀ a, goodAct a → dueSignification a) :
    aimsToAvoidPride act ∧ ¬ goodAct act := Aquinas.ScripturalTestimonyMoralObjectsAndConditionalPromisesDisputed.a_benevolent_end_cannot_by_itself_rectify_the_chosen_false_signification lie dueSignification goodAct aimsToAvoidPride act falsehood purpose defect wholeness

/-- II-II.113.2, arg. 1. The arithmetic of the earlier question supplies the example in the present comparison. -/
theorem the_numerical_comparison_between_boasting_and_understatement_establishes_equality_in_the_measure_of_deviation : (4 : Nat) - 3 = 5 - 4 :=
  Aquinas.TrustTestimonyAndModestDisclosureDisputed.four_is_neither_three_nor_five_and_the_two_numerical_errors_are_equal_in_size.2.2

/-- II-II.113.2, arg. 2. The objection cites Aristotle on a case of understatement that is also boasting. An example of overlap and a case of boasting outside it establish an asymmetry of examples without a conclusion about comparative gravity. -/
theorem occasional_overlap_with_boasting_does_not_put_every_understatement_in_the_same_moral_class
    {A : Type}
    (understatement boasting : A → Prop)
    (mixed ordinary : A)
    (both : understatement mixed ∧ boasting mixed)
    (onlyBoast : boasting ordinary ∧ ¬ understatement ordinary) :
    (∃ a, understatement a ∧ boasting a) ∧ ¬ (∀ a, boasting a → understatement a) := ⟨⟨mixed,both⟩,fun h => onlyBoast.2 (h ordinary onlyBoast.1)⟩

/-- II-II.113.2, arg. 3. The objection refers to the particular malicious speaker in Proverbs 26. Its generalization would require all instances of a lowered voice to bear the same inward motive. -/
theorem the_case_of_the_lowered_voice_in_proverbs_does_not_identify_the_motive_of_every_ordinary_case
    {A : Type}
    (lowersVoice malice : A → Prop)
    (described : A)
    (voice : lowersVoice described)
    (inward : malice described) :
    ∃ a, lowersVoice a ∧ malice a := ⟨described,voice,inward⟩

/-- II-II.113.2, s. c.. The contrary cites the customary attractiveness of the understater’s manner in Ethics 4. Aquinas’s exception for a deceptive motive shows why a typical comparison cannot be read as an unrestricted ranking. -/
theorem aristotles_customary_comparison_can_admit_a_case_with_an_opposite_ranking_of_motives
    {A : Type}
    (understates boasts : A → Prop)
    (graver : A → A → Prop)
    (deceptive vain : A)
    (lower : understates deceptive)
    (higher : boasts vain)
    (exceptionalMotive : graver deceptive vain)
    (asymmetric : ∀ a b, graver a b → ¬ graver b a) :
    ¬ (∀ a b, understates a → boasts b → graver b a) := Aquinas.UnderstatementAndTruth.a_deceptive_motive_can_reverse_the_ordinary_comparison_with_boasting understates boasts graver deceptive vain lower higher exceptionalMotive asymmetric

/-- II-II.113.2, ad 1. The reply grants equality under the measure of the subject matter. A second measure can assign distinct motives to acts in that same subject matter. -/
theorem equal_matter_of_false_self_description_does_not_force_equality_of_motive
    {A T G : Type}
    (matter : A → T)
    (motive : A → G)
    (lower higher : A)
    (same : matter lower = matter higher)
    (different : motive lower ≠ motive higher) :
    ¬ (∀ a b, matter a = matter b → motive a = motive b) := fun h => different (h lower higher same)

/-- II-II.113.2, ad 2. Compare the temporal and spiritual coordinates separately. -/
theorem understatement_of_temporal_excellence_and_boasting_about_spiritual_excellence_can_coincide :
    ∃ temporalClaim temporalActual spiritualClaim spiritualActual : Nat,
      temporalClaim < temporalActual ∧ spiritualActual < spiritualClaim :=
  ⟨1, 2, 2, 1, by decide, by decide⟩

/-- II-II.113.2, ad 3. Aquinas appeals to Sirach 19 to specify the inward duplicity of the particular speaker described by Solomon. A restricted interpretation of that kind requires more than lowliness of voice. -/
theorem the_reply_reads_the_proverb_as_a_restricted_judgment_about_false_humility
    {A : Type}
    (outwardlyHumble inwardlyDuplicitous fallsUnderWarning : A → Prop)
    (speaker : A)
    (criterion : ∀ a, fallsUnderWarning a ↔ outwardlyHumble a ∧ inwardlyDuplicitous a)
    (humility : outwardlyHumble speaker)
    (sincere : ¬ inwardlyDuplicitous speaker) :
    outwardlyHumble speaker ∧ ¬ fallsUnderWarning speaker := ⟨humility,fun h => sincere ((criterion speaker).mp h).2⟩

end Aquinas.StandardsOfWisdomAndMotiveInUnderstatementDisputed
