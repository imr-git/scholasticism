import Scholasticism.Aquinas.ProfessionalSkillFidelityAndReasonableFeesDisputed
import Scholasticism.Aquinas.JusticeAndInsult

namespace Aquinas.SignsOfDishonorAndTheAimsOfRebukeDisputed

/-- II-II.72.1, arg. 1. The objector claims words harm neither property nor person and assumes these exhaust the harms relevant to injustice. -/
theorem the_first_objection_excludes_verbal_injustice_only_by_restricting_injury_to_body_or_possessions
    {A : Type}
    (bodilyHarm propertyHarm injurious : A → Prop)
    (remark : A)
    (body : ¬ bodilyHarm remark)
    (property : ¬ propertyHarm remark)
    (exhaustive : ∀ a, injurious a → bodilyHarm a ∨ propertyHarm a) :
    ¬ injurious remark := fun h => (exhaustive remark h).elim body property

/-- II-II.72.1, arg. 2. The objector argues from the greater loss a deed can cause to excluding speech. A pair of positive unequal losses exhibits the gap. -/
theorem a_deed_that_inflicts_greater_dishonor_does_not_rule_out_a_lesser_dishonor_by_words
    (verbal bodily : Nat)
    (realLoss : 0 < verbal)
    (comparison : verbal < bodily) :
    0 < verbal ∧ 0 < bodily := ⟨realLoss, Nat.lt_trans realLoss comparison⟩

/-- II-II.72.1, arg. 3. The objector distinguishes contumelia, convicium and improperium and infers contumelia lies outside speech. Two distinct types can share a verbal medium. -/
theorem distinct_names_for_reproach_do_not_by_themselves_divide_their_underlying_medium
    {K M : Type}
    (medium : K → M)
    (one other : K)
    (speech : M)
    (difference : one ≠ other)
    (first : medium one = speech)
    (second : medium other = speech) :
    one ≠ other ∧ medium one = medium other := ⟨difference, first.trans second.symm⟩

/-- II-II.72.1, s. c.. The contrary cites Jeremiah 20 and reads the report of hearing as an instance of the verbal signification at issue. -/
theorem jeremiahs_hearing_of_insults_supplies_an_instance_of_a_verbal_injury
    {A : Type}
    (heardInsult verbalSign : A → Prop)
    (occasion : A)
    (jeremiah : heardInsult occasion)
    (interpretation : ∀ a, heardInsult a → verbalSign a) :
    ∃ a, heardInsult a ∧ verbalSign a := ⟨occasion, jeremiah, interpretation occasion jeremiah⟩

/-- II-II.72.1, ad 1. Aquinas distinguishes audible sound from what a sound signifies to a hearer. Private contempt can withhold reverence even without other witnesses. -/
theorem the_harm_of_speech_as_a_sign_can_affect_honor_without_a_bodily_or_proprietary_loss
    {A : Type}
    (conveysContempt withholdsReverence materialLoss : A → Prop)
    (remark : A)
    (sign : conveysContempt remark)
    (meaning : ∀ a, conveysContempt a → withholdsReverence a)
    (noLoss : ¬ materialLoss remark) :
    withholdsReverence remark ∧ ¬ materialLoss remark := ⟨meaning remark sign, noLoss⟩

/-- II-II.72.1, ad 2. The reply distinguishes doing harm to a good from signifying contempt for a person. The earlier semiotic example supplies a gesture that functions in the latter way. -/
theorem a_wordless_deed_can_enter_the_extended_sense_of_insult_through_what_it_signifies
    {A : Type}
    (gesture spoken signifiesContempt : A → Prop)
    (sign : A)
    (action : gesture sign)
    (wordless : ¬ spoken sign)
    (meaning : signifiesContempt sign) :
    ∃ a, gesture a ∧ signifiesContempt a ∧ ¬ spoken a := Aquinas.JusticeAndInsult.a_gesture_can_have_the_dishonoring_significance_of_words gesture spoken signifiesContempt sign action wordless meaning

inductive RemarkGround where
  | allegedFault | affliction | formerNeed
  deriving DecidableEq

def NamedByConvicium (g : RemarkGround) : Prop := g = .allegedFault ∨ g = .affliction

/-- II-II.72.1, ad 3. A reproach may name an affliction without imputing fault. -/
theorem the_three_deficiencies_in_the_reply_do_not_all_impute_a_moral_fault :
    ∃ g : RemarkGround, NamedByConvicium g ∧ g ≠ .allegedFault ∧ g ≠ .formerNeed :=
  ⟨.affliction, Or.inr rfl, by decide, by decide⟩

/-- II-II.72.2, arg. 1. The objection cites Aristotle’s Ethics IV on good-humored speech and uses a virtuous instance to rebut wholesale classification as mortal fault. -/
theorem aristotles_eutrapelia_provides_a_case_against_identifying_every_jest_with_mortal_insult
    {A : Type}
    (playful virtuous mortal : A → Prop)
    (jest : A)
    (humor : playful jest)
    (eutrapelia : virtuous jest)
    (virtue : ∀ a, virtuous a → ¬ mortal a) :
    ¬ (∀ a, playful a → mortal a) := fun h => virtue jest eutrapelia (h jest humor)

/-- II-II.72.2, arg. 2. The objector cites Galatians 3 and Luke 24 as instances of rebuke and assumes the rebukes are blameless. This refutes a judgment based solely on use of the same severe expression. -/
theorem pauls_rebuke_in_galatians_and_christs_in_luke_challenge_a_classification_by_the_word_alone
    {A : Type}
    (usesSevereExpression mortal : A → Prop)
    (rebuke : A)
    (scripturalExpression : usesSevereExpression rebuke)
    (blameless : ¬ mortal rebuke) :
    ¬ (∀ a, usesSevereExpression a → mortal a) := fun h => blameless (h rebuke scripturalExpression)

/-- II-II.72.2, arg. 3. The objection cites sudden speech with slight anger. The I–II distinction between gravity in kind and deliberation separates the two moral questions. -/
theorem a_sudden_expression_in_a_grave_matter_can_lack_the_deliberation_required_for_full_imputation
    {A : Type}
    (graveKind deliberate fullyMortal : A → Prop)
    (expression : A)
    (matter : graveKind expression)
    (sudden : ¬ deliberate expression)
    (humanAct : ∀ a, fullyMortal a → deliberate a) :
    graveKind expression ∧ ¬ fullyMortal expression := Aquinas.MoralVenialMortal.lack_of_deliberation_prevents_full_mortal_imputation graveKind deliberate fullyMortal expression matter sudden humanAct

/-- II-II.72.2, s. c.. The contrary takes Matthew 5’s warning about Gehenna together with the premise that liability to eternal punishment presupposes mortal fault. -/
theorem the_warning_in_matthew_five_supports_gravity_under_the_contrarys_theological_premise
    {A : Type}
    (underWarning mortal : A → Prop)
    (insult : A)
    (matthew : underWarning insult)
    (judgment : ∀ a, underWarning a → mortal a) :
    mortal insult := judgment insult matthew

/-- II-II.72.2, ad 1. Aquinas distinguishes proportionate humor from securing laughter regardless of another’s distress. The earlier account of joking and grave carelessness supplies the limiting case. -/
theorem amusing_the_observers_does_not_excuse_a_jest_that_gravely_disregards_the_person_addressed
    {A : Type}
    (intendedAsJoke gravelyCareless whollyExcused : A → Prop)
    (speech : A)
    (jest : intendedAsJoke speech)
    (heedlessness : gravelyCareless speech)
    (accountability : ∀ a, whollyExcused a → ¬ gravelyCareless a) :
    intendedAsJoke speech ∧ ¬ whollyExcused speech := Aquinas.JusticeAndInsult.a_joking_purpose_can_coexist_with_culpable_disregard_of_serious_harm intendedAsJoke gravelyCareless whollyExcused speech jest heedlessness accountability

/-- II-II.72.2, ad 2. The reply reads the rebukes as directed to correction and adds Augustine’s restriction of severe language to rare and substantial need. -/
theorem augustines_restriction_of_severe_rebuke_to_rare_necessity_qualifies_the_scriptural_examples
    {A : Type}
    (corrective necessary justifiedSevereRebuke : A → Prop)
    (unnecessaryRebuke : A)
    (aim : corrective unnecessaryRebuke)
    (noNeed : ¬ necessary unnecessaryRebuke)
    (augustine : ∀ a, justifiedSevereRebuke a → necessary a) :
    corrective unnecessaryRebuke ∧ ¬ justifiedSevereRebuke unnecessaryRebuke := ⟨aim, fun h => noNeed (augustine unnecessaryRebuke h)⟩

/-- II-II.72.2, ad 3. The reply considers a slight remark under slight anger without settled intent to dishonor. A slight fault can remain while the deliberate formal object is absent. -/
theorem a_slight_word_without_a_settled_intention_and_a_deliberate_dishonoring_have_different_conditions
    {A : Type}
    (slightFault settledDishonor deliberateInsult : A → Prop)
    (remark : A)
    (fault : slightFault remark)
    (intent : ¬ settledDishonor remark)
    (formalObject : ∀ a, deliberateInsult a → settledDishonor a) :
    slightFault remark ∧ ¬ deliberateInsult remark := ⟨fault, fun h => intent (formalObject remark h)⟩

end Aquinas.SignsOfDishonorAndTheAimsOfRebukeDisputed
