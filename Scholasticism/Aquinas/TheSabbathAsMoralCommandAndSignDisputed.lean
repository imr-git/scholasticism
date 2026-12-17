import Scholasticism.Aquinas.TheDebtsOfTheDecalogueAndTheOrderOfTheFirstTableDisputed

namespace Aquinas.TheSabbathAsMoralCommandAndSignDisputed

/-- II-II.122.4, arg. 1. The objection contrasts Ambrose’s spiritual reading of rest from sin with the ceremony in Exodus 31. Its exclusion from the moral precepts requires supposing that a command with a ceremonial aspect has no moral aspect. -/
theorem the_objection_to_sabbath_observance_treats_its_ceremonial_determination_as_exhausting_the_literal_sense
    {C : Type}
    (ceremonialAspect hasMoralContent : C → Prop)
    (sabbath : C)
    (sign : ceremonialAspect sabbath)
    (exclusive : ∀ c, ceremonialAspect c → ¬ hasMoralContent c) :
    ¬ hasMoralContent sabbath := exclusive sabbath sign

/-- II-II.122.4, arg. 2. The objection compares the Sabbath to other days, places, and sacred things. The inference from the omission of those things to the omission of the Sabbath requires that their fitness for a general precept be identical. -/
theorem the_argument_from_other_sacred_days_and_objects_requires_a_uniform_rule_for_every_ceremonial_sign
    {C : Type}
    (sign inDecalogue : C → Prop)
    (sabbath other : C)
    (both : sign sabbath ∧ sign other)
    (omitted : ¬ inDecalogue other)
    (uniformity : ∀ a b, sign a → sign b → inDecalogue a → inDecalogue b) :
    ¬ inDecalogue sabbath := fun h => omitted (uniformity sabbath other both.1 both.2 h)

/-- II-II.122.4, arg. 3. The objection adduces service in the temple, travel and care of animals. A permitted bodily act in these accounts is a counterexample to the premise that any bodily work transgresses the command. -/
theorem permitted_sabbath_work_challenges_the_objection_only_to_an_unqualified_prohibition_of_bodily_activity
    {A : Type}
    (bodilyWork transgresses : A → Prop)
    (templeService : A)
    (activity : bodilyWork templeService)
    (blameless : ¬ transgresses templeService) :
    ¬ (∀ a, bodilyWork a → transgresses a) := fun h => blameless (h templeService activity)

/-- II-II.122.4, arg. 4. The objection compares Sunday practices with the ancient Sabbath observance. A difference in particular permitted acts challenges identity of all details, leaving open identity of a general duty. -/
theorem a_difference_in_the_applicable_day_and_its_observance_requires_distinguishing_what_the_command_preserves
    {A : Type}
    (permittedThen permittedLater : A → Prop)
    (exampleAct : A)
    (later : permittedLater exampleAct)
    (former : ¬ permittedThen exampleAct) :
    ¬ (∀ a, permittedLater a ↔ permittedThen a) := fun h => former ((h exampleAct).mp later)

/-- II-II.122.4, s. c.. The contrary invokes Scripture without a further argument. The answer quotes Exodus 20 and explains its reference to creation and rest by the appointment of time for worship. -/
theorem the_scriptural_sign_of_the_seventh_day_leads_to_worship_through_the_time_set_apart
    {D : Type}
    (recallsRest setApart permitsWorship : D → Prop)
    (seventh : D)
    (exodus : recallsRest seventh)
    (prescribed : setApart seventh)
    (availability : ∀ d, setApart d → permitsWorship d) :
    recallsRest seventh ∧ permitsWorship seventh := Aquinas.DecalogueAndJustice.the_sabbath_signifies_divine_rest_through_a_time_set_apart recallsRest setApart permitsWorship seventh exodus prescribed availability

/-- II-II.122.4, ad 1. Aquinas distinguishes a moral requirement to appoint some time to God from the determination of the seventh day. He also gives allegorical, moral and anagogical readings. The First Part’s rule yields the compatibility of two of those readings when their figurative premises are granted. -/
theorem the_sabbath_sign_can_ground_readings_of_christs_rest_and_the_final_rest_of_the_blessed
    {W T : Type}
    (literal : W → T → Prop)
    (figures : T → T → Prop)
    (words : W)
    (event christRest blessedRest : T)
    (history : literal words event)
    (unique : ∀ x, literal words x → x = event)
    (allegory : figures event christRest)
    (anagogy : figures event blessedRest)
    (distinct : christRest ≠ blessedRest) :
    ∃ a b, a ≠ b ∧ Aquinas.SacredDoctrine.spiritualSense literal figures words a ∧ Aquinas.SacredDoctrine.spiritualSense literal figures words b := (Aquinas.ScripturalSenses.two_spiritual_readings_can_share_one_literal_event literal figures words event christRest blessedRest history unique allegory anagogy distinct).2

/-- II-II.122.4, ad 2. Aquinas contrasts signs of particular divine effects with the sign of creation of the whole. Its common scope supplies a ground of preference in a collection of general commands. -/
theorem creation_as_a_common_benefit_gives_a_distinct_reason_for_selecting_its_sign_among_the_general_precepts
    {S : Type}
    (signOfCommonBenefit fittingForGeneralPrecept : S → Prop)
    (sabbath : S)
    (creation : signOfCommonBenefit sabbath)
    (breadth : ∀ s, signOfCommonBenefit s → fittingForGeneralPrecept s) :
    fittingForGeneralPrecept sabbath := breadth sabbath creation

/-- II-II.122.4, ad 3. Aquinas distinguishes the end of worship from cessation of work and reads the temple service and teaching of Scripture under that end. He also discusses necessities of life and service to others. The proof concerns service constituting the end itself. -/
theorem work_that_directly_constitutes_divine_service_is_consistent_with_the_end_of_sabbath_rest
    {A : Type}
    (servesWorship bodilyWork contraryToSabbathEnd : A → Prop)
    (sacredService : A)
    (purpose : servesWorship sacredService)
    (physical : bodilyWork sacredService)
    (endRule : ∀ a, servesWorship a → ¬ contraryToSabbathEnd a) :
    ∃ a, bodilyWork a ∧ ¬ contraryToSabbathEnd a := ⟨sacredService,physical,endRule sacredService purpose⟩

/-- II-II.122.4, ad 4. Aquinas ascribes the observance of Sunday to ecclesial institution and Christian custom. The shared end of setting aside time permits a difference in particular acts allowed under the two disciplines. This reconstructs his account of the two laws. -/
theorem a_continuing_obligation_to_set_aside_time_is_compatible_with_different_particular_days_and_practices
    {D A : Type}
    (setApart : D → Prop)
    (permits : D → A → Prop)
    (sabbath sunday : D)
    (preparation : A)
    (commonDuty : setApart sabbath ∧ setApart sunday)
    (newerUsage : permits sunday preparation)
    (distinction : ¬ permits sabbath preparation) :
    (setApart sabbath ∧ setApart sunday) ∧ ¬ (∀ a, permits sunday a ↔ permits sabbath a) := ⟨commonDuty,fun h => distinction ((h preparation).mp newerUsage)⟩

end Aquinas.TheSabbathAsMoralCommandAndSignDisputed
