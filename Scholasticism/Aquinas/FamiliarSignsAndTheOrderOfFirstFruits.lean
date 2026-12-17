import Scholasticism.Aquinas.TheRepresentativenessOfWitnessesAndTheInfancyAccounts

namespace Aquinas.FamiliarSignsAndTheOrderOfFirstFruits

/-- III.36.5, arg. 1. The objection treats angels as spirits and the birth as bodily. Their difference in mode yields a prohibition only if the messenger and event need to be of like mode. -/
theorem a_spiritual_messenger_would_be_unfit_to_announce_a_bodily_birth_only_if_an_announcement_must_match_the_mode_of_the_event
    {M E : Type}
    (angel : M)
    (birth : E)
    (spiritual : M → Prop)
    (bodily : E → Prop)
    (announces : M → E → Prop)
    (messenger : spiritual angel)
    (event : bodily birth)
    (restriction : ∀ m e, spiritual m → bodily e → ¬ announces m e) :
    ¬ announces angel birth := restriction _ _ messenger event

/-- III.36.5, ad 1. Aquinas distinguishes what could be seen by the witnesses from the divine dignity hidden under its appearance. A birth with one visible aspect can still require a messenger for its other content. -/
theorem the_visible_body_and_the_hidden_divine_dignity_supply_distinct_contents_for_one_announcement
    {C : Type}
    (flesh divinity : C)
    (evident needsAnnouncement : C → Prop)
    (visible : evident flesh)
    (hidden : ¬ evident divinity)
    (disclosure : ∀ c, ¬ evident c → needsAnnouncement c) :
    (evident flesh ∧ needsAnnouncement divinity) ∧ flesh ≠ divinity := ⟨⟨visible,disclosure _ hidden⟩,fun eq => hidden (eq ▸ visible)⟩

/-- III.36.5, arg. 2. The objection starts from the lack of visible angelic appearance to Simeon and Anna and their greater affinity to angels. It must assume that a visible manifestation given to one with lesser affinity would also have been given to them. -/
theorem greater_affinity_to_angels_would_exclude_their_appearance_to_shepherds_only_if_such_appearances_were_monotone_in_affinity
    {P : Type}
    (shepherd justOne : P)
    (visibleAngel : P → Prop)
    (closer : P → P → Prop)
    (nearer : closer justOne shepherd)
    (noVision : ¬ visibleAngel justOne)
    (monotone : ∀ a b, closer a b → visibleAngel b → visibleAngel a) :
    ¬ visibleAngel shepherd := fun vision => noVision (monotone _ _ nearer vision)

/-- III.36.5, ad 2. The just in the text have a sufficient interior prompting. The inference concerns whether an additional external sign is needed, while another recipient can appropriately receive an external sign. -/
theorem a_sufficient_interior_disclosure_removes_the_necessity_of_a_visible_angel_without_questioning_its_suitability_for_someone_else
    {P : Type}
    (justOne shepherd : P)
    (sufficientInterior needsExternal receivesExternal : P → Prop)
    (interior : sufficientInterior justOne)
    (sufficiency : ∀ p, sufficientInterior p → ¬ needsExternal p)
    (visible : receivesExternal shepherd) :
    ¬ needsExternal justOne ∧ receivesExternal shepherd := ⟨sufficiency _ interior,visible⟩

/-- III.36.5, arg. 3. The objection places the star among things that occasion a belief in stellar determination of births and applies its rule concerning occasions of error. The reply disputes that characterization of this star. -/
theorem a_sign_that_really_strengthened_fatalism_would_be_inappropriate_under_the_claim_that_occasions_of_error_are_to_be_removed
    {S : Type}
    (star : S)
    (supportsFatalism avoid fitting : S → Prop)
    (risk : supportsFatalism star)
    (occasion : ∀ s, supportsFatalism s → avoid s)
    (principle : ∀ s, avoid s → ¬ fitting s) :
    ¬ fitting star := principle _ (occasion _ risk)

/-- III.36.5, ad 3. Augustine contrasts a sign serving a birth with a stellar course determining it. Chrysostom likewise distinguishes starting from the birth hour to predict a future from starting with the star to learn of the birth. The ordinary unaltered course required by the proposed inference is precisely what this account excludes. -/
theorem a_star_whose_course_responds_to_an_already_occurred_birth_is_not_evidence_that_an_unchanged_course_fixed_that_birth
    {S : Type}
    (star : S)
    (respondsToBirth ordinaryCourse evidencesOrdinaryDetermination : S → Prop)
    (newSign : respondsToBirth star)
    (contrast : ∀ s, respondsToBirth s → ¬ ordinaryCourse s)
    (needed : ∀ s, evidencesOrdinaryDetermination s → ordinaryCourse s) :
    (respondsToBirth star ∧ ¬ ordinaryCourse star) ∧ ¬ evidencesOrdinaryDetermination star := ⟨⟨newSign,contrast _ newSign⟩,fun alleged => contrast _ newSign (needed _ alleged)⟩

/-- III.36.5, arg. 4. The objector demands certainty in a sign and claims the star lacks it. Its conclusion depends on what interpretive resources are allowed in judging the sign’s meaning. -/
theorem requiring_a_sign_to_be_determinate_excludes_a_star_if_the_star_is_assumed_to_lack_a_determinate_meaning
    {S : Type}
    (star : S)
    (definite fitting : S → Prop)
    (criterion : ∀ s, fitting s → definite s)
    (uncertainty : ¬ definite star) :
    ¬ fitting star := fun apt => uncertainty (criterion _ apt)

/-- III.36.5, ad 4. Of the four proposals Aquinas lists, one joins an extraordinary star to the interpretation of Numbers 24:17 attributed to the Magi. This proof reconstructs that proposal. It is distinct from the apocryphal Seth story, an angelic admonition, and Leo’s illumination of the mind. -/
theorem an_extraordinary_appearance_and_balaams_interpretive_tradition_can_jointly_identify_the_sign_of_a_king
    {S : Type}
    (star : S)
    (unusual fitsTradition identifiedAsRoyal : S → Prop)
    (appearance : unusual star)
    (balaam : fitsTradition star)
    (reading : ∀ s, unusual s → fitsTradition s → identifiedAsRoyal s) :
    identifiedAsRoyal star ∧ (∃ s, unusual s ∧ fitsTradition s) := ⟨reading _ appearance balaam,⟨star,appearance,balaam⟩⟩

/-- III.36.5, s. c.. The counterauthority reads Deuteronomy 32:4 on divine works as a rule for fitting arrangement. It applies when the given manifestation is taken to be such a work. -/
theorem applying_deuteronomys_attribution_of_perfection_to_a_divine_work_supplies_a_warrant_for_its_fitting_sign
    {E : Type}
    (disclosure : E)
    (divineWork perfect fittingSigns : E → Prop)
    (agency : divineWork disclosure)
    (deuteronomy : ∀ e, divineWork e → perfect e)
    (arrangement : ∀ e, perfect e → fittingSigns e) :
    fittingSigns disclosure := arrangement _ (deuteronomy _ agency)

/-- III.36.5, co.. Aquinas compares explanation by what is better known to a hearer in a syllogism and revelation by a familiar sign. A star is familiar to a Magus, an angelic message to a shepherd in Israel’s tradition. Distinct examples suffice to reject a uniform familiarity rule when one sign is unfamiliar to a particular hearer. -/
theorem relative_familiarity_can_explain_the_suitability_of_two_different_visible_signs_without_making_one_sign_familiar_to_every_recipient
    {P S : Type}
    (magus shepherd : P)
    (star angel : S)
    (familiar fitting : P → S → Prop)
    (observer : familiar magus star)
    (tradition : familiar shepherd angel)
    (teaching : ∀ p s, familiar p s → fitting p s)
    (difference : ¬ familiar shepherd star) :
    (fitting magus star ∧ fitting shepherd angel) ∧ ¬ (∀ p, familiar p star) := ⟨Aquinas.Tertia.the_choice_of_sign_is_relative_to_the_recipient P S magus shepherd star angel familiar fitting observer tradition teaching,fun all => difference (all _)⟩

/-- III.36.6, arg. 1. The objector cites Wisdom 6 and Simeon waiting for the consolation of Israel in Luke 2. Inferring his precedence over the other witnesses requires an order-preserving rule from desire to time of discovery. -/
theorem simeons_desire_would_entail_priority_in_disclosure_only_if_the_temporal_order_always_followed_greater_desire
    {P : Type}
    (simeon shepherd : P)
    (greaterDesire earlier : P → P → Prop)
    (desire : greaterDesire simeon shepherd)
    (rule : ∀ p q, greaterDesire p q → earlier p q) :
    earlier simeon shepherd := rule _ _ desire

/-- III.36.6, ad 1. In the reply the temporal order figures a further point from Romans 9 about antecedent expectation and reception. The waiting of Simeon together with an earlier witness supplies a counterexample to the proposed unqualified rule. -/
theorem simeons_expectation_and_his_later_recognition_block_an_unrestricted_rule_from_desire_to_priority
    {P : Type}
    (simeon shepherd : P)
    (moreEager : P → P → Prop)
    (day : P → Nat)
    (expectation : moreEager simeon shepherd)
    (sequence : day shepherd < day simeon) :
    ¬ (∀ p q, moreEager p q → day p < day q) := fun all => Nat.lt_asymm sequence (all _ _ expectation)

/-- III.36.6, arg. 2. From Romans 11 the objector takes the fullness of the Gentiles before the fullness of Israel. Transferring that sequence to first witnesses requires a principle identifying the ordering of completion with the ordering of beginning. -/
theorem the_priority_of_gentile_fullness_would_order_the_first_witnesses_that_way_only_if_fullness_and_first_fruits_always_had_the_same_order
    {G : Type}
    (israel nations : G)
    (fullnessBefore firstBefore : G → G → Prop)
    (romans : fullnessBefore nations israel)
    (transfer : ∀ p q, fullnessBefore p q → firstBefore p q) :
    firstBefore nations israel := transfer _ _ romans

/-- III.36.6, ad 2. The first fruits of Israel precede the first fruits of the Gentiles, while the fullness of the Gentiles precedes the fullness of Israel. The two orderings can hold together and so refute a universal transfer between them. -/
theorem two_groups_can_have_oppositely_ordered_beginnings_and_completions
    {G : Type}
    (israel nations : G)
    (first full : G → Nat)
    (apostles : first israel < first nations)
    (romans : full nations < full israel) :
    (first israel < first nations ∧ full nations < full israel) ∧ ¬ (∀ p q, full p < full q → first p < first q) := ⟨⟨apostles,romans⟩,fun transfer => Nat.lt_asymm apostles (transfer _ _ romans)⟩

/-- III.36.6, arg. 3. The objection reads the two-year bound in Matthew 2 as the date at which the Magi came. An age below a bound also satisfies it. The bound alone cannot identify the elapsed time with its maximal value. -/
theorem an_upper_age_bound_does_not_fix_the_elapsed_interval_without_an_assumption_of_equality_at_the_bound
    (younger upper : Nat)
    (below : younger < upper) :
    younger ≤ upper ∧ younger ≠ upper := ⟨Nat.le_of_lt below,Nat.ne_of_lt below⟩

/-- III.36.6, ad 3. One alternative recorded by Aquinas distinguishes seeing the star before the birth from visiting after it. The elapsed time from appearance can then exceed the elapsed time from birth. The source also allows appearance at birth. Neither chronology is determined by the age bound alone. -/
theorem an_appearance_of_the_star_before_birth_gives_a_longer_interval_to_the_visit_than_the_interval_from_birth_to_the_visit
    (appearance birth visit : Nat)
    (prior : appearance < birth)
    (later : birth ≤ visit) :
    visit - birth < visit - appearance := by omega

/-- III.36.6, s. c.. The counterauthority links Daniel 2 on divine disposition of times and the conclusion that the occasions of this disclosure are ordered fittingly. The conclusion depends on the theological premise of divine fitting arrangement. -/
theorem daniels_ascription_of_changing_times_to_god_and_the_wisdom_premise_ground_a_fitting_order_of_disclosure
    {E : Type}
    (disclosure : E)
    (hasDivineTiming ordered apt : E → Prop)
    (times : hasDivineTiming disclosure)
    (providence : ∀ e, hasDivineTiming e → ordered e)
    (wisdom : ∀ e, ordered e → apt e) :
    apt disclosure := wisdom _ (providence _ times)

end Aquinas.FamiliarSignsAndTheOrderOfFirstFruits
