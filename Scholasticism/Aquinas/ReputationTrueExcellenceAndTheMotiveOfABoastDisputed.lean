import Scholasticism.Aquinas.TheObjectOfPretenseAndItsFurtherEndsDisputed
import Scholasticism.Aquinas.BoastingAndExcess

namespace Aquinas.ReputationTrueExcellenceAndTheMotiveOfABoastDisputed

/-- II-II.112.1, arg. 1. The objection cites Ahasuerus in Esther 1. A display of genuine wealth can still be called ostentatious, so the ordinary use of that word reaches beyond a false report of what one possesses. -/
theorem the_display_in_esther_challenges_a_definition_that_treats_every_show_of_excellence_as_a_false_claim
    {A : Type}
    (isCalledBoasting falseReport : A → Prop)
    (display : A)
    (description : isCalledBoasting display)
    (wealthPossessed : ¬ falseReport display) :
    ¬ (∀ a, isCalledBoasting a → falseReport a) := fun h => wealthPossessed (h display description)

/-- II-II.112.1, arg. 2. Gregory’s account of pride and vainglory and Jeremiah’s description of Moab are cited. To exclude an opposition to truth requires the proposed identity between origin and formal opposition. -/
theorem the_argument_from_gregory_treats_the_vice_from_which_boasting_arises_as_its_sole_formal_opposition
    {A V : Type}
    (opposedTo causeOpposedTo : A → V)
    (act : A)
    (humility truth : V)
    (origin : causeOpposedTo act = humility)
    (exclusive : opposedTo act = causeOpposedTo act)
    (distinct : humility ≠ truth) :
    opposedTo act ≠ truth := fun h => distinct (origin.symm.trans (exclusive.symm.trans h))

/-- II-II.112.1, arg. 3. The objection cites Wisdom 5 on boasting in riches. It would transfer the classification of the object occasioning the boast to the act itself. -/
theorem wealth_as_an_occasion_is_insufficient_to_classify_the_boast_under_avarice_without_a_transfer_rule
    {A : Type}
    (occasionedByWealth belongsToAvarice : A → Prop)
    (boast : A)
    (wealth : occasionedByWealth boast)
    (transfer : ∀ a, occasionedByWealth a → belongsToAvarice a) :
    belongsToAvarice boast := transfer boast wealth

/-- II-II.112.1, s. c.. The contrary cites Ethics 2 and 4 for the classification by excess. The selected inference presupposes the proper sense of a boast as an inflated self-assertion. -/
theorem aristotles_opposition_to_truth_uses_excess_in_the_assertion_about_oneself
    {A : Type}
    (exceedsReality opposesTruth : A → Prop)
    (boast : A)
    (strictSense : exceedsReality boast)
    (ethics : ∀ a, exceedsReality a → opposesTruth a) :
    opposesTruth boast := ethics boast strictSense

/-- II-II.112.1, ad 1. The two comparisons use different standards. -/
theorem exceeding_reputation_does_not_entail_exceeding_the_excellence_actually_possessed :
    ¬ (∀ reputation claim actual : Nat, reputation < claim → claim = actual → actual < claim) := by
  obtain ⟨reputation, claim, actual, elevated, accurate, bounded⟩ :=
    Aquinas.BoastingAndExcess.a_claim_above_reputation_can_still_be_accurate
  exact fun h => bounded (h reputation claim actual elevated accurate)

/-- II-II.112.1, ad 2. The reply distinguishes inward pride as a frequent moving cause and vainglory as a possible end from the character of the act itself. The example of habitual vanity prevents treating the usual inward cause as necessary. -/
theorem a_habitual_boast_can_occur_without_pride_while_its_assertion_still_exceeds_the_truth
    {A : Type}
    (exceedsReality prideMoves : A → Prop)
    (habitual : A)
    (excess : exceedsReality habitual)
    (otherMotive : ¬ prideMoves habitual) :
    ¬ (∀ a, exceedsReality a → prideMoves a) := fun h => otherMotive (h habitual excess)

/-- II-II.112.1, ad 3. Aquinas distinguishes the occasion supplied by possessions from the further end of acquiring gain. The model allows these roles to vary independently between the two cases he describes. -/
theorem wealth_already_held_and_wealth_sought_play_different_causal_roles_in_boasting
    {A : Type}
    (richesOccasion seeksGain : A → Prop)
    (proud gainSeeking : A)
    (occasion : richesOccasion proud)
    (independent : ¬ seeksGain proud)
    (endOfOther : seeksGain gainSeeking) :
    (∃ a, richesOccasion a ∧ ¬ seeksGain a) ∧ (∃ a, seeksGain a) := ⟨⟨proud,occasion,independent⟩,⟨gainSeeking,endOfOther⟩⟩

/-- II-II.112.2, arg. 1. The objection joins Proverbs 28 on boasting and quarrels to Proverbs 6 on sowing discord. To infer gravity for every boast it needs these passages to refer to the same intentional connection. -/
theorem the_guilt_of_intentionally_sowing_discord_transfers_to_all_boasts_only_if_they_share_that_intention
    {A : Type}
    (boasts intendsDiscord grave : A → Prop)
    (scope : ∀ a, boasts a → intendsDiscord a)
    (moralAssessment : ∀ a, intendsDiscord a → grave a) :
    ∀ a, boasts a → grave a := fun a h => moralAssessment a (scope a h)

/-- II-II.112.2, arg. 2. The objection cites the Gloss on Sirach 6. The universal conclusion depends on reading the prohibition as applying to every instance in the sense that establishes mortal gravity. -/
theorem the_prohibition_in_the_gloss_yields_a_universal_gravity_only_under_an_unrestricted_reading
    {A : Type}
    (boast fallsUnderProhibition grave : A → Prop)
    (broadReading : ∀ a, boast a → fallsUnderProhibition a)
    (measure : ∀ a, fallsUnderProhibition a → grave a) :
    ∀ a, boast a → grave a := fun a h => measure a (broadReading a h)

/-- II-II.112.2, arg. 3. The objector appeals to Aristotle’s different possible ends of a boast and eliminates two branches of a threefold division. Aquinas disputes these eliminations for some cases. -/
theorem eliminating_jocose_and_helpful_lies_yields_injurious_boasting_only_given_both_exclusions
    {A : Type}
    (injurious jocose helpful : A → Prop)
    (boast : A)
    (division : injurious boast ∨ jocose boast ∨ helpful boast)
    (noPlay : ¬ jocose boast)
    (noHelp : ¬ helpful boast) :
    injurious boast := division.elim id (fun rest => rest.elim (fun h => False.elim (noPlay h)) (fun h => False.elim (noHelp h)))

/-- II-II.112.2, s. c.. The contrary appeals to Gregory on pleasure in received praise. Its inference from a venial motive needs a case without an independently grave object, end or consequence. -/
theorem gregorys_venial_pleasure_in_praise_provides_a_countercase_if_the_boast_has_no_further_ground_of_gravity
    {A : Type}
    (boast mortal graveMotive otherGraveGround : A → Prop)
    (caseAct : A)
    (instanceOfBoasting : boast caseAct)
    (venialPraise : ¬ graveMotive caseAct)
    (qualified : ¬ otherGraveGround caseAct)
    (grounds : ∀ a, mortal a → graveMotive a ∨ otherGraveGround a) :
    ¬ (∀ a, boast a → mortal a) := fun h => (grounds caseAct (h caseAct instanceOfBoasting)).elim venialPraise qualified

/-- II-II.112.2, ad 1. Aquinas distinguishes the intention of causing quarrels from an incidental outcome. A case where quarrels follow without having been intended defeats the inference from outcome to intention. -/
theorem quarrels_may_follow_a_boast_accidentally_although_they_are_not_the_end_intended
    {A : Type}
    (causesQuarrels intendsQuarrels : A → Prop)
    (boast : A)
    (connection : causesQuarrels boast)
    (accidental : ¬ intendsQuarrels boast) :
    ¬ (∀ a, causesQuarrels a → intendsQuarrels a) := fun h => accidental (h boast connection)

/-- II-II.112.2, ad 2. The reply restricts the Gloss to boasting with the specific prohibited source. This application is conditional on the kind of pride from which the act proceeds. -/
theorem the_gloss_applies_to_boasting_proceeding_from_pride_already_judged_grave
    {A : Type}
    (fromGravePride underGloss graveByCause : A → Prop)
    (boast : A)
    (cause : fromGravePride boast)
    (interpretation : ∀ a, fromGravePride a → underGloss a)
    (assessment : ∀ a, underGloss a → graveByCause a) :
    graveByCause boast := assessment boast (interpretation boast cause)

/-- II-II.112.2, ad 3. Aquinas compares mere delight in boasting to the jocose case and harmless advantage to the helpful case. The qualification matters whenever the boast is contrary to the love of God or neighbor through itself or its cause. -/
theorem boasting_for_pleasure_or_advantage_requires_a_further_ground_to_be_classed_as_injurious
    {A : Type}
    (seeksAdvantage harmsNeighbor disparagesGod injurious : A → Prop)
    (boast : A)
    (benefit : seeksAdvantage boast)
    (noHarm : ¬ harmsNeighbor boast)
    (noDisparagement : ¬ disparagesGod boast)
    (requiresOpposition : ∀ a, injurious a → harmsNeighbor a ∨ disparagesGod a) :
    seeksAdvantage boast ∧ ¬ injurious boast := ⟨benefit,fun h => (requiresOpposition boast h).elim noHarm noDisparagement⟩

end Aquinas.ReputationTrueExcellenceAndTheMotiveOfABoastDisputed
