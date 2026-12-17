import Scholasticism.Aquinas.JoyParticipationAndRestDisputed
import Scholasticism.Aquinas.CharityAndPeace

namespace Aquinas.ConcordTranquilityAndCommonEndsDisputed

/-- II-II.29.1, arg. 1. Augustine describes human peace as ordered concord. The objector’s identification with concord follows only if every instance of concord already has the required order. -/
theorem identifying_peace_with_any_concord_drops_the_ordered_qualification_in_augustines_definition
    {S : Type}
    (peace concord ordered : S → Prop)
    (augustine : ∀ s, peace s ↔ concord s ∧ ordered s)
    (universalOrder : ∀ s, concord s → ordered s) :
    ∀ s, peace s ↔ concord s := fun s => ⟨fun h => ((augustine s).mp h).1, fun hc => (augustine s).mpr ⟨hc, universalOrder s hc⟩⟩

/-- II-II.29.1, arg. 2. The objection reads Dionysius on peace making unity and consent as a sufficient and necessary definition, then identifies concord by the same account. -/
theorem two_reversible_definitions_by_union_of_wills_would_make_peace_and_concord_coextensive
    {S : Type}
    (peace concord unifiedWills : S → Prop)
    (dionysianReading : ∀ s, peace s ↔ unifiedWills s)
    (definitionConcord : ∀ s, concord s ↔ unifiedWills s) :
    ∀ s, peace s ↔ concord s := fun s => (dionysianReading s).trans (definitionConcord s).symm

/-- II-II.29.1, arg. 3. The objection adduces First Corinthians 14 on dissension and peace. The proof spells out the completeness assumption needed for the inference. -/
theorem a_common_opposite_identifies_peace_and_concord_only_if_it_is_the_same_exhaustive_opposite
    {S : Type}
    (dissension peace concord : S → Prop)
    (first : ∀ s, peace s ↔ ¬ dissension s)
    (second : ∀ s, concord s ↔ ¬ dissension s) :
    ∀ s, peace s ↔ concord s := fun s => (first s).trans (second s).symm

/-- II-II.29.1, s. c.. The opposing argument combines the possibility of a shared wicked aim with Isaiah 48 on the absence of peace among the wicked. -/
theorem agreement_in_wrongdoing_supplies_the_counterexample_on_the_reading_from_isaiah
    {S : Type}
    (concord wicked truePeace : S → Prop)
    (agreement : S)
    (sharedAim : concord agreement)
    (object : wicked agreement)
    (isaiah : ∀ s, wicked s → ¬ truePeace s) :
    ¬ (∀ s, concord s → truePeace s) := fun h => isaiah agreement object (h agreement sharedAim)

/-- II-II.29.1, ad 1. Aquinas considers a person who agrees through fear of an imminent evil. The coerced agreement fails the internal condition of tranquility. -/
theorem outward_agreement_extracted_by_fear_can_leave_the_participants_desires_in_conflict
    {G : Type}
    (concord : Prop)
    (desires : G → Prop)
    (compatible : G → G → Prop)
    (safety preferredCourse : G)
    (agreement : concord)
    (avoidEvil : desires safety)
    (ownChoice : desires preferredCourse)
    (constraint : ¬ compatible safety preferredCourse) :
    concord ∧ ¬ Aquinas.CharityAndPeace.Peace concord desires compatible := Aquinas.CharityAndPeace.outward_concord_can_coexist_with_inward_conflict concord desires compatible safety preferredCourse agreement avoidEvil ownChoice constraint

/-- II-II.29.1, ad 2. The reply distinguishes sharing another person’s choice from having all one’s own appetitive movements agree. -/
theorem complete_consent_requires_internal_compatibility_as_well_as_assent_with_another_person
    {G : Type}
    (concord : Prop)
    (wants : G → Prop)
    (compatible : G → G → Prop)
    (one other : G)
    (peace : Aquinas.CharityAndPeace.Peace concord wants compatible)
    (first : wants one)
    (second : wants other) :
    concord ∧ compatible one other := ⟨peace.1, peace.2 one other first second⟩

/-- II-II.29.1, ad 3. Inner conflict and disagreement between persons each oppose peace. Only interpersonal conflict excludes concord by its proper definition. -/
theorem the_two_senses_of_dissension_have_different_implications_for_concord_and_peace
    {S : Type}
    (inwardConflict outwardAgreement peaceful : S → Prop)
    (divided : S)
    (inner : inwardConflict divided)
    (external : outwardAgreement divided)
    (peaceRule : ∀ s, inwardConflict s → ¬ peaceful s) :
    outwardAgreement divided ∧ ¬ peaceful divided := ⟨external, peaceRule divided inner⟩

/-- II-II.29.2, arg. 1. The objection construes Dionysian consent as an act of knowledge, then tests the claim that even non-cognitive beings seek peace. -/
theorem the_objection_from_lack_of_cognition_requires_conscious_consent_in_every_desire_for_peace
    {B : Type}
    (cognizes consents seeksPeace : B → Prop)
    (being : B)
    (noCognition : ¬ cognizes being)
    (consentNeedsKnowledge : ∀ b, consents b → cognizes b)
    (restriction : ∀ b, seeksPeace b → consents b) :
    ¬ seeksPeace being := fun h => noCognition (consentNeedsKnowledge being (restriction being h))

/-- II-II.29.2, arg. 2. The objector cites people who seek contention and treats this as an appetite necessarily incompatible with every sense of peace. -/
theorem the_objection_from_conflict_assumes_the_opposed_ends_are_desired_in_the_same_respect
    {P : Type}
    (seeksContention seeksPeace : P → Prop)
    (person : P)
    (reportedCase : seeksContention person)
    (incompatibility : ∀ p, seeksContention p → ¬ seeksPeace p) :
    ¬ (∀ p, seeksPeace p) := fun h => incompatibility person reportedCase (h person)

/-- II-II.29.2, arg. 3. Matthew 10 supplies the occasion for the objection. The proof separates a purportedly bad state called peace from what is desirable as a good. -/
theorem a_bad_seeming_peace_counterexamples_unqualified_desirability_of_everything_named_peace
    {S : Type}
    (calledPeace good desirable : S → Prop)
    (state : S)
    (name : calledPeace state)
    (bad : ¬ good state)
    (appetite : ∀ s, desirable s → good s) :
    ¬ (∀ s, calledPeace s → desirable s) := fun h => bad (appetite state (h state name))

/-- II-II.29.2, arg. 4. The objection invokes Mark 9 as a practical command now and draws the contrast with what becomes available solely in the final state. -/
theorem peace_possible_in_this_life_is_not_reached_only_at_the_final_end
    {S : Type}
    (attainableNow ultimateOnly peace : S → Prop)
    (concord : S)
    (mark : peace concord ∧ attainableNow concord)
    (temporalOrder : ∀ s, attainableNow s → ¬ ultimateOnly s) :
    ∃ s, peace s ∧ ¬ ultimateOnly s := ⟨concord, mark.1, temporalOrder concord mark.2⟩

/-- II-II.29.2, s. c.. The opposing authorities state the scope of the thesis about appetite. The argument specializes that premise to a desirer independently given. -/
theorem the_universal_peace_claim_attributed_to_augustine_and_dionysius_includes_any_particular_seeker
    {P : Type}
    (hasAppetite seeksPeace : P → Prop)
    (being : P)
    (appetite : hasAppetite being)
    (authorities : ∀ p, hasAppetite p → seeksPeace p) :
    ∃ p, hasAppetite p ∧ seeksPeace p := ⟨being, appetite, authorities being appetite⟩

/-- II-II.29.2, ad 1. Aquinas distinguishes consent, proper to a cognitive appetite, from the connaturality applicable to a natural inclination. -/
theorem dionysiuss_connaturality_allows_a_natural_inclination_without_an_exercise_of_consent
    {B : Type}
    (naturalHarmony consents seeksInNaturalMode : B → Prop)
    (being : B)
    (inclination : naturalHarmony being)
    (nonCognitive : ¬ consents being)
    (connaturality : ∀ b, naturalHarmony b → seeksInNaturalMode b) :
    ∃ b, seeksInNaturalMode b ∧ ¬ consents b := ⟨being, connaturality being inclination, nonCognitive⟩

/-- II-II.29.2, ad 2. Aquinas distinguishes two proposed agreements when interpreting the seemingly contrary desires. The proof concerns the aims imputed in the text. -/
theorem opposition_to_a_present_settlement_can_be_explained_by_desire_for_a_different_agreement
    {P S : Type}
    (rejects wantsAsEnd : P → S → Prop)
    (person : P)
    (present hoped : S)
    (opposition : rejects person present)
    (endOfAgent : wantsAsEnd person hoped)
    (incompatible : ∀ p s, rejects p s → ¬ wantsAsEnd p s) :
    present ≠ hoped ∧ wantsAsEnd person hoped := ⟨fun e => incompatible person hoped (e ▸ opposition) endOfAgent, endOfAgent⟩

/-- II-II.29.2, ad 3. Aquinas reads Wisdom 14 about things mistaken for peace as distinguishing an apparent good that quiets one desire from a good that truly settles the appetite. -/
theorem the_appearance_of_repose_can_leave_a_defect_in_the_good_sought
    {S : Type}
    (appearsRestful hasDefect truePeace : S → Prop)
    (state : S)
    (appearance : appearsRestful state)
    (remainingEvil : hasDefect state)
    (requirement : ∀ s, truePeace s → ¬ hasDefect s) :
    ∃ s, appearsRestful s ∧ ¬ truePeace s := ⟨state, appearance, fun h => requirement state h remainingEvil⟩

/-- II-II.29.2, ad 4. Aquinas distinguishes imperfect true peace possible here from a final peace in which all appetites rest. The Psalm’s final peace concerns the latter. -/
theorem the_principal_desire_can_rest_in_god_while_another_disturbance_excludes_perfect_peace
    {S : Type}
    (mainDesireAtRest disturbed perfectPeace : S → Prop)
    (present : S)
    (order : mainDesireAtRest present)
    (residual : disturbed present)
    (finality : ∀ s, perfectPeace s → ¬ disturbed s) :
    mainDesireAtRest present ∧ ¬ perfectPeace present := ⟨order, fun h => finality present h residual⟩

/-- II-II.29.3, arg. 1. The objection cites an instance of peace among pagans and assumes that what is observed carries the same sense as the peace proper to charity. -/
theorem the_objection_from_peace_without_grace_requires_the_observed_peace_to_have_the_full_theological_sense
    {P : Type}
    (observedPeace charity grace : P → Prop)
    (person : P)
    (observation : observedPeace person)
    (lack : ¬ grace person)
    (requirement : ∀ p, charity p → grace p) :
    ∃ p, observedPeace p ∧ ¬ charity p := ⟨person, observation, fun h => lack (requirement person h)⟩

/-- II-II.29.3, arg. 2. The objection cites Jerome and Augustine as well as Paul and Barnabas in Acts 15. The inference concerns disagreement in particular opinions. -/
theorem examples_of_charitable_persons_disagreeing_challenge_a_universal_prohibition_of_every_difference_of_opinion
    {P : Type}
    (charitable : P → Prop)
    (differsInOpinion : P → P → Prop)
    (one other : P)
    (persons : charitable one ∧ charitable other)
    (episode : differsInOpinion one other) :
    ¬ (∀ a b, charitable a → charitable b → ¬ differsInOpinion a b) := fun h => h one other persons.1 persons.2 episode

/-- II-II.29.3, arg. 3. The objection treats Isaiah 32 naming peace the work of justice as an exclusive attribution of the same proper effect. -/
theorem isaiahs_attribution_to_justice_excludes_charity_only_when_every_causal_role_is_exclusive
    {V A : Type}
    (source : V → A → Prop)
    (justice charity : V)
    (peace : A)
    (isaiah : source justice peace)
    (distinction : justice ≠ charity)
    (uniqueness : ∀ v w a, source v a → source w a → v = w) :
    ¬ source charity peace := fun h => distinction (uniqueness justice charity peace isaiah h)

/-- II-II.29.3, s. c.. The Psalm’s assurance about those who love the law provides the opposing authority’s connection between love and peace. -/
theorem the_psalmist_associates_love_of_the_law_with_the_possession_of_peace
    {P : Type}
    (lovesLaw enjoysPeace : P → Prop)
    (lover : P)
    (love : lovesLaw lover)
    (psalm : ∀ p, lovesLaw p → enjoysPeace p) :
    ∃ p, lovesLaw p ∧ enjoysPeace p := ⟨lover, love, psalm lover love⟩

/-- II-II.29.3, ad 1. The reply takes loss of grace through sin as aversion from the due end. Its description of true peace requires the appetite to adhere to the true end. -/
theorem apparent_peace_is_compatible_with_a_misplaced_final_end_on_aquinass_account
    {P : Type}
    (appearsAtPeace misplacedEnd attachedToTrueEnd trulyAtPeace : P → Prop)
    (person : P)
    (observation : appearsAtPeace person)
    (misdirection : misplacedEnd person)
    (aversion : ∀ p, misplacedEnd p → ¬ attachedToTrueEnd p)
    (order : ∀ p, trulyAtPeace p → attachedToTrueEnd p) :
    appearsAtPeace person ∧ ¬ trulyAtPeace person := ⟨observation, fun h => aversion person misdirection (order person h)⟩

/-- II-II.29.3, ad 2. The reply distinguishes shared principal goods from differing opinions about whether a proposed measure serves them. Aquinas allows such disagreement in the peace of this life. -/
theorem agreement_on_a_shared_end_does_not_require_identifying_each_persons_judgment_about_a_means
    {P G : Type}
    (wills regardsAsServing : P → G → Prop)
    (one other : P)
    (endGood measure : G)
    (commonEnd : wills one endGood ∧ wills other endGood)
    (oneView : regardsAsServing one measure)
    (otherView : ¬ regardsAsServing other measure) :
    (∃ g, wills one g ∧ wills other g) ∧ ¬ (∀ m, regardsAsServing one m ↔ regardsAsServing other m) := ⟨⟨endGood, commonEnd⟩, fun allViews => otherView ((allViews measure).mp oneView)⟩

/-- II-II.29.3, ad 3. Aquinas distinguishes justice’s indirect contribution in removing an impediment from charity’s direct union of appetites and so interprets Isaiah 32. -/
theorem removal_of_an_obstacle_and_positive_union_can_contribute_to_one_peace
    {V A : Type}
    (removesObstacle unifies contributes : V → A → Prop)
    (justice charity : V)
    (peace : A)
    (justiceRole : removesObstacle justice peace)
    (charityRole : unifies charity peace)
    (indirectRule : ∀ v a, removesObstacle v a → contributes v a)
    (directRule : ∀ v a, unifies v a → contributes v a) :
    contributes justice peace ∧ contributes charity peace := ⟨indirectRule justice peace justiceRole, directRule charity peace charityRole⟩

/-- II-II.29.4, arg. 1. The objection invokes the command in Mark 9. The result reuses the preceding question’s analysis of the valid step from a command to an act of some virtue. -/
theorem a_command_in_mark_requires_an_act_of_virtue_and_leaves_open_which_habit_it_proceeds_from
    {A H : Type}
    (commanded : A → Prop)
    (actOf : A → H → Prop)
    (peace : A)
    (mark : commanded peace)
    (law : ∀ a, commanded a → ∃ h, actOf a h) :
    ∃ h, actOf peace h := Aquinas.JoyParticipationAndRestDisputed.the_command_to_rejoice_yields_an_act_of_virtue_before_it_yields_any_distinct_habit commanded actOf peace mark law

/-- II-II.29.4, arg. 2. The Beatitude on peacemakers gives the premise about merit. The inference to some virtue still permits charity to be that virtue. -/
theorem the_merit_of_peacemaking_in_matthew_provides_an_act_traceable_to_a_virtue
    {A H : Type}
    (merits : A → Prop)
    (comesFrom : A → H → Prop)
    (peacemaking : A)
    (matthew : merits peacemaking)
    (source : ∀ a, merits a → ∃ h, comesFrom a h) :
    ∃ h, comesFrom peacemaking h := source peacemaking matthew

/-- II-II.29.4, arg. 3. The objection names dissensions among vices and assumes the opposite of this vice must name its own distinct virtue. -/
theorem the_dissensions_in_galatians_support_a_distinct_virtue_only_with_a_one_to_one_opposition_rule
    {A : Type}
    (vice namesVirtue : A → Prop)
    (opposed : A → A → Prop)
    (dissension peace : A)
    (galatians : vice dissension)
    (opposition : opposed dissension peace)
    (pairwise : ∀ v a, vice v → opposed v a → namesVirtue a) :
    namesVirtue peace := pairwise dissension peace galatians opposition

/-- II-II.29.4, s. c.. The opposing authority cites Augustine on peace as an end, under the distinction between being a way and being the end reached. -/
theorem peace_considered_as_the_final_end_differs_from_virtue_considered_as_the_way_to_it
    {A : Type}
    (endInThisRespect virtueAsWay : A → Prop)
    (peace : A)
    (augustine : endInThisRespect peace)
    (distinction : ∀ a, virtueAsWay a → ¬ endInThisRespect a) :
    ¬ virtueAsWay peace := fun h => distinction peace h augustine

/-- II-II.29.4, ad 1. The reply relates peace to a precept as an act, to the Beatitudes as perfect virtue’s act, and to the fruits as a sweet spiritual good. The theorem records its first and third classifications. -/
theorem an_act_of_charity_can_be_both_commanded_and_counted_among_the_fruits
    {A : Type}
    (actOfCharity sweetSpiritualGood withinPrecept fruit : A → Prop)
    (peace : A)
    (habit : actOfCharity peace)
    (fruition : sweetSpiritualGood peace)
    (precept : ∀ a, actOfCharity a → withinPrecept a)
    (fruits : ∀ a, sweetSpiritualGood a → fruit a) :
    withinPrecept peace ∧ fruit peace := ⟨precept peace habit, fruits peace fruition⟩

/-- II-II.29.4, ad 2. Aquinas answers the objection by reference to the preceding reply. Taking charity as the operative habit supplies the witness demanded by the merit argument. -/
theorem the_reference_to_the_previous_reply_locates_the_merit_of_peacemaking_in_its_proceeding_from_charity
    {A H : Type}
    (actOf : A → H → Prop)
    (meritorious : A → Prop)
    (peacemaking : A)
    (charity : H)
    (fromCharity : actOf peacemaking charity)
    (merit : ∀ a, actOf a charity → meritorious a) :
    meritorious peacemaking ∧ ∃ h, actOf peacemaking h := ⟨merit peacemaking fromCharity, charity, fromCharity⟩

/-- II-II.29.4, ad 3. Aquinas assigns hatred, envy or sloth, and dissension to the several acts of charity they oppose. The model records two distinct contraries for acts of one habit. -/
theorem different_opposed_faults_can_correspond_to_distinct_acts_of_one_virtue
    {H A V : Type}
    (produces : H → A → Prop)
    (opposes : V → A → Prop)
    (charity : H)
    (love peace : A)
    (hatred dissension : V)
    (acts : produces charity love ∧ produces charity peace)
    (contraries : opposes hatred love ∧ opposes dissension peace)
    (distinct : hatred ≠ dissension) :
    ∃ a b v w, produces charity a ∧ produces charity b ∧ opposes v a ∧ opposes w b ∧ v ≠ w := ⟨love, peace, hatred, dissension, acts.1, acts.2, contraries.1, contraries.2, distinct⟩

end Aquinas.ConcordTranquilityAndCommonEndsDisputed
