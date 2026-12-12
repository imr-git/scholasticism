import Scholasticism.Aquinas.TertiaRising

namespace Aquinas.Tertia

/-- ST III.57.1. The location fitting the glorified body. -/
theorem a_glorified_body_is_assigned_a_place_fitting_its_condition
    (E F : Type)
    (christ : E)
    (heaven : F)
    (glorious : E → Prop)
    (fits : F → E → Prop)
    (appropriateEnd : E → F → Prop)
    (body : glorious christ)
    (heavenFits : fits heaven christ)
    (congruity : ∀ x p, glorious x → fits p x → appropriateEnd x p)
    : appropriateEnd christ heaven := congruity christ heaven body heavenFits

/-- ST III.57.2. The respect in which Christ ascends. -/
theorem the_nature_that_ascends_and_the_power_by_which_it_ascends_can_differ
    (E : Type)
    (humanity divinity : E)
    (undergoesLocalMotion sourceOfPower : E → Prop)
    (human : undergoesLocalMotion humanity)
    (divine : sourceOfPower divinity)
    (immutable : ¬ undergoesLocalMotion divinity)
    : undergoesLocalMotion humanity ∧ sourceOfPower divinity ∧ ¬ undergoesLocalMotion divinity := ⟨human, divine, immutable⟩

/-- ST III.57.3. The power by which Christ ascends. -/
theorem the_power_of_the_glorified_soul_provides_an_intrinsic_cause_of_bodily_ascent
    (E : Type)
    (body : E)
    (obedientToSoul soulWillsAscent canAscendByOwnPower : E → Prop)
    (glory : obedientToSoul body)
    (volition : soulWillsAscent body)
    (agility : ∀ x, obedientToSoul x → soulWillsAscent x → canAscendByOwnPower x)
    : canAscendByOwnPower body := agility body glory volition

/-- ST III.57.4. Above every other body. -/
theorem the_rank_of_christian_glory_enters_the_claim_of_heavenly_precedence
    (E : Type)
    (christ other : E)
    (exceedsInGlory aboveInPlace : E → E → Prop)
    (supremacy : exceedsInGlory christ other)
    (cosmicOrder : ∀ x y, exceedsInGlory x y → aboveInPlace x y)
    : aboveInPlace christ other := cosmicOrder christ other supremacy

/-- ST III.57.5. The ascent above spiritual beings. -/
theorem superiority_over_spiritual_creatures_belongs_to_the_personal_union
    (E : Type)
    (christ angel : E)
    (graceOfUnion : E → Prop)
    (exceedsCreatureInDignity : E → E → Prop)
    (creature : E → Prop)
    (union : graceOfUnion christ)
    (spirit : creature angel)
    (dignity : ∀ x y, graceOfUnion x → creature y → exceedsCreatureInDignity x y)
    : exceedsCreatureInDignity christ angel := dignity christ angel union spirit

/-- ST III.57.6. The ascension and the members’ hope. -/
theorem the_heads_entry_gives_the_members_a_reason_for_hope
    (E : Type)
    (head member : E)
    (entersGlory : E → Prop)
    (unitedTo hopesToFollow : E → E → Prop)
    (ascent : entersGlory head)
    (membership : unitedTo member head)
    (promise : ∀ x y, unitedTo x y → entersGlory y → hopesToFollow x y)
    : hopesToFollow member head := promise member head membership ascent

/-- ST III.58.1. The language of sitting at the right hand. -/
theorem sitting_can_name_stability_and_judicial_authority
    (E : Type)
    (christ : E)
    (stableInGlory judicialPower saidToSit : E → Prop)
    (rest : stableInGlory christ)
    (rule : judicialPower christ)
    (imagery : ∀ x, stableInGlory x → judicialPower x → saidToSit x)
    : saidToSit christ := imagery christ rest rule

/-- ST III.58.2. The right hand as predicated of the divine Son. -/
theorem an_order_of_origin_is_compatible_with_equality_of_divine_nature
    (E F : Type)
    (father son : E)
    (natureOf : E → F)
    (fromPerson : E → E → Prop)
    (generation : fromPerson son father)
    (consubstantial : natureOf son = natureOf father)
    : ∃ x y, fromPerson x y ∧ natureOf x = natureOf y := ⟨son, father, generation, consubstantial⟩

/-- ST III.58.3. The human nature and the one honor. -/
theorem honor_of_the_assumed_humanity_follows_the_identity_of_its_personal_bearer
    (E : Type)
    (word incarnate : E)
    (receivesDivineHonor : E → Prop)
    (identity : incarnate = word)
    (honor : receivesDivineHonor word)
    : receivesDivineHonor incarnate := identity.symm ▸ honor

/-- ST III.58.4. The exclusive sense of the right hand. -/
theorem a_unique_personal_prerogative_cannot_be_distributed_to_every_blessed_creature
    (E : Type)
    (christ other : E)
    (sitsAtRightHand : E → Prop)
    (unique : ∀ x, sitsAtRightHand x → x = christ)
    (otherPerson : other ≠ christ)
    : ¬ sitsAtRightHand other := fun h => otherPerson (unique other h)

/-- ST III.59.1. Three conditions for judgment. -/
theorem truth_justice_and_jurisdiction_jointly_qualify_a_judge
    (E : Type)
    (son : E)
    (knowsTruth just hasAuthority qualifiedToJudge : E → Prop)
    (wisdom : knowsTruth son)
    (rectitude : just son)
    (jurisdiction : hasAuthority son)
    (rule : ∀ x, knowsTruth x → just x → hasAuthority x → qualifiedToJudge x)
    : qualifiedToJudge son := rule son wisdom rectitude jurisdiction

/-- ST III.59.2. Humanity and the public visibility of the judge. -/
theorem a_visible_judge_can_be_seen_without_all_witnesses_seeing_the_divine_essence
    (E : Type)
    (witness : E)
    (seesHumanForm seesDivineEssence : E → Prop)
    (publicManifestation : seesHumanForm witness)
    (limitation : ¬ seesDivineEssence witness)
    : ¬ (∀ x, seesHumanForm x → seesDivineEssence x) := fun h => limitation (h witness publicManifestation)

/-- ST III.59.3. Several grounds for one judicial authority. -/
theorem justice_can_award_judicial_power_by_merit_in_addition_to_a_prior_title
    (E : Type)
    (christ : E)
    (entitledByUnion meritsOffice possessesOffice : E → Prop)
    (priorTitle : entitledByUnion christ)
    (merit : meritsOffice christ)
    (award : ∀ x, meritsOffice x → possessesOffice x)
    : entitledByUnion christ ∧ possessesOffice christ := ⟨priorTitle, award christ merit⟩

/-- ST III.59.4. The reach of Christ’s judgment. -/
theorem authority_over_a_human_end_includes_deeds_ordered_to_that_end
    (E F : Type)
    (christ : E)
    (deed : F)
    (hasAuthorityOverEnd : E → Prop)
    (relatesToHumanEnd : F → Prop)
    (judges : E → F → Prop)
    (grant : hasAuthorityOverEnd christ)
    (relation : relatesToHumanEnd deed)
    (scope : ∀ x d, hasAuthorityOverEnd x → relatesToHumanEnd d → judges x d)
    : judges christ deed := scope christ deed grant relation

/-- ST III.59.5. Why a last judgment follows a particular judgment. -/
theorem events_not_yet_complete_can_prevent_a_final_public_assessment_of_their_effects
    (E : Type)
    (deed : E)
    (effectsPending completeAssessment finalJudgmentOfEffects : E → Prop)
    (unfinished : effectsPending deed)
    (scope : ∀ x, effectsPending x → ¬ completeAssessment x)
    (judgmentRule : ∀ x, finalJudgmentOfEffects x → completeAssessment x)
    : ¬ finalJudgmentOfEffects deed := fun h => scope deed unfinished (judgmentRule deed h)

/-- ST III.59.6. Christ and angelic judgment. -/
theorem judgment_of_angelic_ministry_and_original_angelic_retribution_have_different_respects
    (E : Type)
    (christ : E)
    (judgesMinistryAsMan assignsOriginalRewardAsWord : E → Prop)
    (mediator : judgesMinistryAsMan christ)
    (eternalWord : assignsOriginalRewardAsWord christ)
    : ∃ x, judgesMinistryAsMan x ∧ assignsOriginalRewardAsWord x := ⟨christ, mediator, eternalWord⟩

end Aquinas.Tertia
