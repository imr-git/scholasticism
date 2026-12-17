import Scholasticism.Lombard.MercyTribunalAndManifestationArguments
import Scholasticism.Aquinas.TheRightHandSharedGloryAndReceivedJudgment

namespace Aquinas.TheRuleTheVisibleJudgeAndTheTitlesOfOffice

/-- III.59.1, arg. 1. The objection invokes Romans 14 on authority over one’s own servant and the lordship common to the Trinity. A second person exercising jurisdiction as Lord defeats exclusivity of the Son’s agency. The inference does not settle a question of appropriation. -/
theorem the_common_lordship_of_the_three_excludes_sole_divine_agency_in_judgment
    {P : Type}
    (father son : P)
    (lord judges : P → Prop)
    (shared : lord father)
    (power : ∀ p, lord p → judges p)
    (difference : father ≠ son) :
    ¬ (∀ p, judges p → p = son) := fun only => difference (only _ (power _ shared))

/-- III.59.1, ad 1. The reply expressly concedes common divine agency and retains the special attribution to the Son. Lombard IV.48 c.2 distinguishes this common agency from the Son alone appearing under a visible human form. Applying that distinction leaves room for Aquinas’s further account of the Son as Wisdom. -/
theorem the_sons_special_judicial_title_is_consistent_with_judgment_exercised_by_the_trinity
    {P E : Type}
    (father son spirit : P)
    (judgment : E)
    (acts named : P → E → Prop)
    (visible : P → Prop)
    (distinct : father ≠ son)
    (common : acts father judgment ∧ acts son judgment)
    (third : acts spirit judgment)
    (title : named son judgment)
    (appearance : visible son)
    (unique : ∀ p, visible p → p = son) :
    (named son judgment ∧ ¬ (∀ p, acts p judgment → p = son)) ∧ acts spirit judgment := by
  have result := Lombard.the_common_divine_judgment_and_the_unique_visible_humanity_distinguish_who_acts_from_who_appears father son spirit judgment acts named visible distinct common third title appearance unique
  exact ⟨result.1,result.2.2⟩

/-- III.59.1, arg. 2. The objection follows Hilary’s appropriation of eternity to the Father and reads Daniel’s seated Ancient of Days accordingly. Assigning the whole judicial function to the seated figure alone requires excluding anyone who receives authority. -/
theorem the_ancient_of_days_would_be_the_only_judge_in_daniel_if_receiving_authority_were_excluded
    {P : Type}
    (ancient son : P)
    (judges : P → Prop)
    (exclusive : ∀ p, judges p → p = ancient)
    (persons : son ≠ ancient) :
    ¬ judges son := fun h => persons (exclusive _ h)

/-- III.59.1, ad 2. Aquinas reads the whole vision, including the Son of Man brought before the Ancient of Days and given power. The Father’s priority as source is compatible with judgment exercised through the Son, described by Augustine as art and wisdom. -/
theorem daniels_bestowal_of_authority_keeps_the_giver_distinct_from_the_wisdom_through_whom_he_judges
    {P : Type}
    (father son : P)
    (grants : P → P → Prop)
    (judges : P → Prop)
    (daniel : grants father son)
    (conferral : ∀ a b, grants a b → judges b)
    (persons : son ≠ father) :
    judges son ∧ ¬ (∀ p, judges p → p = father) := ⟨conferral _ _ daniel,fun all => persons (all _ (conferral _ _ daniel))⟩

/-- III.59.1, arg. 3. John 16 attributes conviction of the world to the Spirit. The objector infers a special judicial attribution by identifying the cause of reproof with the standard determining the judgment. -/
theorem reproof_would_fix_the_formal_source_of_judgment_if_every_reprover_were_that_source
    {P : Type}
    (spirit : P)
    (reproves suppliesRule : P → Prop)
    (john : reproves spirit)
    (identity : ∀ p, reproves p → suppliesRule p) :
    suppliesRule spirit := identity _ john

/-- III.59.1, ad 3. Augustine interprets the Spirit’s work in John 16 through the gift of charity to the disciples. Charity casts out fear, and their resulting freedom lets them speak a reproof. Aquinas distinguishes this interior affection from the formal rule of judgment. -/
theorem the_spirits_gift_can_explain_freedom_to_reprove_by_removing_fear_in_the_witnesses
    {P : Type}
    (disciple : P)
    (charity fearless freeToReprove : P → Prop)
    (gift : charity disciple)
    (expelsFear : ∀ p, charity p → fearless p)
    (freedom : ∀ p, fearless p → freeToReprove p) :
    fearless disciple ∧ freeToReprove disciple := ⟨expelsFear _ gift,freedom _ (expelsFear _ gift)⟩

/-- III.59.1, s. c.. Acts 10:42 names the one appointed to judge living and dead. Applying each part to its respective class gives jurisdiction over members of either group. -/
theorem the_judgment_of_living_and_dead_in_acts_names_an_office_received_by_christ
    {P : Type}
    (livingOne departed : P)
    (living dead judged : P → Prop)
    (actsLiving : ∀ p, living p → judged p)
    (actsDead : ∀ p, dead p → judged p)
    (first : living livingOne)
    (second : dead departed) :
    judged livingOne ∧ judged departed := ⟨actsLiving _ first,actsDead _ second⟩

/-- III.59.2, arg. 1. The Augustinian identification of the Son with first truth is used to restrict all judicial agency to that truth. The argument requires equating the judge with the uncreated rule in each exercise of judgment. -/
theorem if_only_the_rule_itself_could_judge_then_a_created_humanity_would_be_excluded
    {N : Type}
    (human : N)
    (firstTruth judges : N → Prop)
    (humanity : ¬ firstTruth human)
    (restriction : ∀ n, judges n → firstTruth n) :
    ¬ judges human := fun h => humanity (restriction _ h)

/-- III.59.2, ad 1. Thomas cites Paul on the spiritual person judging, then John on Christ’s plenitude of grace and truth. His inference runs through participation in truth as in a living law. It leaves distinct the created soul and the uncreated truth which measures it. -/
theorem the_one_who_receives_and_lives_by_a_rule_can_exercise_judgment_according_to_it
    {N : Type}
    (christSoul : N)
    (filled judges isRule : N → Prop)
    (john : filled christSoul)
    (livingLaw : ∀ n, filled n → judges n)
    (creature : ¬ isRule christSoul) :
    judges christSoul ∧ ¬ (∀ n, judges n → isRule n) := ⟨livingLaw _ john,fun all => creature (all _ (livingLaw _ john))⟩

/-- III.59.2, arg. 2. The reward of good acts is beatitude. Augustine reserves beatifying participation to God. The inference against the human judge adds that every judge must himself be the intrinsic source of the reward. -/
theorem divine_participation_as_the_only_source_of_beatitude_would_exclude_human_judgment_if_judging_meant_being_that_source
    {N : Type}
    (humanity : N)
    (source judges : N → Prop)
    (participation : ¬ source humanity)
    (restriction : ∀ n, judges n → source n) :
    ¬ judges humanity := fun h => participation (restriction _ h)

/-- III.59.2, ad 2. The reply reapplies the distinction of III.56.2 and appeals to Hebrews 2. God makes souls blessed through participation. The assumed humanity can lead them to that end as the head of those saved. -/
theorem leading_someone_to_beatitude_as_head_and_being_the_good_whose_participation_makes_them_blessed_are_distinct
    {N : Type}
    (god humanity : N)
    (beatifies leads : N → Prop)
    (source : beatifies god)
    (creature : ¬ beatifies humanity)
    (hebrews : leads humanity) :
    god ≠ humanity ∧ ¬ (∀ n, leads n → beatifies n) := Aquinas.TheTwoOrdersOfResurrectionAndTheirCause.the_good_in_which_a_soul_participates_and_the_instrument_through_which_it_is_quickened_have_different_roles god humanity beatifies leads source creature hebrews

/-- III.59.2, arg. 3. Jeremiah 17 reserves the search of hearts to God. The objection applies that exclusivity to every manner of knowing, and associates discerning those thoughts with jurisdiction over them. -/
theorem the_divine_prerogative_to_search_hearts_would_exclude_a_human_judge_if_every_knowledge_of_hidden_thoughts_were_underived
    {N : Type}
    (human : N)
    (judicial underivedSearch : N → Prop)
    (created : ¬ underivedSearch human)
    (restriction : ∀ n, judicial n → underivedSearch n) :
    ¬ judicial human := fun h => created (restriction _ h)

/-- III.59.2, ad 3. Aquinas distinguishes knowing hidden things by one’s own power from knowledge communicated by the divinity to Christ’s soul, then reads Romans 2 as naming Christ the mediator of judgment. The proposition depends on a premise of communication. -/
theorem knowledge_received_by_the_soul_of_christ_can_extend_to_hidden_thoughts_without_being_its_own_first_source
    {N : Type}
    (soul : N)
    (communicated knowsHearts underived : N → Prop)
    (union : communicated soul)
    (communication : ∀ n, communicated n → knowsHearts n)
    (creature : ¬ underived soul) :
    knowsHearts soul ∧ ¬ (∀ n, knowsHearts n → underived n) := ⟨communication _ union,fun all => creature (all _ (communication _ union))⟩

/-- III.59.2, s. c.. John 5:27 supplies the wording at issue. On Aquinas’s punctuation the clause naming the Son of Man qualifies the grant of judgment. The title here identifies Christ in the received grace of headship. It does not predicate jurisdiction of every human being. -/
theorem the_power_of_judgment_is_ascribed_to_the_son_of_man_on_the_causal_reading_of_john_five
    {P : Type}
    (christ : P)
    (sonOfMan grantedJudgment : P → Prop)
    (title : sonOfMan christ)
    (giving : grantedJudgment christ) :
    ∃ p, sonOfMan p ∧ grantedJudgment p := ⟨christ,title,giving⟩

/-- III.59.2, co.. The third reason in the determination runs from the need for good and wicked to see the judge to public appearance in the form of a servant. It uses the Augustinian distinction also treated in Lombard IV.48. The claim about a humanly visible judge does not entail a universal vision of the divinity. -/
theorem the_public_visibility_of_the_judge_in_human_form_does_not_grant_the_beatific_vision_to_all_the_judged
    {P : Type}
    (wicked : P)
    (seesHumanity seesDivinity rejoices : P → Prop)
    (public : ∀ p, seesHumanity p)
    (sorrow : ¬ rejoices wicked)
    (vision : ∀ p, seesDivinity p → rejoices p) :
    (∀ p, seesHumanity p) ∧ (∃ p, seesHumanity p ∧ ¬ seesDivinity p) := ⟨public,Lombard.the_judges_visible_humanity_need_not_confer_beatific_sight wicked seesHumanity seesDivinity rejoices (public _) sorrow vision⟩

/-- III.59.3, arg. 1. The objection combines the royal throne of judgment in Proverbs with the Davidic promise in Luke 1. It assumes that an office belonging to the king by birth can have no additional ground in merit. -/
theorem inheritance_of_judicial_power_by_royal_title_would_exclude_merit_only_if_the_title_were_exhaustive
    {P : Type}
    (christ : P)
    (royal meritsJudgment : P → Prop)
    (luke : royal christ)
    (exclusivity : ∀ p, royal p → ¬ meritsJudgment p) :
    ¬ meritsJudgment christ := exclusivity _ luke

/-- III.59.3, ad 1. Aquinas restricts the first argument to the judicial office due by union. Its premises fix that title but say nothing about an independent meritorious title. Two possible assignments of the latter can each leave the first in force. -/
theorem identifying_the_union_as_a_title_to_office_leaves_the_possibility_of_an_additional_ground_undecided
    {P : Type}
    (christ : P)
    (fromUnion : P → Prop)
    (union : fromUnion christ) :
    (∃ other : P → Prop, fromUnion christ ∧ other christ) ∧ (∃ other : P → Prop, fromUnion christ ∧ ¬ other christ) := ⟨⟨fun _ => True,union,True.intro⟩,⟨fun _ => False,union,id⟩⟩

/-- III.59.3, arg. 2. The objection traces headship to personal union and fullness of grace in John 1. It must add that no authority flowing from unmerited headship can also be due for an act. -/
theorem the_unmerited_grace_of_headship_excludes_an_extra_meritorious_title_only_if_every_title_has_the_same_ground
    {P : Type}
    (christ : P)
    (givenHeadship meritsAuthority : P → Prop)
    (gift : givenHeadship christ)
    (exclusivity : ∀ p, givenHeadship p → ¬ meritsAuthority p) :
    ¬ meritsAuthority christ := exclusivity _ gift

/-- III.59.3, ad 2. The second argument establishes the ground belonging to headship. Applying the determination’s rule for multiple grounds, that prior title is compatible with receiving the judicial office as an award under justice. -/
theorem the_grace_of_headship_supplies_a_title_while_the_award_for_merit_can_supply_another
    {P : Type}
    (christ : P)
    (fromHeadship merits awarded : P → Prop)
    (title : fromHeadship christ)
    (justice : merits christ)
    (rule : ∀ p, merits p → awarded p) :
    fromHeadship christ ∧ awarded christ := Aquinas.Tertia.justice_can_award_judicial_power_by_merit_in_addition_to_a_prior_title P christ fromHeadship merits awarded title justice rule

/-- III.59.3, arg. 3. Romans 11 distinguishes grace from merit. The objection applies that exclusion to judgment, requiring the judicial office to stand in the same honorary relation as the grace qualifying a spiritual person to judge. -/
theorem the_gratuitousness_of_habitual_grace_would_exclude_meriting_an_office_if_the_office_and_its_qualifying_grace_were_identical
    {G : Type}
    (grace office : G)
    (merited : G → Prop)
    (gratuitous : ¬ merited grace)
    (identification : office = grace) :
    ¬ merited office := fun h => gratuitous (identification ▸ h)

/-- III.59.3, ad 3. The reply grants that habitual grace perfects Christ’s soul and rejects the transfer of that grace’s unmerited character to every title for judgment. An unmerited principle can qualify someone for an act whose reward concerns another good. -/
theorem the_first_grace_perfecting_the_soul_and_an_office_awarded_for_its_act_can_have_different_meritorious_status
    {G : Type}
    (grace office : G)
    (merited : G → Prop)
    (prior : ¬ merited grace)
    (reward : merited office) :
    grace ≠ office ∧ ¬ (∀ g, ¬ merited g) := ⟨fun same => prior (same ▸ reward),fun all => all _ reward⟩

/-- III.59.3, s. c.. The reading of Job 36 pairs an earlier verdict treating the sufferer as wicked with future judicial authority. The sermon emphasizes continuity of the person, despite the change of role. -/
theorem the_innocent_person_previously_judged_is_identified_with_the_future_judge
    {P : Type}
    (sufferer : P)
    (wronglyJudged futureJudge : P → Prop)
    (job : wronglyJudged sufferer ∧ futureJudge sufferer) :
    ∃ p, wronglyJudged p ∧ futureJudge p := ⟨sufferer,job⟩

end Aquinas.TheRuleTheVisibleJudgeAndTheTitlesOfOffice
