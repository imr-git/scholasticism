import Scholasticism.Aquinas.FriendshipAndParticipationDisputed
import Scholasticism.Aquinas.CharityAndTheWillsOwnAct
import Scholasticism.Aquinas.ThePowerThatDoesNotSeparateAndTheVirtueOfCharity

namespace Aquinas.CharityAsFormDisputed

/-- II-II.23.5, arg. 1. The objection distinguishes God and neighbor and treats each material object as specifying a different habit of charity. -/
theorem the_objection_from_god_and_neighbor_requires_equal_specifying_status_for_both_recipients
    {G K : Type}
    (kindOfLove : G → K)
    (god neighbor : G)
    (differentRecipients : god ≠ neighbor)
    (materialClassification : ∀ x y, kindOfLove x = kindOfLove y → x = y) :
    kindOfLove god ≠ kindOfLove neighbor := fun h => differentRecipients (materialClassification god neighbor h)

/-- II-II.23.5, arg. 2. Every benefit gives a reason to love God. The objection treats these reasons as independently specifying kinds. -/
theorem many_benefits_would_multiply_the_kind_of_love_only_if_every_inducing_reason_were_its_formal_object
    {R K : Type}
    (kind : R → K)
    (firstBenefit secondBenefit : R)
    (different : firstBenefit ≠ secondBenefit)
    (independentlySpecific : ∀ x y, kind x = kind y → x = y) :
    kind firstBenefit ≠ kind secondBenefit := fun h => different (independentlySpecific firstBenefit secondBenefit h)

/-- II-II.23.5, arg. 3. The objection transfers the many species of human friendship distinguished in Ethics VIII into the particular domain of charity. -/
theorem the_aristotelian_comparison_needs_distinct_kinds_of_friendship_to_remain_distinct_as_charity
    {R K : Type}
    (humanKind charitableKind : R → K)
    (first second : R)
    (aristotle : humanKind first ≠ humanKind second)
    (transfer : ∀ x y, charitableKind x = charitableKind y → humanKind x = humanKind y) :
    charitableKind first ≠ charitableKind second := fun h => aristotle (transfer first second h)

/-- II-II.23.5, s. c.. The sed contra cites Ephesians 4 and compares one divine truth specifying faith with one divine goodness specifying charity. -/
theorem the_analogy_with_one_faith_derives_unity_from_one_formal_object
    {A G K : Type}
    (ground : A → G)
    (kind : A → K)
    (first second : A)
    (divineGoodness : G)
    (firstGround : ground first = divineGoodness)
    (secondGround : ground second = divineGoodness)
    (specification : ∀ x y, ground x = ground y → kind x = kind y) :
    kind first = kind second := specification first second (firstGround.trans secondGround.symm)

/-- II-II.23.5, ad 1. The reply denies that God and neighbor are objects on the same level and explains the second relation through the first. -/
theorem loving_a_neighbor_for_gods_sake_can_share_a_principal_ground_with_love_directed_to_god
    {A G : Type}
    (recipient ground : A → G)
    (divineLove neighborLove : A)
    (god neighbor : G)
    (firstRecipient : recipient divineLove = god)
    (secondRecipient : recipient neighborLove = neighbor)
    (difference : god ≠ neighbor)
    (principal : ground divineLove = god)
    (secondary : ground neighborLove = god) :
    recipient divineLove ≠ recipient neighborLove ∧ ground divineLove = ground neighborLove := ⟨fun e => difference (firstRecipient.symm.trans (e.trans secondRecipient)), principal.trans secondary.symm⟩

/-- II-II.23.5, ad 2. The Psalm names God’s goodness. Different benefits can provide derivative reasons to love without replacing that principal reason. -/
theorem different_benefits_can_induce_love_under_one_principal_reason
    {R G : Type}
    (refersTo : R → G)
    (first second : R)
    (goodness : G)
    (benefitsDiffer : first ≠ second)
    (firstReason : refersTo first = goodness)
    (secondReason : refersTo second = goodness) :
    ¬ (∀ x y, refersTo x = refersTo y → x = y) := fun h => benefitsDiffer (h first second (firstReason.trans secondReason.symm))

/-- II-II.23.5, ad 3. Aquinas returns to the two criteria for differentiating friendship and observes their unity within charity. -/
theorem the_common_end_and_fellowship_test_limits_the_human_friendship_analogy
    {F E C K : Type}
    (ultimate : F → E)
    (fellowship : F → C)
    (kind : F → K)
    (first second : F)
    (oneEnd : ultimate first = ultimate second)
    (oneFellowship : fellowship first = fellowship second)
    (criteria : ∀ x y, ultimate x = ultimate y → fellowship x = fellowship y → kind x = kind y) :
    kind first = kind second := Aquinas.CharityAsFriendship.a_common_end_and_fellowship_leave_one_species_of_charity ultimate fellowship kind first second oneEnd oneFellowship criteria

/-- II-II.23.6, arg. 1. The objection reasons from the intellect’s direction of will to a superiority of faith in intellect over charity in will. -/
theorem the_ranking_by_faculty_requires_the_order_of_faculties_to_transfer_to_every_act_of_their_virtues
    {V P : Type}
    (facultyOf : V → P)
    (higherPower : P → P → Prop)
    (higherVirtue : V → V → Prop)
    (faith charity : V)
    (intellect will : P)
    (ranking : higherPower intellect will)
    (faithSubject : facultyOf faith = intellect)
    (charitySubject : facultyOf charity = will)
    (transfer : ∀ v w, higherPower (facultyOf v) (facultyOf w) → higherVirtue v w) :
    higherVirtue faith charity := transfer faith charity (faithSubject ▸ charitySubject ▸ ranking)

/-- II-II.23.6, arg. 2. Galatians 5 says that faith works through love. The objection uses the analogy of master and servant to rank the supposed instrument below the principal agent. -/
theorem the_inference_from_faith_working_through_love_depends_on_an_instrumental_reading_of_through
    {V : Type}
    (worksThrough usesInstrument outranks : V → V → Prop)
    (faith love : V)
    (galatians : worksThrough faith love)
    (instrumentalReading : ∀ x y, worksThrough x y → usesInstrument x y)
    (hierarchy : ∀ x y, usesInstrument x y → outranks x y) :
    outranks faith love := hierarchy faith love (instrumentalReading faith love galatians)

/-- II-II.23.6, arg. 3. Hope concerns an arduous good. The objection treats this qualification of good as an addition raising it above charity. -/
theorem the_appeal_to_arduousness_requires_every_added_description_of_an_object_to_increase_the_virtues_perfection
    {V : Type}
    (addsDescriptionTo outranks : V → V → Prop)
    (hope charity : V)
    (arduousness : addsDescriptionTo hope charity)
    (ranking : ∀ x y, addsDescriptionTo x y → outranks x y) :
    outranks hope charity := ranking hope charity arduousness

/-- II-II.23.6, s. c.. Aquinas appeals to First Corinthians 13, where the greatest of the three is charity. -/
theorem pauls_comparative_in_first_corinthians_ranks_charity_above_the_other_two_members_of_the_triad
    {V : Type}
    (inTriad : V → Prop)
    (outranks : V → V → Prop)
    (charity faith hope : V)
    (members : inTriad faith ∧ inTriad hope)
    (distinct : faith ≠ charity ∧ hope ≠ charity)
    (paul : ∀ v, inTriad v → v ≠ charity → outranks charity v) :
    outranks charity faith ∧ outranks charity hope := ⟨paul faith members.1 distinct.1, paul hope members.2 distinct.2⟩

/-- II-II.23.6, ad 1. Aquinas distinguishes the object as received in intellect from appetite’s reaching the thing as it is. His comparative claim about divine love uses the object’s excellence in itself. -/
theorem the_ranking_of_loving_and_knowing_depends_on_whether_the_object_exceeds_the_recipient
    {G : Type}
    (higherThanSoul excelsItsReceivedLikeness lovingOutranksKnowing : G → Prop)
    (god : G)
    (divineExcellence : higherThanSoul god)
    (modeOfReception : ∀ g, higherThanSoul g → excelsItsReceivedLikeness g)
    (directTendency : ∀ g, excelsItsReceivedLikeness g → lovingOutranksKnowing g) :
    lovingOutranksKnowing god := directTendency god (modeOfReception god divineExcellence)

/-- II-II.23.6, ad 2. Aquinas specifies the sense in which faith works through love as through a form rather than a subordinate tool. -/
theorem the_formal_role_of_love_in_galatians_does_not_entail_an_instrumental_role
    {V : Type}
    (worksThrough asFormOf instrumentUsedBy : V → V → Prop)
    (faith love : V)
    (textualRelation : worksThrough faith love)
    (form : asFormOf love faith)
    (difference : ∀ x y, asFormOf x y → ¬ instrumentUsedBy x y) :
    ¬ (∀ x y, worksThrough x y → instrumentUsedBy y x) := fun h => difference love faith form (h faith love textualRelation)

/-- II-II.23.6, ad 3. The reply distinguishes hope’s distance from its arduous end from charity’s union with that end. -/
theorem union_with_the_same_good_can_be_ranked_above_tendency_to_the_good_still_distant
    {A G : Type}
    (reachesFor unitedTo : A → G → Prop)
    (outranks : A → A → Prop)
    (hope charity : A)
    (good : G)
    (expectation : reachesFor hope good)
    (union : unitedTo charity good)
    (rank : ∀ x y g, unitedTo x g → reachesFor y g → outranks x y) :
    outranks charity hope := rank charity hope good union expectation

/-- II-II.23.7, arg. 1. The objector observes people without charity feeding the hungry or clothing the naked. The inference to perfect virtue requires a further premise. -/
theorem feeding_or_clothing_someone_can_supply_an_instance_of_a_good_kind_of_act_without_charity
    {P A : Type}
    (hasCharity : P → Prop)
    (doesAct : P → A → Prop)
    (goodInKind : A → Prop)
    (person : P)
    (feeding : A)
    (absence : ¬ hasCharity person)
    (deed : doesAct person feeding)
    (benefit : goodInKind feeding) :
    ∃ p a, ¬ hasCharity p ∧ doesAct p a ∧ goodInKind a := ⟨person, feeding, absence, deed, benefit⟩

/-- II-II.23.7, arg. 2. The objection connects First Timothy 1 with an example of just judgment or chastity in someone without the faith it specifies. -/
theorem a_right_judgment_without_professed_faith_exhibits_a_particular_good_in_someone_lacking_charity_on_the_cited_premise
    {P : Type}
    (faith charity judgesRightly : P → Prop)
    (person : P)
    (faithAbsent : ¬ faith person)
    (charityFromFaith : ∀ p, charity p → faith p)
    (justJudgment : judgesRightly person) :
    ∃ p, judgesRightly p ∧ ¬ charity p := ⟨person, justJudgment, fun h => faithAbsent (charityFromFaith person h)⟩

/-- II-II.23.7, arg. 3. The objection relies on Ethics VI for art and knowledge as intellectual virtues and observes their presence in some persons lacking charity. -/
theorem art_and_knowledge_supply_examples_if_virtue_is_used_for_a_particular_intellectual_excellence
    {P : Type}
    (possessesArt intellectualExcellence hasCharity : P → Prop)
    (artisan : P)
    (skill : possessesArt artisan)
    (aristotle : ∀ p, possessesArt p → intellectualExcellence p)
    (absence : ¬ hasCharity artisan) :
    ∃ p, intellectualExcellence p ∧ ¬ hasCharity p := ⟨artisan, aristotle artisan skill, absence⟩

/-- II-II.23.7, s. c.. First Corinthians 13 describes giving everything without charity as not profiting the giver. Wisdom 8 supplies the appeal to the profit of virtue. -/
theorem the_pauline_example_distinguishes_the_benefit_of_almsgiving_to_its_recipient_from_its_profiting_the_giver_toward_the_end
    {A : Type}
    (almsgiving benefitsGiverAtEnd perfectVirtueAct : A → Prop)
    (gift : A)
    (paulineGift : almsgiving gift)
    (nothingProfits : ¬ benefitsGiverAtEnd gift)
    (wisdomReading : ∀ a, perfectVirtueAct a → benefitsGiverAtEnd a) :
    ∃ a, almsgiving a ∧ ¬ perfectVirtueAct a := ⟨gift, paulineGift, fun h => nothingProfits (wisdomReading gift h)⟩

/-- II-II.23.7, ad 1. The reply distinguishes acting precisely from the defect from acting through natural or other goods still present in the agent. -/
theorem a_good_deed_of_someone_lacking_charity_can_preserve_a_particular_good_without_perfect_order_to_the_end
    {A : Type}
    (attainsParticularGood orderedToEnd perfectlyGood : A → Prop)
    (deed : A)
    (goodOfDeed : attainsParticularGood deed)
    (missingOrder : ¬ orderedToEnd deed)
    (perfection : ∀ a, perfectlyGood a → orderedToEnd a) :
    attainsParticularGood deed ∧ ¬ perfectlyGood deed := Aquinas.CharityAsFriendship.a_genuine_particular_good_can_fall_short_of_perfection attainsParticularGood orderedToEnd perfectlyGood deed goodOfDeed missingOrder perfection

/-- II-II.23.7, ad 2. Aquinas compares a displaced indemonstrable principle in speculative reasoning with a missing due end in practical reasoning. -/
theorem the_analogy_with_science_restricts_full_excellence_through_the_principle_that_orders_the_particular_judgments
    {D : Type}
    (hasRightOrderingPrinciple excellentWithoutQualification successfulParticularJudgment : D → Prop)
    (practice : D)
    (particularSuccess : successfulParticularJudgment practice)
    (errorAtBeginning : ¬ hasRightOrderingPrinciple practice)
    (standard : ∀ d, excellentWithoutQualification d → hasRightOrderingPrinciple d) :
    successfulParticularJudgment practice ∧ ¬ excellentWithoutQualification practice := ⟨particularSuccess, fun h => errorAtBeginning (standard practice h)⟩

/-- II-II.23.7, ad 3. The reply limits what art and science as such perfect to their subject matter and distinguishes this from the scope of moral virtue. -/
theorem competence_in_an_art_can_be_measured_by_its_particular_end_without_supplying_the_end_of_a_whole_life
    {P : Type}
    (competentInArt lifeWellOrdered : P → Prop)
    (artisan : P)
    (skill : competentInArt artisan)
    (disorder : ¬ lifeWellOrdered artisan) :
    ¬ (∀ p, competentInArt p → lifeWellOrdered p) := fun h => disorder (h artisan skill)

/-- II-II.23.8, arg. 1. The first objection considers essential and exemplary form and rejects each as a way of describing charity in other virtues. -/
theorem excluding_essential_and_exemplary_form_exhausts_the_options_only_under_the_twofold_division
    {H : Type}
    (form essential exemplar : H → Prop)
    (charity : H)
    (division : ∀ h, form h → essential h ∨ exemplar h)
    (distinctions : ¬ essential charity ∧ ¬ exemplar charity) :
    ¬ form charity := fun h => (division charity h).elim distinctions.1 distinctions.2

/-- II-II.23.8, arg. 2. The objection uses Ephesians 3 and interprets the root or foundation through its being a first material part. -/
theorem the_root_image_excludes_form_only_if_its_material_role_is_what_the_transfer_preserves
    {H : Type}
    (calledRoot materialOnly formsActs : H → Prop)
    (charity : H)
    (ephesians : calledRoot charity)
    (imageReading : ∀ h, calledRoot h → materialOnly h)
    (distinction : ∀ h, materialOnly h → ¬ formsActs h) :
    ¬ formsActs charity := distinction charity (imageReading charity ephesians)

/-- II-II.23.8, arg. 3. The objection appeals to Physics II and the language of end and mother of the virtues. -/
theorem the_causal_distinction_would_exclude_form_if_final_and_formal_were_being_predicated_in_one_unqualified_respect
    {H : Type}
    (namedEnd namedForm : H → Prop)
    (charity : H)
    (endName : namedEnd charity)
    (mutuallyExclusive : ∀ h, namedEnd h → ¬ namedForm h) :
    ¬ namedForm charity := mutuallyExclusive charity endName

/-- II-II.23.8, s. c.. The opposing authority as cited by Aquinas calls charity the form of the virtues. This reading treats the line as an attribution whose sense the respondeo must specify. -/
theorem ambroses_attribution_calls_for_a_sense_of_form_fitting_the_other_virtues
    {H R : Type}
    (calledFormUnder : H → R → Prop)
    (charity : H)
    (citedSense : R)
    (ambrose : calledFormUnder charity citedSense) :
    ∃ r, calledFormUnder charity r := ⟨citedSense, ambrose⟩

/-- II-II.23.8, ad 1. Charity imposes form by directing acts to an end. The reply treats this as a distinct causal account of the word form. -/
theorem the_reply_to_the_twofold_division_locates_the_formal_effect_in_ordering_an_act_to_the_final_end
    {A E : Type}
    (directs hasMoralFormFrom : A → E → Prop)
    (act : A)
    (finalGood : E)
    (charitableDirection : directs act finalGood)
    (specification : ∀ a e, directs a e → hasMoralFormFrom a e) :
    ∃ e, directs act e ∧ hasMoralFormFrom act e := Aquinas.CharityAsFriendship.the_final_end_gives_form_to_acts_of_other_virtues directs hasMoralFormFrom act finalGood charitableDirection specification

/-- II-II.23.8, ad 2. Aquinas selects the sustaining and nourishing office of foundation and root in interpreting Ephesians. -/
theorem a_root_can_name_a_supporting_source_without_transferring_its_being_a_material_part
    {H : Type}
    (sustains namedAsRoot materialPart : H → Prop)
    (charity : H)
    (support : sustains charity)
    (image : ∀ h, sustains h → namedAsRoot h)
    (noMaterialPart : ¬ materialPart charity) :
    ¬ (∀ h, namedAsRoot h → materialPart h) := fun h => noMaterialPart (h charity (image charity support))

/-- II-II.23.8, ad 3. Aquinas explains the term end by the direction given to other virtues and mother by the acts conceived from desire for the final end. -/
theorem charity_can_direct_multiple_virtues_to_its_end_while_commanding_their_different_acts
    {A E : Type}
    (commandedByCharity : A → Prop)
    (directedTo : A → E → Prop)
    (first second : A)
    (finalGood : E)
    (commands : commandedByCharity first ∧ commandedByCharity second)
    (differentActs : first ≠ second)
    (order : ∀ a, commandedByCharity a → directedTo a finalGood) :
    ∃ x y, x ≠ y ∧ directedTo x finalGood ∧ directedTo y finalGood := ⟨first, second, differentActs, order first commands.1, order second commands.2⟩

end Aquinas.CharityAsFormDisputed
