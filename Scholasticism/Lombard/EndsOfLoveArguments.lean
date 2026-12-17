import Scholasticism.Lombard.ThingsAndSigns
import Scholasticism.Lombard.JudgmentAndResurrection
namespace Lombard

/-- I.1.1 §1. A sign-only legal observance and an effective evangelical rite differentiate the two classes. -/
theorem legal_and_evangelical_signs_differ_in_conferral {Rite : Type}
    (legal evangelical : Rite)
    (employedAsSign isSign confersAid : Rite → Prop)
    (legalUse : employedAsSign legal)
    (legalEffect : ¬ confersAid legal)
    (evangelicalUse : employedAsSign evangelical)
    (evangelicalEffect : confersAid evangelical)
    (signification : ∀ r, employedAsSign r → isSign r) :
    (∃ r, isSign r ∧ confersAid r) ∧ (∃ r, isSign r ∧ ¬ confersAid r) := by
  exact ⟨⟨evangelical, signification evangelical evangelicalUse, evangelicalEffect⟩, ⟨legal, signification legal legalUse, legalEffect⟩⟩

/-- I.1.2 §3. Eliminate proper use from the division of deliberate employment. -/
theorem employment_missing_its_end_is_abuse {Action : Type}
    (act : Action)
    (employs refersToEnd rightUse abuse : Action → Prop)
    (employment : employs act)
    (misdirection : ¬ refersToEnd act)
    (division : ∀ a, employs a → rightUse a ∨ abuse a)
    (endRule : ∀ a, rightUse a → refersToEnd a) :
    abuse act ∧ ¬ rightUse act := by
  have excluded : ¬ rightUse act := fun h => misdirection (endRule act h)
  refine ⟨?_, excluded⟩
  rcases division act employment with proper | wrong
  · exact (excluded proper).elim
  · exact wrong

/-- I.1.2 §5. The immutability criterion excludes the mutable object. -/
theorem mutable_creatures_cannot_terminate_ultimate_enjoyment {Good : Type}
    (creature : Good)
    (changes immutable finalEnjoyment : Good → Prop)
    (mutability : changes creature)
    (opposed : ∀ g, changes g → ¬ immutable g)
    (endRule : ∀ g, finalEnjoyment g → immutable g) :
    ¬ finalEnjoyment creature := by
  intro rested
  exact opposed creature mutability (endRule creature rested)

/-- I.1.3 §1. Augustine’s alternative use of uti includes any taking into the power of willing. -/
theorem broad_use_includes_but_exceeds_enjoyment {Good : Type}
    (instrument : Good)
    (taken rests enjoys : Good → Prop)
    (exercise : taken instrument)
    (ulterior : ¬ rests instrument)
    (analysis : ∀ x, enjoys x → taken x ∧ rests x) :
    (∀ x, enjoys x → taken x) ∧ (∃ x, taken x ∧ ¬ enjoys x) := by
  exact ⟨fun x h => (analysis x h).1, ⟨instrument, exercise, fun h => ulterior (analysis instrument h).2⟩⟩

/-- I.1.3 §2. Love and absence of vision yield the first distinction in enjoyment. -/
theorem pilgrim_enjoyment_without_the_fullness_of_vision {Person : Type}
    (pilgrim : Person)
    (adheres enjoys sees fullyEnjoys : Person → Prop)
    (love : adheres pilgrim)
    (hope : ¬ sees pilgrim)
    (present : ∀ p, adheres p → enjoys p)
    (full : ∀ p, fullyEnjoys p → sees p) :
    enjoys pilgrim ∧ ¬ fullyEnjoys pilgrim := by
  exact ⟨present pilgrim love, fun h => hope (full pilgrim h)⟩

/-- I.1.3 §2, Alia determinatio. Present delight supplies a degree of possession. -/
theorem hope_and_some_joy_in_the_object_coexist {Person : Type}
    (pilgrim : Person)
    (hopes delights sharesObject joyInObject : Person → Prop)
    (future : hopes pilgrim)
    (present : delights pilgrim)
    (participation : ∀ p, delights p → sharesObject p)
    (joy : ∀ p, sharesObject p → delights p → joyInObject p) :
    ∃ p, hopes p ∧ joyInObject p := by
  exact ⟨pilgrim, future, joy pilgrim (participation pilgrim present) present⟩

/-- I.1.3 §3. Continuing through an object to a distinct end excludes final rest there. -/
theorem pleasant_means_can_lack_proper_enjoyment {Good : Type}
    (means finalGood : Good)
    (delights properlyEnjoys : Good → Prop)
    (referred : Good → Good → Prop)
    (pleasant : delights means)
    (farther : referred means finalGood)
    (other : finalGood ≠ means)
    (rest : ∀ a b, properlyEnjoys a → referred a b → b = a) :
    delights means ∧ ¬ properlyEnjoys means := by
  exact ⟨pleasant, fun h => other (rest means finalGood h farther)⟩

/-- I.1.3 §4. The prophetic prohibition cuts off the route to treating a person as source of beatitude. -/
theorem prohibited_final_hope_excludes_enjoying_the_neighbor_as_end {Person : Type}
    (neighbor : Person)
    (mayPlaceHope finalRest : Person → Prop)
    (prophet : ¬ mayPlaceHope neighbor)
    (criterion : ∀ p, finalRest p → mayPlaceHope p) :
    ¬ finalRest neighbor := by
  intro resting
  exact prophet (criterion neighbor resting)

/-- I.1.3 §6. A work intended for the neighbor can also benefit the giver through its reward. -/
theorem reward_to_the_merciful_can_accompany_the_neighbors_benefit {Act : Type}
    (mercy : Act)
    (aidsNeighbor rewarded benefitsGiver : Act → Prop)
    (service : aidsNeighbor mercy)
    (promise : rewarded mercy)
    (reward : ∀ a, rewarded a → benefitsGiver a) :
    ∃ a, aidsNeighbor a ∧ benefitsGiver a := by
  exact ⟨mercy, service, reward mercy promise⟩

/-- I.1.3 §7. Conditional reconstruction of the first party’s second argument. -/
theorem opponents_exclude_enjoyment_from_denied_intrinsic_love
    (forItself strictlyEnjoyed : Prop)
    (opinion : ¬ forItself)
    (necessity : strictlyEnjoyed → forItself) :
    ¬ strictlyEnjoyed := by
  exact fun h => opinion (necessity h)

/-- I.1.3 §8. The second party passes from fruit to seeking and from seeking to love. -/
theorem ambrosian_fruit_argument_reaches_intrinsic_love {Good : Type}
    (virtue : Good)
    (fruit soughtForItself lovedForItself : Good → Prop)
    (galatians : fruit virtue)
    (ambrose : ∀ g, fruit g → soughtForItself g)
    (love : ∀ g, soughtForItself g → lovedForItself g) :
    lovedForItself virtue := by
  exact love virtue (ambrose virtue galatians)

/-- I.1 c.3, SCTA pll1d1c3-d1e3748. The added quotation distinguishes the beneficiary of divine use and the goodness to which it is referred. -/
theorem a_creatures_benefit_and_the_divine_goodness_can_be_named_without_ascribing_a_gain_to_god {Person : Type}
    (god creature : Person)
    (benefits refersUseToGoodness : Person → Prop)
    (loves uses enjoys needs : Prop)
    (love : loves)
    (alternatives : loves → uses ∨ enjoys)
    (enjoymentRequiresNeed : enjoys → needs)
    (independence : ¬ needs)
    (beneficence : uses → benefits creature)
    (reference : uses → refersUseToGoodness god)
    (gainPresupposesNeed : benefits god → needs) :
    uses ∧ benefits creature ∧ refersUseToGoodness god ∧ ¬ benefits god := by
  have divineUse := divine_use_from_independence love alternatives enjoymentRequiresNeed independence
  exact ⟨divineUse.1, beneficence divineUse.1, reference divineUse.1,
    fun gain => independence (gainPresupposesNeed gain)⟩

/-- I.1. The recapitulation distinguishes the good enjoyed from goods through which the agent enjoys it. Virtues can be intrinsically loved while serving that enjoyment. Compare pll1d1c2-ieieas. SCTA pll1d1c3-d1e3874. -/
theorem the_virtue_through_which_one_enjoys_the_end_need_not_itself_be_the_terminal_object {Agent Good : Type}
    (pilgrim : Agent)
    (virtue beatitude : Good)
    (lovedForItself enjoyed : Good → Prop)
    (referred : Good → Good → Prop)
    (operatesThrough : Agent → Good → Good → Prop)
    (use : operatesThrough pilgrim virtue beatitude)
    (worth : lovedForItself virtue)
    (order : referred virtue beatitude)
    (different : beatitude ≠ virtue)
    (rest : ∀ x y, enjoyed x → referred x y → y = x) :
    (∃ g, operatesThrough pilgrim g beatitude ∧ lovedForItself g ∧ ¬ enjoyed g) ∧ ¬ (∀ g, operatesThrough pilgrim g beatitude → enjoyed g) := by
  have classification := virtue_can_be_loved_for_itself_without_final_enjoyment virtue beatitude lovedForItself enjoyed referred worth order different rest
  exact ⟨⟨virtue, use, classification⟩, fun generic => classification.2 (generic virtue use)⟩

/-- I.1. The Father, Son and Spirit are named under the things to be enjoyed, yet the supreme reality is common to all who enjoy it. The distinct enjoyers share the same end. SCTA pll1d1c2-riqhud. -/
theorem the_three_persons_named_as_objects_of_enjoyment_do_not_assign_different_supreme_goods_to_their_enjoyers {Person Enjoyer Good : Type}
    (father son spirit : Person)
    (first second : Enjoyer)
    (supreme : Good)
    (namedGood : Person → Good)
    (endOf : Enjoyer → Good)
    (enjoys : Enjoyer → Prop)
    (persons : namedGood father = supreme ∧ namedGood son = supreme ∧ namedGood spirit = supreme)
    (commonEnd : ∀ x, enjoys x → endOf x = supreme)
    (participants : enjoys first ∧ enjoys second)
    (different : first ≠ second) :
    (endOf first = namedGood father ∧ endOf second = namedGood son ∧ endOf second = namedGood spirit) ∧ (endOf first = endOf second) ∧ ¬ (∀ x y, enjoys x → enjoys y → endOf x = endOf y → x = y) := by
  have left := commonEnd first participants.1
  have right := commonEnd second participants.2
  have sameEnd := left.trans right.symm
  exact ⟨⟨left.trans persons.1.symm,right.trans persons.2.1.symm,right.trans persons.2.2.symm⟩,sameEnd,fun unique => different (unique first second participants.1 participants.2 sameEnd)⟩

/-- I.1. Augustine De Trinitate XIII.8.11 is considering an alleged indifference of the happy to the loss of their own blessed life. The hypothesis that the virtues recommend indifference undermines their own claim on love under the first party’s premise. Augustine moves from wishing happiness to persist to wishing life to persist. Its future grant is a further matter. SCTA pll1d1c3-d1e3775. -/
theorem augustines_love_of_beatitude_excludes_indifference_to_its_loss_and_explains_why_the_virtues_cannot_counsel_that_indifference {Person Good : Type}
    (lover : Person)
    (virtue happiness : Good)
    (loves : Person → Good → Prop)
    (indifferent wantsHappinessToLast wantsLifeToLast : Person → Prop)
    (actual : loves lover virtue)
    (forTheEnd : ∀ p, loves p virtue → loves p happiness)
    (indifference : ∀ p, indifferent p → ¬ loves p happiness)
    (hold : ∀ p, loves p happiness → wantsHappinessToLast p)
    (life : ∀ p, wantsHappinessToLast p → wantsLifeToLast p) :
    (loves lover happiness ∧ ¬ indifferent lover ∧ wantsLifeToLast lover) ∧ (∀ p, indifferent p → ¬ loves p virtue) ∧ ¬ (∀ p, loves p virtue → indifferent p) := by
  have endLoved := forTheEnd lover actual
  have incompatible : ∀ p, indifferent p → ¬ loves p virtue := fun p neutral virtueLoved => indifference p neutral (forTheEnd p virtueLoved)
  exact ⟨⟨endLoved,fun h => indifference lover h endLoved,life lover (hold lover endLoved)⟩,incompatible,fun counsel => incompatible lover (counsel lover actual) actual⟩

/-- I.1. The works/fruit contrast appears in Ambrosiaster on Galatians 5:22. His stated reason points onward to the heavenly inheritance. The Master’s own Pauline gloss gives intrinsic desirability as the reason and his Sentences adds the transition to love. These predicates can hold together without making the fruits ultimate. SCTA pll1d1c3-d1e3827 supplies the determination of their final ordering. SCTA pll1d1c3-d1e3797. -/
theorem the_fruit_can_be_sought_for_its_own_worth_and_still_direct_the_seeker_to_the_inheritance_for_which_it_bears_fruit {Good : Type}
    (virtue inheritance : Good)
    (fruit sought loved ultimate : Good → Prop)
    (forEnd : Good → Good → Prop)
    (paul : fruit virtue)
    (gloss : ∀ x, fruit x → sought x)
    (affection : ∀ x, sought x → loved x)
    (harvest : ∀ x, fruit x → forEnd x inheritance)
    (different : inheritance ≠ virtue)
    (finalRest : ∀ x y, ultimate x → forEnd x y → y = x) :
    (fruit virtue ∧ sought virtue ∧ loved virtue) ∧ (forEnd virtue inheritance ∧ ¬ ultimate virtue) ∧ ¬ (∀ x, loved x → ultimate x) ∧ (∃ alternative : Good → Prop, forEnd virtue inheritance ∧ ¬ alternative virtue) := by
  have worth := ambrosian_fruit_argument_reaches_intrinsic_love virtue fruit sought loved paul gloss affection
  have beyond := harvest virtue paul
  have result := virtue_can_be_loved_for_itself_without_final_enjoyment virtue inheritance loved ultimate forEnd worth beyond different finalRest
  exact ⟨⟨paul,gloss virtue paul,result.1⟩,⟨beyond,result.2⟩,fun all => result.2 (all virtue worth),⟨fun _ => False,beyond,id⟩⟩

/-- I.1. After closing the reported Ambrose argument, Lombard supplies his own explanation from sincere and holy delight in the virtue possessed. Referring the love onward to beatitude excludes terminal rest there while preserving the ground for delight. SCTA pll1d1c3-d1e3827 continues with that reference. SCTA pll1d1c3-d1e3824. -/
theorem the_spiritual_delight_a_virtue_gives_its_possessor_does_not_make_the_virtue_the_last_end_of_the_delight {Person Good : Type}
    (possessor : Person)
    (virtue beatitude : Good)
    (has delights : Person → Good → Prop)
    (loved ultimate : Good → Prop)
    (forEnd : Good → Good → Prop)
    (possession : has possessor virtue)
    (holyJoy : ∀ p, has p virtue → delights p virtue)
    (intrinsic : ∀ x, delights possessor x → loved x)
    (onward : forEnd virtue beatitude)
    (distinct : beatitude ≠ virtue)
    (finalRest : ∀ x y, ultimate x → forEnd x y → y = x) :
    (has possessor virtue ∧ delights possessor virtue ∧ loved virtue) ∧ (forEnd virtue beatitude ∧ ¬ ultimate virtue) ∧ ¬ (∀ x, delights possessor x → ultimate x) := by
  have joy := holyJoy possessor possession
  have ordered := virtue_can_be_loved_for_itself_without_final_enjoyment virtue beatitude loved ultimate forEnd (intrinsic virtue joy) onward distinct finalRest
  exact ⟨⟨possession,joy,ordered.1⟩,⟨onward,ordered.2⟩,fun all => ordered.2 (all virtue joy)⟩

/-- I.1. Teaching may concern a thing learned through signs. The thing understood need not itself have been employed to signify. A use that signifies requires a real bearer. SCTA pll1d1c1-eqadta. SCTA pll1d1c1-ueeeis. -/
theorem a_thing_can_be_learned_through_a_sign_without_being_employed_as_a_sign_itself {Item : Type}
    (token object : Item)
    (real employed sign : Item → Prop)
    (teaches : Item → Item → Prop)
    (instruction : teaches token object)
    (medium : ∀ x y, teaches x y → employed x ∧ real y)
    (use : ∀ x, sign x ↔ employed x)
    (bearer : ∀ x, employed x → real x)
    (ordinary : ¬ employed object) :
    (sign token ∧ real token ∧ real object ∧ ¬ sign object) ∧ (∀ x, sign x → real x) ∧ ¬ (∀ x, real x → sign x) ∧ ¬ (∀ x y, teaches x y → sign y) := by
  have instructionData := medium token object instruction
  have tokenUsed := (use token).2 instructionData.1
  have notSign : ¬ sign object := fun selected => ordinary ((use object).1 selected)
  have inclusion := things_extend_beyond_signs real sign (fun x tagged => bearer x ((use x).1 tagged)) ⟨object,instructionData.2,notSign⟩
  exact ⟨⟨tokenUsed,inclusion.1 token tokenUsed,instructionData.2,notSign⟩,inclusion.1,inclusion.2,fun all => notSign (all token object instruction)⟩

/-- I.1. Things to enjoy, things which assist the journey and beings who use and enjoy have grammatical and causal roles in relation to happiness. The holy angels are expressly included among the last. SCTA pll1d1c2-ieieas. -/
theorem the_rational_subjects_who_use_and_enjoy_can_be_directed_to_the_same_end_as_the_things_that_help_them {Subject Good : Type}
    (human angel : Subject)
    (supreme means : Good)
    (uses enjoys : Subject → Good → Prop)
    (assists makesBlessed : Good → Prop)
    (aimsAt : Good → Good)
    (participants : enjoys human supreme ∧ enjoys angel supreme)
    (pilgrim : uses human means)
    (way : assists means ∧ aimsAt means = supreme)
    (rest : makesBlessed supreme)
    (difference : means ≠ supreme) :
    (∃ p, uses p means ∧ enjoys p (aimsAt means)) ∧ (enjoys angel supreme ∧ makesBlessed supreme) ∧ (assists means ∧ means ≠ aimsAt means) ∧ ¬ (∀ x, assists x → aimsAt x = x) := by
  have common : enjoys human (aimsAt means) := way.2.symm ▸ participants.1
  have other : means ≠ aimsAt means := fun same => difference (same.trans way.2)
  exact ⟨⟨human,pilgrim,common⟩,⟨participants.2,rest⟩,⟨way.1,other⟩,fun collapse => other (collapse means way.1).symm⟩

/-- I.1. The Pauline appeal to the invisible things understood through the created joins an epistemic use to the exclusion of mutable created things as final ends. SCTA pll1d1c2-uaitac. -/
theorem an_understood_created_thing_can_conduct_the_mind_to_an_eternal_object_while_remaining_outside_the_ultimate_end_of_enjoyment {Good : Type}
    (temporal eternalGood : Good)
    (changes immutable finalEnjoyment understood : Good → Prop)
    (leadsTo : Good → Good → Prop)
    (creature : changes temporal)
    (divine : immutable eternalGood)
    (different : ∀ x, changes x → ¬ immutable x)
    (endRule : ∀ x, finalEnjoyment x → immutable x)
    (sign : leadsTo temporal eternalGood)
    (access : understood temporal)
    (reading : ∀ x y, understood x → leadsTo x y → understood y) :
    (understood eternalGood ∧ temporal ≠ eternalGood ∧ ¬ finalEnjoyment temporal) ∧ ¬ (∀ x y, leadsTo x y → finalEnjoyment x) := by
  have out := mutable_creatures_cannot_terminate_ultimate_enjoyment temporal changes immutable finalEnjoyment creature different endRule
  have separate : temporal ≠ eternalGood := fun same => different temporal creature (same ▸ divine)
  exact ⟨⟨reading temporal eternalGood access sign,separate,out⟩,fun transfer => out (transfer temporal eternalGood sign)⟩

/-- I.1. The quotation attributes two effects to greater partial enjoyment in the present life, increased endurance of exile and increased longing to end it. Angels already enjoy what is still desired by pilgrims. SCTA pll1d1c3-d1e3533. -/
theorem greater_present_participation_can_help_the_pilgrim_bear_the_journey_and_make_its_completion_more_ardently_desired {Stage Good : Type}
    (less more : Stage)
    (divineGood : Good)
    (pointsToward : Stage → Good)
    (participation endurance longing : Stage → Nat)
    (oneEnd : pointsToward less = divineGood ∧ pointsToward more = divineGood)
    (greater : participation less < participation more)
    (comparison : ∀ x y, participation x < participation y → endurance x < endurance y ∧ longing x < longing y) :
    (pointsToward less = pointsToward more ∧ endurance less < endurance more ∧ longing less < longing more) ∧ ¬ (∀ x y, endurance x < endurance y → longing y ≤ longing x) := by
  have effect := comparison less more greater
  exact ⟨⟨oneEnd.1.trans oneEnd.2.symm,effect⟩,fun all => (Nat.not_le_of_gt effect.2) (all less more effect.1)⟩

/-- I.1. In the Master’s transmitted sentence the looser sense refers to using with delight; Augustine first says to use with love, then says the presence of a beloved thing brings delight. Both texts require final rest for enjoyment properly so called. SCTA pll1d1c3-d1e3575. -/
theorem the_two_senses_of_enjoying_with_love_or_with_delight_are_both_distinguished_from_final_rest_in_the_thing_used {Good : Type}
    (means endGood : Good)
    (loved present delightful proper : Good → Prop)
    (referred : Good → Good → Prop)
    (affection : loved means)
    (here : present means)
    (accompanies : ∀ x, loved x → present x → delightful x)
    (further : referred means endGood)
    (distinct : endGood ≠ means)
    (terminal : ∀ x y, proper x → referred x y → y = x) :
    (loved means ∧ delightful means ∧ ¬ proper means) ∧ ¬ (∀ x, loved x → proper x) ∧ ¬ (∀ x, delightful x → proper x) := by
  have glad := accompanies means affection here
  have distinction := pleasant_means_can_lack_proper_enjoyment means endGood delightful proper referred glad further distinct terminal
  exact ⟨⟨affection,distinction⟩,(fun all => distinction.2 (all means affection)),fun all => distinction.2 (all means glad)⟩

/-- I.1. The Latin in the Lord gives Augustine the final object of Paul’s enjoyment; Lombard’s gloss separately presents Philemon’s favorable response as an occasion of the apostle’s joy. SCTA pll1d1c3-d1e3680. -/
theorem the_exception_in_the_latin_expression_to_philemon_distinguishes_paul_hoping_in_god_from_rejoicing_over_a_brothers_response {Good : Type}
    (philemon lord : Good)
    (loved fulfilledRequest rejoicesOver : Good → Prop)
    (endOfLove : Good → Good)
    (friend : loved philemon)
    (qualifier : endOfLove philemon = lord)
    (different : lord ≠ philemon)
    (answer : fulfilledRequest philemon)
    (gloss : ∀ p, fulfilledRequest p → rejoicesOver p) :
    (rejoicesOver philemon ∧ loved philemon ∧ endOfLove philemon ≠ philemon) ∧ ¬ (∀ p, rejoicesOver p → endOfLove p = p) := by
  have scope := loving_a_neighbor_in_god philemon lord loved endOfLove friend qualifier different
  have occasion := gloss philemon answer
  exact ⟨⟨occasion,scope⟩,fun all => scope.2 (all philemon occasion)⟩

/-- I.1. Augustine grounds divine independence in the origin of all our goods as well as in the Psalm. Either the good is God or it comes from God. Neither can complete an otherwise needy God. SCTA pll1d1c3-d1e3728. -/
theorem every_good_the_creature_can_offer_is_already_god_or_comes_from_him_and_cannot_supply_a_good_he_lacks {Good : Type}
    (god : Good)
    (ours fromGod neededFromUs : Good → Prop)
    (loves uses enjoys needs : Prop)
    (origine : ∀ x, ours x → x = god ∨ fromGod x)
    (selfEnough : ¬ neededFromUs god)
    (sourceEnough : ∀ x, fromGod x → ¬ neededFromUs x)
    (gain : needs → ∃ x, ours x ∧ neededFromUs x)
    (love : loves)
    (division : loves → uses ∨ enjoys)
    (condition : enjoys → needs) :
    (∀ x, ours x → ¬ neededFromUs x) ∧ (uses ∧ ¬ enjoys) ∧ ¬ needs := by
  have independent : ∀ x, ours x → ¬ neededFromUs x := by
    intro x gift
    rcases origine x gift with self | supplied
    · exact self ▸ selfEnough
    · exact sourceEnough x supplied
  have no : ¬ needs := fun lack => by
    obtain ⟨x,gift,missing⟩ := gain lack
    exact independent x gift missing
  exact ⟨independent,divine_use_from_independence love division condition no,no⟩

/-- I.1. The divine goodness causes created being and goodness, while the just punishment of wrongdoing and its privative loss concern a distinct respect. The sinner’s remaining natural good and the loss are compatible. SCTA pll1d1c3-d1e3748. -/
theorem the_sinner_can_remain_good_insofar_as_he_exists_while_a_defect_diminishes_his_good_and_leaves_him_subject_to_judgment {Being : Type}
    (sinner : Being)
    (existing receivesBeing goodInNature deficient justlyJudged : Being → Prop)
    (integrity dueIntegrity : Being → Nat)
    (creature : existing sinner)
    (source : ∀ x, existing x → receivesBeing x)
    (goodness : ∀ x, receivesBeing x → goodInNature x)
    (fault : deficient sinner)
    (privation : ∀ x, deficient x → integrity x < dueIntegrity x)
    (justice : ∀ x, deficient x → justlyJudged x) :
    (goodInNature sinner ∧ integrity sinner < dueIntegrity sinner ∧ justlyJudged sinner) ∧ ¬ (∀ x, deficient x → ¬ existing x) ∧ ¬ (∀ x, goodInNature x → dueIntegrity x ≤ integrity x) := by
  have remains := goodness sinner (source sinner creature)
  have reduced := privation sinner fault
  exact ⟨⟨remains,reduced,justice sinner fault⟩,(fun all => all sinner fault creature),fun all => (Nat.not_le_of_gt reduced) (all sinner remains)⟩

/-- I.1. The text concludes that neither the neighbor nor oneself supplies a permissible human object of ultimate hope. The prophet’s warning is employed with an explicitly ultimate scope. SCTA pll1d1c3-d1e3626. -/
theorem the_prohibition_of_placing_final_hope_in_a_human_being_applies_to_self_as_well_as_neighbor {Person : Type}
    (self neighbor : Person)
    (human mayPlaceHope ultimate : Person → Prop)
    (people : human self ∧ human neighbor)
    (prophet : ∀ p, human p → ¬ mayPlaceHope p)
    (test : ∀ p, ultimate p → mayPlaceHope p) :
    (¬ ultimate self ∧ ¬ ultimate neighbor) ∧ (∀ p, human p → ¬ ultimate p) := by
  have exclusion := fun p (person : human p) => prohibited_final_hope_excludes_enjoying_the_neighbor_as_end p mayPlaceHope ultimate (prophet p person) test
  exact ⟨⟨exclusion self people.1,exclusion neighbor people.2⟩,exclusion⟩

/-- I.1. The ordinary means–end argument concerning virtue presupposes a virtue distinct from God. Lombard expressly reserves the case where the virtue might be God, pointing ahead to charity in I.17. SCTA pll1d1c3-d1e3855. -/
theorem the_qualification_concerning_a_virtue_which_is_god_leaves_the_creaturely_means_rule_intact {Good : Type}
    (createdVirtue charity god : Good)
    (lovedForItself enjoyed : Good → Prop)
    (orderedTo : Good → Good → Prop)
    (worth : lovedForItself createdVirtue)
    (through : orderedTo createdVirtue god)
    (different : god ≠ createdVirtue)
    (endRule : ∀ x y, enjoyed x → orderedTo x y → y = x)
    (divineEnd : enjoyed god) :
    (lovedForItself createdVirtue ∧ ¬ enjoyed createdVirtue) ∧ (charity = god → enjoyed charity) ∧ (charity = god → charity ≠ createdVirtue) := by
  have ordinary := virtue_can_be_loved_for_itself_without_final_enjoyment createdVirtue god lovedForItself enjoyed orderedTo worth through different endRule
  exact ⟨ordinary,(fun same => same ▸ divineEnd),fun same eq => different (same.symm.trans eq)⟩

/-- I.1. Augustine relates enjoyment to what is known in which the will rests. Present knowledge by faith can be joined to adherence without yet being full sight. SCTA pll1d1c2-uaiqfe, pll1d1c3-d1e3504. SCTA pll1d1c3-d1e3507. -/
theorem the_present_knowledge_in_which_the_will_rests_does_not_require_the_full_vision_expected_after_the_journey {Person Good : Type}
    (pilgrim : Person)
    (god : Good)
    (knows restsIn : Person → Good → Prop)
    (adheres enjoys sees fullyEnjoys : Person → Prop)
    (faith : knows pilgrim god ∧ restsIn pilgrim god)
    (love : ∀ p, knows p god → restsIn p god → adheres p)
    (here : ¬ sees pilgrim)
    (presentJoy : ∀ p, adheres p → enjoys p)
    (vision : ∀ p, fullyEnjoys p → sees p) :
    (knows pilgrim god ∧ enjoys pilgrim ∧ ¬ fullyEnjoys pilgrim) ∧ ¬ (∀ p, knows p god → restsIn p god → sees p) := by
  have adheresNow := love pilgrim faith.1 faith.2
  have result := pilgrim_enjoyment_without_the_fullness_of_vision pilgrim adheres enjoys sees fullyEnjoys adheresNow here presentJoy vision
  exact ⟨⟨faith.1,result⟩,fun all => here (all pilgrim faith.1 faith.2)⟩

/-- I.1. The merciful action aids the neighbor directly and benefits the doer of mercy by a reward. Its highest reward is enjoyment of the same God to whose goodness both divine mercy and mutual mercy are ordered. SCTA pll1d1c3-d1e3728. -/
theorem the_master_distinguishes_the_two_beneficiaries_of_neighborly_mercy_while_referring_both_divine_and_mutual_mercy_to_the_same_goodness {Person Act : Type}
    (god helper neighbor : Person)
    (act : Act)
    (mercyOf : Act → Person)
    (serviceTo : Act → Person → Prop)
    (haveReward : Act → Prop)
    (rewardOf : Act → Person)
    (endOfMercy : Person → Person)
    (receivesEnjoyment : Person → Person → Prop)
    (purpose : serviceTo act neighbor)
    (gift : haveReward act)
    (highest : ∀ a, haveReward a → receivesEnjoyment (mercyOf a) (rewardOf a))
    (giver : mercyOf act = helper)
    (good : rewardOf act = god)
    (common : endOfMercy god = god ∧ endOfMercy helper = god)
    (divineMercy : receivesEnjoyment neighbor (endOfMercy god)) :
    (serviceTo act neighbor ∧ receivesEnjoyment helper god ∧ receivesEnjoyment neighbor god) ∧ (endOfMercy helper = endOfMercy god) ∧ (∃ a, serviceTo a neighbor ∧ receivesEnjoyment (mercyOf a) (rewardOf a)) := by
  have paired := reward_to_the_merciful_can_accompany_the_neighbors_benefit act (fun a => serviceTo a neighbor) haveReward (fun a => receivesEnjoyment (mercyOf a) (rewardOf a)) purpose gift highest
  have rewarded := highest act gift
  rw [giver,good] at rewarded
  have helped := divineMercy
  rw [common.1] at helped
  exact ⟨⟨purpose,rewarded,helped⟩,common.2.trans common.1.symm,paired⟩

/-- I.1. The apparent conflict combines two claims about the present pilgrim. The will adheres to God already, yet the restrictive reading would exclude every kind of joy in the thing itself. These two conditions yield incompatible consequences. SCTA pll1d1c3-d1e3498. -/
theorem excluding_every_present_joy_in_the_reality_would_conflict_with_the_adherence_by_which_the_pilgrim_already_enjoys_god {Person : Type}
    (pilgrim : Person)
    (hopes adheres enjoys joyInObject : Person → Prop)
    (hope : hopes pilgrim)
    (love : adheres pilgrim)
    (firstRule : ∀ p, adheres p → enjoys p)
    (secondRule : ∀ p, enjoys p → joyInObject p) :
    (enjoys pilgrim ∧ joyInObject pilgrim) ∧ ¬ (∀ p, hopes p → ¬ joyInObject p) ∧ ((¬ joyInObject pilgrim) → ¬ enjoys pilgrim) := by
  have present := firstRule pilgrim love
  have joy := secondRule pilgrim present
  exact ⟨⟨present,joy⟩,fun restrictive => restrictive pilgrim hope joy,fun no action => no (secondRule pilgrim action)⟩

/-- I.1. The objector revives the earlier short definition after Lombard has explicitly admitted the intrinsic love of virtue. The reply locates the failure in treating that condition as sufficient for final enjoyment. SCTA pll1d1c3-d1e3836. -/
theorem intrinsic_love_would_entail_enjoyment_for_the_virtues_only_if_the_unqualified_definition_were_sufficient {Good : Type}
    (virtue god : Good)
    (intrinsicallyLoved finallyEnjoyed : Good → Prop)
    (ordered : Good → Good → Prop)
    (worth : intrinsicallyLoved virtue)
    (means : ordered virtue god)
    (other : god ≠ virtue)
    (criterion : ∀ x y, finallyEnjoyed x → ordered x y → y = x) :
    ((∀ x, intrinsicallyLoved x → finallyEnjoyed x) → finallyEnjoyed virtue) ∧ (intrinsicallyLoved virtue ∧ ¬ finallyEnjoyed virtue) ∧ ¬ (∀ x, intrinsicallyLoved x → finallyEnjoyed x) := by
  have counterexample := virtue_can_be_loved_for_itself_without_final_enjoyment virtue god intrinsicallyLoved finallyEnjoyed ordered worth means other criterion
  exact ⟨fun proposed => proposed virtue worth,counterexample,fun proposed => counterexample.2 (proposed virtue worth)⟩

/-- I.1. Quaracchi, Vetera Novis and SCTA have the negative before names works. Magister lacks it; the designation as fruits and the gloss on intrinsic desirability survive. SCTA pll1d1c3-d1e3797. -/
theorem the_fruit_designation_supports_intrinsic_love_independently_of_whether_a_witness_explicitly_denies_the_name_of_works {Witness Good : Type}
    (print digital : Witness)
    (virtue : Good)
    (namesWorks namesFruit : Witness → Good → Prop)
    (sought loved : Good → Prop)
    (printed : ¬ namesWorks print virtue ∧ namesFruit print virtue)
    (electronic : namesWorks digital virtue ∧ namesFruit digital virtue)
    (gloss : ∀ x, namesFruit print x → sought x)
    (love : ∀ x, sought x → loved x) :
    (loved virtue ∧ namesFruit print virtue ∧ namesFruit digital virtue) ∧ print ≠ digital ∧ ¬ (∀ w x, namesFruit w x → ¬ namesWorks w x) := by
  have intrinsic := ambrosian_fruit_argument_reaches_intrinsic_love virtue (namesFruit print) sought loved printed.2 gloss love
  have distinct : print ≠ digital := fun equal => printed.1 (equal ▸ electronic.1)
  exact ⟨⟨intrinsic,printed.2,electronic.2⟩,distinct,fun excluded => excluded digital virtue electronic.2 electronic.1⟩

end Lombard
