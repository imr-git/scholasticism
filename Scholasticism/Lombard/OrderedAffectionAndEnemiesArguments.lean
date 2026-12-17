import Scholasticism.Lombard.TwoCommandsAndNeighborArguments
namespace Lombard

/-- III.29.1. A hierarchy derived from participation in the ultimate good. SCTA pl-l3d29c1-d1e124, pl-l3d29c1-d1e133. -/
theorem sharing_in_the_ultimate_good_gives_the_neighbor_priority_over_a_bodily_good {Object : Type}
    (god neighbor body : Object)
    (shares : Object → Prop)
    (preferred : Object → Object → Prop)
    (participant : shares neighbor)
    (instrument : ¬ shares body)
    (ranking : ∀ x y, shares x → ¬ shares y → preferred x y)
    (supreme : preferred god neighbor)
    (transitive : ∀ x y z, preferred x y → preferred y z → preferred x z) :
    preferred neighbor body ∧ preferred god body := by
  have higher := ranking neighbor body participant instrument
  exact ⟨higher, transitive god neighbor body supreme higher⟩

/-- III.29.2. Common end of beneficence need not imply equal intensity of affection. SCTA pl-l3d29c2-d1e176, pl-l3d29c2-d1e195, pl-l3d29c2-d1e213, pl-l3d29c2-d1e217, pl-l3d29c2-d1e229, pl-l3d29c2-d1e235, pl-l3d29c2-d1e238. -/
theorem wishing_equal_beatitude_does_not_force_equal_intensity_of_affection {Person Good : Type}
    (parent stranger : Person)
    (life : Good)
    (wished : Person → Good)
    (intensity : Person → Nat)
    (toParent : wished parent = life)
    (toOther : wished stranger = life)
    (degree : intensity stranger < intensity parent) :
    wished parent = wished stranger ∧ ¬ (∀ p q, wished p = wished q → intensity p = intensity q) := by
  have same := toOther.trans toParent.symm
  exact ⟨same.symm, fun all => (Nat.ne_of_lt degree) (all stranger parent same)⟩

/-- III.29.2, conclusion. The general command is applied to the enemy under a qualified description. SCTA pl-l3d29c2-d1e272, pl-l3d29c2-d1e278, pl-l3d29c2-d1e297, pl-l3d29c2-d1e303. -/
theorem love_of_an_enemy_as_human_can_coexist_with_rejection_of_the_enemys_fault {Person : Type}
    (enemy : Person)
    (human vicious loveNature rejectFault : Person → Prop)
    (neighbor : human enemy)
    (vice : vicious enemy)
    (precept : ∀ p, human p → loveNature p)
    (right : ∀ p, vicious p → rejectFault p) :
    loveNature enemy ∧ rejectFault enemy := by
  exact ⟨precept enemy neighbor, right enemy vice⟩

/-- III.29.3. Charity can begin before the degree marked by readiness to give one’s life. SCTA pl-l3d29c3-d1e115, pl-l3d29c3-d1e118, pl-l3d29c3-d1e129. -/
theorem the_beginning_of_charity_can_precede_readiness_to_lay_down_ones_life {Stage : Type}
    (beginning : Stage)
    (love perfect ready : Stage → Prop)
    (seed : love beginning)
    (notReady : ¬ ready beginning)
    (measure : ∀ t, perfect t → ready t) :
    love beginning ∧ ¬ (∀ t, love t → perfect t) := by
  exact ⟨seed, fun all => notReady (measure beginning (all beginning seed))⟩

/-- III.30.1. Inclusion under the common precept does not entail perfection of present fulfillment. SCTA pl-l3d30c1-d1e155, pl-l3d30c1-d1e169, pl-l3d30c1-d1e172. -/
theorem a_universal_command_to_love_includes_the_enemy_even_when_few_fulfill_it_perfectly {Person : Type}
    (enemy : Person)
    (neighbor commanded perfectlyLoved : Person → Prop)
    (included : neighbor enemy)
    (precept : ∀ p, neighbor p → commanded p)
    (shortfall : ¬ perfectlyLoved enemy) :
    commanded enemy ∧ ¬ (∀ p, commanded p → perfectlyLoved p) := by
  have obligation := precept enemy included
  exact ⟨obligation, fun all => shortfall (all enemy obligation)⟩

/-- III.30.1. Intensity and extension are independent comparisons in the proposed interpretation. SCTA pl-l3d30c1-d1e115, pl-l3d30c1-d1e118, pl-l3d30c1-d1e121, pl-l3d30c1-d1e149, pl-l3d30c1-d1e152. -/
theorem a_wider_love_can_encompass_an_enemy_without_claiming_that_the_enemy_is_loved_more_intensely {Person : Type}
    (friend enemy : Person)
    (narrow broad : Person → Prop)
    (intensity : Person → Nat)
    (friends : narrow friend)
    (includesFriends : ∀ p, narrow p → broad p)
    (added : broad enemy ∧ ¬ narrow enemy)
    (degree : intensity enemy < intensity friend) :
    (broad friend ∧ broad enemy) ∧ (∃ p, broad p ∧ ¬ narrow p) ∧ intensity enemy < intensity friend := by
  exact ⟨⟨includesFriends friend friends, added.1⟩, ⟨enemy, added⟩, degree⟩

/-- III.29. On the first school’s reading, the parent can receive greater outward honor while the two persons are equally loved in the specified sense. SCTA pl-l3d29c2-d1e143, pl-l3d29c2-d1e146, pl-l3d29c2-d1e155, pl-l3d29c2-d1e198, pl-l3d29c2-d1e210. -/
theorem special_honor_for_parents_does_not_settle_the_disputed_intensity_of_affection {Person : Type}
    (parent stranger : Person)
    (outward affection : Person → Nat)
    (preference : outward stranger < outward parent)
    (parity : affection stranger = affection parent) :
    ¬ (∀ x y, outward x < outward y → affection x < affection y) := by
  intro transfer
  have increase := transfer stranger parent preference
  omega

/-- III.29. Lombard distinguishes knowing the object of an act from knowing its order of precedence. SCTA pl-l3d29c1-d1e115. -/
theorem knowledge_of_which_good_to_do_can_leave_the_order_of_doing_it_unknown {Agent : Type}
    (actor : Agent)
    (knowsGood knowsOrder understandsFully : Agent → Prop)
    (good : knowsGood actor)
    (missing : ¬ knowsOrder actor)
    (full : ∀ p, understandsFully p → knowsOrder p) :
    knowsGood actor ∧ ¬ understandsFully actor ∧ ¬ (∀ p, knowsGood p → understandsFully p) := by
  have limited : ¬ understandsFully actor := fun h => missing (full actor h)
  exact ⟨good, limited, fun all => limited (all actor good)⟩

/-- III.30. Augustine contrasts sincere forgiveness requested by a penitent with perfect active love for someone persisting in enmity. SCTA pl-l3d30c1-d1e121, pl-l3d30c1-d1e172. -/
theorem forgiving_a_repentant_petitioner_can_fulfill_the_prayer_before_love_of_an_active_enemy_is_perfect {Stage : Type}
    (enmity petition : Stage)
    (hostile sincerelyRepents forgivesHeartily keepsPledge : Stage → Prop)
    (perfectEnemyLove : Prop)
    (earlier : hostile enmity)
    (later : sincerelyRepents petition)
    (changed : ∀ t, sincerelyRepents t → ¬ hostile t)
    (forgiven : forgivesHeartily petition)
    (pledge : ∀ t, sincerelyRepents t → forgivesHeartily t → keepsPledge t)
    (imperfect : ¬ perfectEnemyLove) :
    enmity ≠ petition ∧ (keepsPledge petition ∧ ¬ hostile petition) ∧ ¬ ((∃ t, keepsPledge t) → perfectEnemyLove) := by
  have ended := changed petition later
  have promise := pledge petition later forgiven
  exact ⟨fun same => ended (same ▸ earlier), ⟨promise, ended⟩, fun enough => imperfect (enough ⟨petition, promise⟩)⟩

/-- III.29. The proposed precedence of a good stranger appeals to the holier bond of hearts. The ordinary gloss quoted under Bede’s name retains the concrete counterexample to a denial of bodily maternity. SCTA pl-l3d29c2-d1e247, pl-l3d29c2-d1e251, pl-l3d29c2-d1e254, pl-l3d29c2-d1e257. -/
theorem a_spiritual_bond_may_rank_above_a_bodily_bond_without_erasing_the_recognized_maternal_relation {Person Bond : Type}
    (mother disciple : Person)
    (flesh heart : Bond)
    (tied : Person → Bond → Prop)
    (holier : Bond → Bond → Prop)
    (recognizedAsMother spiritualKin : Person → Prop)
    (body : tied mother flesh)
    (discipleship : tied disciple heart)
    (ranking : holier heart flesh)
    (disciples : ∀ p, tied p heart → spiritualKin p)
    (cross : recognizedAsMother mother) :
    spiritualKin disciple ∧ (∃ p, tied p flesh ∧ recognizedAsMother p) ∧ ¬ (holier heart flesh → (∀ p, tied p flesh → ¬ recognizedAsMother p)) := by
  refine ⟨disciples disciple discipleship, ⟨mother, body, cross⟩, ?_⟩
  intro erase
  exact erase ranking mother body cross

/-- III.29. The school of equal inward charity distinguishes a common wish for eternal life from the finite distribution of assistance, reading Galatians 6:10 as an ordered practical charge. SCTA pl-l3d29c2-d1e131, pl-l3d29c2-d1e118, pl-l3d29c2-d1e121. -/
theorem galatians_priority_in_assistance_is_consistent_with_the_same_good_willed_to_everyone {Person Good : Type}
    (member other : Person)
    (beatitude : Good)
    (wishes : Person → Good)
    (aidGiven affection : Person → Nat)
    (everyone : ∀ p, wishes p = beatitude)
    (household : aidGiven other < aidGiven member)
    (equalInward : affection other = affection member) :
    wishes member = wishes other ∧ (∃ p q, aidGiven p < aidGiven q ∧ wishes p = wishes q) ∧ ¬ (∀ p q, aidGiven p < aidGiven q → affection p < affection q) := by
  have boundary := special_honor_for_parents_does_not_settle_the_disputed_intensity_of_affection member other aidGiven affection household equalInward
  have same := (everyone member).trans (everyone other).symm
  exact ⟨same, ⟨other, member, household, same.symm⟩, boundary⟩

/-- III.29. Augustine’s quantitative wording is read by some as equal inward intensity and by others as equality of the good sought or likeness in kind. The approaches agree that God is loved more than self. SCTA pl-l3d29c2-d1e201, pl-l3d29c2-d1e204, pl-l3d29c2-d1e238. -/
theorem the_quantitative_reading_of_love_as_oneself_and_the_reading_by_the_good_willed_have_different_consequences {Person Good : Type}
    (self brother god : Person)
    (life : Good)
    (goodWished : Person → Good)
    (firstReading secondReading : Person → Nat)
    (measure : firstReading brother = firstReading self)
    (above : firstReading self < firstReading god)
    (sameGood : goodWished self = life ∧ goodWished brother = life)
    (order : secondReading brother < secondReading self)
    (supreme : secondReading self < secondReading god) :
    firstReading brother < firstReading god ∧ secondReading brother < secondReading god ∧ goodWished brother = goodWished self ∧ ¬ (∀ p q, goodWished p = goodWished q → secondReading p = secondReading q) ∧ firstReading brother = firstReading self := by
  have second := wishing_equal_beatitude_does_not_force_equal_intensity_of_affection self brother life goodWished secondReading sameGood.1 sameGood.2 order
  exact ⟨measure ▸ above, Nat.lt_trans order supreme, second.1.symm, second.2, measure⟩

/-- III.29. After the fourfold enumeration Lombard expressly leaves open the question of equal affection toward different people. Both can belong to the category beside us even where the good wished is common and affection differs. SCTA pl-l3d29c1-d1e137. -/
theorem the_common_class_of_neighbor_leaves_open_whether_two_neighbors_are_loved_with_equal_affection {Person Good Class : Type}
    (first second : Person)
    (neighborClass : Class)
    (place : Person → Class)
    (life : Good)
    (wished : Person → Good)
    (intensity : Person → Nat)
    (classification : place first = neighborClass ∧ place second = neighborClass)
    (shared : wished first = life ∧ wished second = life)
    (caseOfDifference : intensity second < intensity first) :
    (place first = place second ∧ wished first = wished second) ∧ ¬ (∀ p q, place p = place q → wished p = wished q → intensity p = intensity q) := by
  have ends := wishing_equal_beatitude_does_not_force_equal_intensity_of_affection first second life wished intensity shared.1 shared.2 caseOfDifference
  have beside := classification.1.trans classification.2.symm
  exact ⟨⟨beside, ends.1⟩, fun fix => (Nat.ne_of_lt caseOfDifference) (fix second first beside.symm ends.1.symm)⟩

/-- III.29. The mourning restriction of Ezekiel 44:25 makes a concrete distinction of permitted outward conduct toward kin. An inference to an exact comparative measure of affection is an additional interpretive step. SCTA pl-l3d29c2-d1e161. -/
theorem the_exception_for_mourning_a_relative_gives_a_difference_of_duty_but_requires_an_additional_premise_to_measure_affection {Person : Type}
    (relative other : Person)
    (mayApproach : Person → Prop)
    (outward affection : Person → Nat)
    (kin : mayApproach relative)
    (restriction : ¬ mayApproach other)
    (obligation : outward other < outward relative)
    (equalAffection : affection other = affection relative) :
    (relative ≠ other ∧ mayApproach relative) ∧ ¬ (∀ p q, outward p < outward q → affection p < affection q) := by
  have limit := special_honor_for_parents_does_not_settle_the_disputed_intensity_of_affection relative other outward affection obligation equalAffection
  exact ⟨⟨(fun same => restriction (same ▸ kin)), kin⟩, limit⟩

/-- III.29. The Song gloss headed Ambrose includes a qualification about a good household member and a bad child. It prevents treating an ordinary order of kinship as an unconditional priority covering every case. SCTA pl-l3d29c2-d1e176. -/
theorem the_good_household_member_and_the_bad_child_preclude_an_unconditional_rule_of_kinship_priority {Person : Type}
    (child member : Person)
    (isChild isHousehold good bad : Person → Prop)
    (preferred : Person → Person → Prop)
    (family : isChild child ∧ isHousehold member)
    (standing : bad child ∧ good member)
    (exception : ∀ c h, isChild c → bad c → isHousehold h → good h → preferred h c)
    (asymmetric : ∀ p q, preferred p q → ¬ preferred q p) :
    preferred member child ∧ ¬ preferred child member ∧ ¬ (∀ c h, isChild c → isHousehold h → preferred c h) := by
  have order := exception child member family.1 standing.1 family.2 standing.2
  have reverse := asymmetric member child order
  exact ⟨order, reverse, fun ordinary => reverse (ordinary child member family.1 family.2)⟩

/-- III.29. Origen distinguishes the qualifications attached to the commands about God, neighbor and enemy. Lombard construes the omission of as yourself in the particular command to love enemies without excluding an enemy from the general neighbor command. SCTA pl-l3d29c2-d1e278. -/
theorem the_absence_of_as_yourself_in_the_enemy_precept_does_not_withdraw_the_general_neighbor_precept {Person : Type}
    (enemy : Person)
    (neighbor namedInEnemyPrecept textRepeatsAsSelf mustLoveAsSelf : Person → Prop)
    (included : neighbor enemy)
    (special : namedInEnemyPrecept enemy)
    (omission : ¬ textRepeatsAsSelf enemy)
    (general : ∀ p, neighbor p → mustLoveAsSelf p) :
    (namedInEnemyPrecept enemy ∧ mustLoveAsSelf enemy) ∧ ¬ (∀ p, namedInEnemyPrecept p → ¬ textRepeatsAsSelf p → ¬ mustLoveAsSelf p) := by
  have duty := general enemy included
  exact ⟨⟨special, duty⟩, fun exclude => exclude enemy special omission duty⟩

/-- III.30. The first school distributes command and counsel according to the believer’s grade. It still commands love for a harmless person and forbids hatred of the enemy in the less advanced. SCTA pl-l3d30c1-d1e166. -/
theorem on_the_reported_two_grade_reading_the_positive_duty_of_enemy_love_has_a_narrower_scope_than_the_ban_on_hatred {Disciple Neighbor : Type}
    (beginner mature : Disciple)
    (harmless enemy : Neighbor)
    (perfect : Disciple → Prop)
    (required advised mustNotHate : Disciple → Neighbor → Prop)
    (grades : ¬ perfect beginner ∧ perfect mature)
    (nonhostile : required beginner harmless)
    (gradeRule : ∀ p, required p enemy ↔ perfect p)
    (counsel : ∀ p, ¬ perfect p → advised p enemy)
    (negative : ∀ p, ¬ perfect p → mustNotHate p enemy) :
    (required mature enemy ∧ ¬ required beginner enemy) ∧ (advised beginner enemy ∧ mustNotHate beginner enemy) ∧ (required beginner harmless ∧ harmless ≠ enemy) := by
  have noDuty : ¬ required beginner enemy := fun obligation => grades.1 ((gradeRule beginner).1 obligation)
  exact ⟨⟨(gradeRule mature).2 grades.2,noDuty⟩,⟨counsel beginner grades.1,negative beginner grades.1⟩,nonhostile,fun same => noDuty (same ▸ nonhostile)⟩

/-- III.30. Lombard rejects the proposed restriction by applying the common neighbor rule to the same enemy of a less advanced believer, even in the absence of perfect fulfillment. SCTA pl-l3d30c1-d1e169, pl-l3d30c1-d1e172. -/
theorem on_lombards_reading_an_imperfect_believer_is_still_bound_to_love_an_enemy_as_a_neighbor {Disciple Person : Type}
    (beginner : Disciple)
    (enemy : Person)
    (perfect : Disciple → Prop)
    (neighbor : Person → Prop)
    (required fullyLoves : Disciple → Person → Prop)
    (beginning : ¬ perfect beginner)
    (included : neighbor enemy)
    (general : ∀ d p, neighbor p → required d p)
    (unfinished : ¬ fullyLoves beginner enemy) :
    (required beginner enemy ∧ ¬ fullyLoves beginner enemy) ∧ ¬ (∀ d, required d enemy → perfect d) ∧ ¬ (∀ p, required beginner p → fullyLoves beginner p) := by
  have positive := a_universal_command_to_love_includes_the_enemy_even_when_few_fulfill_it_perfectly enemy neighbor (required beginner) (fullyLoves beginner) included (general beginner) unfinished
  exact ⟨⟨positive.1,unfinished⟩,fun grade => beginning (grade beginner positive.1),positive.2⟩

/-- III.30. Lombard’s puzzle joins the remission promised to an adult who forgives a repentant debtor with the necessity of charity. Treating lack of perfected love as lack of all love would produce an additional and disputed inference. SCTA pl-l3d30c1-d1e155. -/
theorem remission_in_the_adult_petitioner_exposes_the_conflict_only_if_the_enchiridion_denies_even_initial_enemy_love {Person : Type}
    (petitioner enemy : Person)
    (adult pardoned charity : Person → Prop)
    (loves fullyLoves : Person → Person → Prop)
    (age : adult petitioner)
    (prayer : pardoned petitioner)
    (necessity : ∀ p, adult p → pardoned p → charity p)
    (imperfect : ¬ fullyLoves petitioner enemy) :
    (charity petitioner ∧ ¬ fullyLoves petitioner enemy) ∧ ¬ (∀ p, charity p → fullyLoves p enemy) ∧ ((∀ p, ¬ fullyLoves p enemy → ¬ loves p enemy) → (∃ p, charity p ∧ ¬ loves p enemy)) := by
  have hasCharity := necessity petitioner age prayer
  exact ⟨⟨hasCharity,imperfect⟩,fun all => imperfect (all petitioner hasCharity),fun unqualified => ⟨petitioner,hasCharity,unqualified petitioner imperfect⟩⟩

/-- III.30. Augustine’s second test at Enchiridion 74 concerns refusal of forgiveness to a sincerely repentant petitioner. It has a different consequence from the incomplete love described in the preceding test. SCTA pl-l3d30c1-d1e121. -/
theorem the_refusal_to_release_a_repentant_debtor_defeats_the_petition_on_its_own_stated_terms {Person : Type}
    (creditor debtor : Person)
    (requests remissionGiven : Person → Person → Prop)
    (repents receivesPardon : Person → Prop)
    (intercession : requests debtor creditor)
    (sincerity : repents debtor)
    (refusal : ¬ remissionGiven creditor debtor)
    (condition : ∀ p q, receivesPardon p → requests q p → repents q → remissionGiven p q) :
    ¬ receivesPardon creditor ∧ ¬ (∀ p q, requests q p → repents q → receivesPardon p) := by
  have excluded : ¬ receivesPardon creditor := fun granted => refusal (condition creditor debtor granted intercession sincerity)
  exact ⟨excluded,fun unconditional => excluded (unconditional creditor debtor intercession sincerity)⟩

/-- III.30. Augustine places every believer under the obligation to tend toward perfect love. An obligation of pursuit and a report that its habitual exercise is rare have different truth conditions. SCTA pl-l3d30c1-d1e121, pl-l3d30c1-d1e172. -/
theorem enemy_love_is_the_end_to_which_every_believer_is_to_tend_even_when_few_attain_its_perfect_exercise {Person : Type}
    (faithful : Person)
    (believes shouldPursue accomplished : Person → Prop)
    (disciple : believes faithful)
    (goal : ∀ p, believes p → shouldPursue p)
    (progress : ¬ accomplished faithful) :
    (shouldPursue faithful ∧ ¬ accomplished faithful) ∧ ¬ (∀ p, shouldPursue p → accomplished p) ∧ ¬ (∀ p, ¬ accomplished p → ¬ shouldPursue p) := by
  have obliged := goal faithful disciple
  exact ⟨⟨obliged,progress⟩,fun all => progress (all faithful obliged),fun exempt => exempt faithful progress obliged⟩

/-- III.29. The purpose of making enemies friends differs from their already reciprocating the love shown to them. The longer reading also distinguishes someone beloved from someone who loves in return. SCTA pl-l3d29c3-d1e129. -/
theorem the_friendship_sought_by_the_gift_can_begin_after_the_giver_already_loves_the_recipient {Time : Type}
    (before after : Time)
    (loved sinful hostile reconciled receivesGift returnsLove intendsFriendship : Time → Prop)
    (abiding : ∀ t, loved t)
    (oldFault : sinful before)
    (enmity : ∀ t, sinful t → hostile t)
    (newPeace : reconciled after)
    (restored : ∀ t, reconciled t → ¬ hostile t)
    (death : receivesGift before)
    (incompatible : ∀ t, hostile t → ¬ returnsLove t)
    (endOfGift : ∀ t, receivesGift t → hostile t → intendsFriendship t)
    (response : ∀ t, reconciled t → returnsLove t) :
    (receivesGift before ∧ intendsFriendship before ∧ loved before ∧ ¬ returnsLove before) ∧ (returnsLove after ∧ loved after) ∧ ¬ (∀ t, intendsFriendship t → returnsLove t) := by
  have earlier := giving_ones_life_for_a_person_still_hostile_excludes_a_restriction_to_persons_already_friendly before after loved sinful hostile reconciled receivesGift abiding oldFault enmity newPeace restored death
  have purpose := endOfGift before earlier.1.1 earlier.1.2.2
  have lack := incompatible before earlier.1.2.2
  exact ⟨⟨earlier.1.1,purpose,earlier.1.2.1,lack⟩,⟨response after newPeace,earlier.2.1.1⟩,fun now => lack (now before purpose)⟩

/-- III.29. The Master places the comparison of greater and less in the work of love. The order of goods permits bodily risk for the neighbor. Aquinas spells out the difference between the bodily life which may be given and spiritual life which one must preserve. SCTA pl-l3d29c3-d1e129. -/
theorem the_greatest_bodily_gift_is_maximal_among_the_goods_one_may_expose_for_a_neighbors_sake {Object Act : Type}
    (god neighbor body : Object)
    (gift : Act)
    (shares : Object → Prop)
    (preferred : Object → Object → Prop)
    (loss : Act → Nat)
    (admissible losesSoul : Act → Prop)
    (participant : shares neighbor)
    (instrument : ¬ shares body)
    (ranking : ∀ x y, shares x → ¬ shares y → preferred x y)
    (supreme : preferred god neighbor)
    (transitive : ∀ x y z, preferred x y → preferred y z → preferred x z)
    (offer : admissible gift)
    (order : ∀ x, loss gift < loss x → losesSoul x)
    (limit : ∀ x, admissible x → ¬ losesSoul x) :
    preferred neighbor body ∧ admissible gift ∧ (∀ x, admissible x → loss x ≤ loss gift) ∧ ¬ (∃ x, admissible x ∧ loss gift < loss x) := by
  have placement := sharing_in_the_ultimate_good_gives_the_neighbor_priority_over_a_bodily_good god neighbor body shares preferred participant instrument ranking supreme transitive
  have upper : ∀ x, admissible x → loss x ≤ loss gift := by
    intro x permitted
    exact Nat.le_of_not_gt (fun greater => limit x permitted (order x greater))
  refine ⟨placement.1,offer,upper,?_⟩
  rintro ⟨x,permitted,greater⟩
  exact (Nat.not_lt_of_ge (upper x permitted)) greater

/-- III.29. In the Pauline sentence shortened by the Master, necessity for the church supplies the reason for willing to remain, even when departure to Christ is personally desired and one would die for the same people. SCTA pl-l3d29c3-d1e118. -/
theorem pauls_willingness_to_remain_for_the_church_can_express_the_love_that_makes_him_ready_to_die {Person : Type}
    (paul : Person)
    (desiresDeparture readyToDie neededByOthers choosesToRemain demandsImmediateDeparture : Person → Prop)
    (desire : desiresDeparture paul)
    (devotion : readyToDie paul)
    (need : neededByOthers paul)
    (service : ∀ p, readyToDie p → neededByOthers p → choosesToRemain p)
    (contrary : ∀ p, choosesToRemain p → ¬ demandsImmediateDeparture p) :
    (desiresDeparture paul ∧ readyToDie paul ∧ choosesToRemain paul) ∧ ¬ (∀ p, desiresDeparture p → demandsImmediateDeparture p) ∧ ¬ (∀ p, readyToDie p → ¬ choosesToRemain p) := by
  have stays := service paul devotion need
  exact ⟨⟨desire,devotion,stays⟩,fun always => contrary paul stays (always paul desire),fun never => never paul devotion stays⟩

/-- III.29. The question compares a wrongdoing relative and a good person unrelated by blood. The proposed reply invokes the bond of charity as a ranking criterion. Lombard reserves a full judgment at d1e269. SCTA pl-l3d29c2-d1e244, pl-l3d29c2-d1e247, pl-l3d29c2-d1e251, pl-l3d29c2-d1e254. -/
theorem the_two_bonds_in_the_case_of_the_good_stranger_and_the_wrongdoing_relative_supply_opposite_rankings_until_a_criterion_is_fixed {Person : Type}
    (relative stranger : Person)
    (kinOf goodInCharity : Person → Prop)
    (byBlood byCharity : Person → Person → Prop)
    (family : kinOf relative ∧ ¬ kinOf stranger)
    (conduct : goodInCharity stranger ∧ ¬ goodInCharity relative)
    (bloodRule : ∀ p q, kinOf p → ¬ kinOf q → byBlood p q)
    (heartRule : ∀ p q, goodInCharity p → ¬ goodInCharity q → byCharity p q)
    (asymmetric : ∀ p q, byCharity p q → ¬ byCharity q p) :
    (byBlood relative stranger ∧ byCharity stranger relative) ∧ relative ≠ stranger ∧ ¬ (∀ p q, byBlood p q → byCharity p q) := by
  have blood := bloodRule relative stranger family.1 family.2
  have heart := heartRule stranger relative conduct.1 conduct.2
  exact ⟨⟨blood,heart⟩,fun eq => family.2 (eq ▸ family.1),fun all => asymmetric stranger relative heart (all relative stranger blood)⟩

/-- III.29. The ordinary gloss on Luke 8:20–21 links the comparison of the two bonds to the mother recognized at the cross. Ambrose VI.36–38 supplies the distinct claims about spiritual priority, filial service and a real mother. SCTA pl-l3d29c2-d1e257. -/
theorem spiritual_kinship_can_be_affirmed_of_a_disciple_while_recognition_at_the_cross_preserves_the_obligation_toward_christs_mother {Person Bond : Type}
    (mother disciple : Person)
    (flesh heart : Bond)
    (tied : Person → Bond → Prop)
    (holier : Bond → Bond → Prop)
    (recognizedAsMother spiritualKin owedHonor : Person → Prop)
    (body : tied mother flesh)
    (discipleship : tied disciple heart)
    (ranking : holier heart flesh)
    (disciples : ∀ p, tied p heart → spiritualKin p)
    (cross : recognizedAsMother mother)
    (command : ∀ p, recognizedAsMother p → owedHonor p) :
    (spiritualKin disciple ∧ owedHonor mother) ∧ (∃ p, tied p flesh ∧ recognizedAsMother p) ∧ ¬ (holier heart flesh → ∀ p, tied p flesh → ¬ owedHonor p) := by
  have kin := a_spiritual_bond_may_rank_above_a_bodily_bond_without_erasing_the_recognized_maternal_relation mother disciple flesh heart tied holier recognizedAsMother spiritualKin body discipleship ranking disciples cross
  obtain ⟨w,blood,known⟩ := kin.2.1
  exact ⟨⟨kin.1,command mother cross⟩,⟨w,blood,known⟩,fun cancel => cancel ranking w blood (command w known)⟩

/-- III.29. The Apostolic wish in 1 Corinthians 7:7 is used of seeking others’ perfection. In the Master’s Pauline commentary it concerns continence, and the adjoining division of gifts qualifies its application. SCTA pl-l3d29c2-d1e217. -/
theorem the_apostles_wish_of_a_common_perfection_need_not_assign_the_same_present_gift_or_the_same_intensity_of_affection_to_everyone {Person Good Gift : Type}
    (relative stranger : Person)
    (beatitude : Good)
    (wished : Person → Good)
    (intensity : Person → Nat)
    (gift : Person → Gift)
    (one : wished relative = beatitude)
    (other : wished stranger = beatitude)
    (warmth : intensity stranger < intensity relative)
    (distribution : gift relative ≠ gift stranger) :
    (wished relative = wished stranger ∧ gift relative ≠ gift stranger) ∧ ¬ (∀ p q, wished p = wished q → intensity p = intensity q) ∧ ¬ (∀ p q, wished p = wished q → gift p = gift q) := by
  have ends := wishing_equal_beatitude_does_not_force_equal_intensity_of_affection relative stranger beatitude wished intensity one other warmth
  exact ⟨⟨ends.1,distribution⟩,ends.2,fun all => distribution (all relative stranger ends.1)⟩

end Lombard
