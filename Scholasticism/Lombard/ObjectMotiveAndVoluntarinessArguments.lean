import Scholasticism.Lombard.EndsAndElicitedActsArguments
namespace Lombard

/-- II.40, single chapter §§8–10. SCTA pl-l2d40c1-d1e143, pl-l2d40c1-d1e146. Augustine distinguishes comparative gravity from classification as theft. -/
theorem a_less_grave_theft_can_remain_wrong_when_compared_with_a_more_grave_theft {Act : Type}
    (merciful covetous : Act)
    (theft wrong : Act → Prop)
    (gravity : Act → Nat)
    (taking : theft merciful ∧ theft covetous)
    (prohibited : ∀ a, theft a → wrong a)
    (ordering : gravity merciful < gravity covetous) :
    (wrong merciful ∧ wrong covetous) ∧ ¬ (∀ x y, gravity x < gravity y → ¬ wrong x) := by
  have lesser := prohibited merciful taking.1
  have greater := prohibited covetous taking.2
  exact ⟨⟨lesser, greater⟩, fun rule => rule merciful covetous ordering lesser⟩

/-- II.40, single chapter §§5–12. SCTA pl-l2d40c1-d1e146, pl-l2d40c1-d1e149, pl-l2d40c1-d1e154, pl-l2d40c1-d1e157. A disallowed object blocks good performance despite the further end proposed. -/
theorem good_performance_requires_more_than_a_worthy_further_end {Act : Type}
    (deed : Act)
    (worthyEnd permitted wellDone : Act → Prop)
    (aim : worthyEnd deed)
    (forbidden : ¬ permitted deed)
    (conditions : ∀ a, wellDone a → permitted a ∧ worthyEnd a) :
    (∀ a, wellDone a → worthyEnd a) ∧ ¬ (∀ a, worthyEnd a → wellDone a) := by
  exact ⟨fun a h => (conditions a h).2, fun sufficient => forbidden (conditions deed (sufficient deed aim)).1⟩

/-- II.41.1–2. SCTA pl-l2d41c1-d1e108, pl-l2d41c1-d1e111, pl-l2d41c1-d1e128, pl-l2d41c1-d1e131, pl-l2d41c1-d1e134, pl-l2d41c2-d1e105. On the second reading, benefit and meritorious intention are predicates with different ranges. -/
theorem a_useful_work_without_the_required_intention_is_not_thereby_meritorious {Act : Type}
    (relief : Act)
    (meetsNeed useful faithDirected meritsLife : Act → Prop)
    (neighbor : meetsNeed relief)
    (benefit : ∀ a, meetsNeed a → useful a)
    (absence : ¬ faithDirected relief)
    (reward : ∀ a, meritsLife a → faithDirected a) :
    useful relief ∧ ¬ (∀ a, useful a → meritsLife a) := by
  have service := benefit relief neighbor
  exact ⟨service, fun all => absence (reward relief (all relief service))⟩

/-- II.41.3–5. SCTA pl-l2d41c3-d1e108, pl-l2d41c3-d1e111, pl-l2d41c3-d1e114, pl-l2d41c3-d1e120, pl-l2d41c3-d1e123. The author distinguishes voluntariness in an antecedent act from present volition of its penal consequence. -/
theorem voluntariness_at_the_origin_need_not_be_a_current_choice_of_every_sufferer {Event : Type}
    (first later : Event)
    (voluntary penalty : Event → Prop)
    (fromFault : Event → Event → Prop)
    (initial : voluntary first)
    (consequence : penalty later)
    (source : fromFault later first)
    (unwanted : ¬ voluntary later) :
    (∃ e, voluntary e ∧ fromFault later e) ∧ ¬ (∀ e, penalty e → voluntary e) := by
  exact ⟨⟨first, initial, source⟩, fun all => unwanted (all later consequence)⟩

/-- II.41.5–6. SCTA pl-l2d41c3-d1e126, pl-l2d41c3-d1e129, pl-l2d41c4-d1e108, pl-l2d41c4-d1e111, pl-l2d41c4-d1e114. An unchosen available blameless refusal excludes necessity of yielding and leaves the choice imputable. -/
theorem a_person_who_can_resist_without_fault_is_not_compelled_to_yield {Person : Type}
    (agent : Person)
    (canRefuse forcedYields yields willing : Person → Prop)
    (alternative : canRefuse agent)
    (compulsion : ∀ p, forcedYields p → ¬ canRefuse p)
    (concession : yields agent)
    (unforced : ∀ p, yields p → ¬ forcedYields p → willing p) :
    ¬ forcedYields agent ∧ willing agent := by
  have free : ¬ forcedYields agent := fun forced => compulsion agent forced alternative
  exact ⟨free, unforced agent concession free⟩

/-- II.41, SCTA pl-l2d41c1-d1e121. The first account infers from no pleasing God without faith that no faithless work is good in its full sense. -/
theorem the_strict_account_excludes_a_well_performed_command_without_faith {Act : Type}
    (pleasesGod fullyGood fromFaith : Act → Prop)
    (approval : ∀ a, fullyGood a → pleasesGod a)
    (necessary : ∀ a, pleasesGod a → fromFaith a) :
    ∀ a, ¬ fromFaith a → ¬ fullyGood a := by
  exact fun a without good => without (necessary a (approval a good))

/-- II.40 c.1 §7. Augustine’s almsgiving example distinguishes neutral act-kinds from the subsequent examples of intrinsically unlawful deeds. SCTA pl-l2d40c1-d1e137. -/
theorem the_same_kind_of_almsgiving_can_be_good_from_mercy_or_corrupt_from_vainglory {Act Kind : Type}
    (merciful vainglorious : Act)
    (almsgiving : Kind)
    (kind : Act → Kind)
    (rightlyDone : Act → Prop)
    (firstKind : kind merciful = almsgiving)
    (secondKind : kind vainglorious = almsgiving)
    (mercy : rightlyDone merciful)
    (boast : ¬ rightlyDone vainglorious) :
    (∃ a b, kind a = kind b ∧ rightlyDone a ∧ ¬ rightlyDone b) ∧ ¬ (∀ a b, kind a = kind b → (rightlyDone a ↔ rightlyDone b)) := by
  have same := firstKind.trans secondKind.symm
  exact ⟨⟨merciful, vainglorious, same, mercy, boast⟩, fun uniform => boast ((uniform merciful vainglorious same).1 mercy)⟩

/-- II.40. Augustine’s reading of Psalm 31 compares energetic outward performance with a swift course off the road. SCTA pl-l2d40c1-d1e118. -/
theorem the_swiftness_of_an_undirected_course_cannot_supply_the_intention_required_for_a_good_work {Work : Type}
    (swift : Work)
    (energetic faithDirected rightlyIntended goodInThisSense : Work → Prop)
    (vigour : energetic swift)
    (offCourse : ¬ faithDirected swift)
    (intention : ∀ w, goodInThisSense w → rightlyIntended w)
    (direction : ∀ w, rightlyIntended w → faithDirected w) :
    (¬ rightlyIntended swift ∧ ¬ goodInThisSense swift) ∧ ¬ (∀ w, energetic w → goodInThisSense w) := by
  have missing : ¬ rightlyIntended swift := fun h => offCourse (direction swift h)
  have fails : ¬ goodInThisSense swift := fun h => missing (intention swift h)
  exact ⟨⟨missing, fails⟩, fun test => fails (test swift vigour)⟩

/-- II.40. The opening grants to some authors that every act insofar as it is has a good of existence. It also admits deeds simply evil. Together these claims distinguish a real act from one well done or due a reward. SCTA pl-l2d40c1-d1e111. -/
theorem a_deed_can_have_the_goodness_of_being_without_being_good_without_qualification_or_due_a_reward {Act : Type}
    (offense : Act)
    (existsAsAct goodAsBeing goodSimply deservingReward : Act → Prop)
    (occurs : existsAsAct offense)
    (being : ∀ a, existsAsAct a → goodAsBeing a)
    (wrong : ¬ goodSimply offense)
    (reward : ∀ a, deservingReward a → goodSimply a) :
    (goodAsBeing offense ∧ ¬ deservingReward offense) ∧ ¬ (∀ a, goodAsBeing a → goodSimply a) ∧ ¬ (∀ a, goodAsBeing a → deservingReward a) := by
  have reality := being offense occurs
  have unearned : ¬ deservingReward offense := fun h => wrong (reward offense h)
  exact ⟨⟨reality, unearned⟩, fun all => wrong (all offense reality), fun all => unearned (all offense reality)⟩

/-- II.40. Ambrose illustrates affect naming the deed by a gift for display and the loss of perfected liberality. The same outward gift can express a different aim and receive a different assessment. SCTA pl-l2d40c1-d1e114. -/
theorem two_alike_gifts_from_different_affects_need_not_share_the_perfection_of_liberality {Act Appearance Aim : Type}
    (quiet showy : Act)
    (outward : Act → Appearance)
    (aim : Act → Aim)
    (fellowFeeling applause : Aim)
    (liberal : Act → Prop)
    (equalAppearance : outward quiet = outward showy)
    (compassion : aim quiet = fellowFeeling)
    (display : aim showy = applause)
    (distinct : fellowFeeling ≠ applause)
    (perfect : liberal quiet)
    (condition : ∀ a, liberal a → aim a ≠ applause) :
    (quiet ≠ showy ∧ ¬ (∃ judge : Appearance → Aim, ∀ a, judge (outward a) = aim a)) ∧ (liberal quiet ∧ ¬ liberal showy) := by
  have different : aim quiet ≠ aim showy := fun same => distinct (compassion.symm.trans (same.trans display))
  have hidden := the_visible_work_does_not_determine_the_hidden_aim_toward_which_the_agent_directs_it quiet showy outward aim equalAppearance different
  exact ⟨hidden, perfect, fun candidate => condition showy candidate display⟩

/-- II.40. Matthew 7.17–18 is read of the will as tree and its actions as fruit. The parallel gloss tests change of will in Paul, who goes from persecutor to apostle without receiving a different nature. SCTA pl-l2d40c1-d1e123. -/
theorem the_gospel_tree_can_change_with_the_will_while_the_nature_bearing_both_acts_remains_the_same {Stage Nature Act : Type}
    (earlier later : Stage)
    (persecuting preaching : Act)
    (natureAt : Stage → Nature)
    (goodWill : Stage → Prop)
    (issuedFrom : Act → Stage → Prop)
    (goodFruit : Act → Prop)
    (sameNature : natureAt earlier = natureAt later)
    (conversion : ¬ goodWill earlier ∧ goodWill later)
    (fruits : issuedFrom persecuting earlier ∧ issuedFrom preaching later)
    (goodTree : ∀ w t, issuedFrom w t → goodWill t → goodFruit w)
    (badTree : ∀ w t, issuedFrom w t → ¬ goodWill t → ¬ goodFruit w) :
    (¬ goodFruit persecuting ∧ goodFruit preaching) ∧ ¬ (∃ classify : Nature → Prop, ∀ t, goodWill t ↔ classify (natureAt t)) := by
  have bad := badTree persecuting earlier fruits.1 conversion.1
  have good := goodTree preaching later fruits.2 conversion.2
  refine ⟨⟨bad, good⟩, ?_⟩
  rintro ⟨classify, account⟩
  have laterClass := (account later).1 conversion.2
  exact conversion.1 ((account earlier).2 (sameNature.symm ▸ laterClass))

/-- II.40. The second position appeals to doing something good unwillingly. Augustine speaks of being compelled to learn as a boy in Confessions I.12.19. The outward good and the manner of doing it have different conditions. SCTA pl-l2d40c1-d1e129. -/
theorem the_unwilling_pupils_learning_can_be_a_good_thing_without_being_well_done_by_the_pupil {Act : Type}
    (study : Act)
    (usefulTakenInItself compelled willing wellDone : Act → Prop)
    (benefit : usefulTakenInItself study)
    (discipline : compelled study)
    (reluctance : ∀ a, compelled a → ¬ willing a)
    (manner : ∀ a, wellDone a → willing a) :
    (usefulTakenInItself study ∧ ¬ wellDone study) ∧ ¬ (∀ a, usefulTakenInItself a → wellDone a) := by
  have reluctant := reluctance study discipline
  have failed : ¬ wellDone study := fun good => reluctant (manner study good)
  exact ⟨⟨benefit, failed⟩, fun all => failed (all study benefit)⟩

/-- II.40. A universal permission to perform any kind under a good intention contradicts an intrinsic prohibition as soon as a token with that kind and a good intention is supposed possible. SCTA pl-l2d40c1-d1e126. -/
theorem indifference_of_every_kind_would_require_a_good_token_of_what_the_other_account_calls_intrinsically_wrong {Kind Act : Type}
    (forgery : Kind)
    (kindOf : Act → Kind)
    (goodAim wellDone : Act → Prop)
    (realizable : ∀ k, ∃ a, kindOf a = k ∧ goodAim a)
    (intrinsic : ∀ a, kindOf a = forgery → ¬ wellDone a) :
    (∃ a, kindOf a = forgery ∧ goodAim a ∧ ¬ wellDone a) ∧ ¬ (∀ a, goodAim a → wellDone a) := by
  obtain ⟨act, ofKind, proposed⟩ := realizable forgery
  have wrong := intrinsic act ofKind
  exact ⟨⟨act, ofKind, proposed, wrong⟩, fun all => wrong (all act proposed)⟩

/-- II.40. Augustine says justice punishes the person who forges a will to favor a more generous heir. The general argument from an apparent benefit to permission fails, and just punishment excludes deserved praise for that very deed. SCTA pl-l2d40c1-d1e137. -/
theorem an_apparently_worthy_use_of_a_forged_will_cannot_make_the_forgery_just_or_meritorious {Act : Type}
    (forgery : Act)
    (forbiddenByObject apparentBenefit permitted justlyPunished deservesPraise : Act → Prop)
    (falseWill : forbiddenByObject forgery)
    (alms : apparentBenefit forgery)
    (standard : ∀ a, forbiddenByObject a → ¬ permitted a)
    (sentence : justlyPunished forgery)
    (justice : ∀ a, justlyPunished a → ¬ deservesPraise a) :
    ¬ (∀ a, apparentBenefit a → permitted a) ∧ (apparentBenefit forgery ∧ ¬ permitted forgery ∧ ¬ deservesPraise forgery) := by
  have limit := a_proposed_good_end_does_not_permit_every_act forgery forbiddenByObject apparentBenefit permitted falseWill alms standard
  exact ⟨limit, alms, standard forgery falseWill, justice forgery sentence⟩

/-- II.40. The final school qualifies the end by the way it is to be realized. A rescue considered generally may be a good while a rescue through the prohibited deed is only an apparently good plan. It appeals to quasi and velut in Augustine. SCTA pl-l2d40c1-d1e160. -/
theorem a_rescue_and_a_rescue_by_these_means_receive_different_assessments_in_the_reported_account_of_the_end {Plan End : Type}
    (lawful illicit : Plan)
    (rescue : End)
    (result : Plan → End)
    (worthy : End → Prop)
    (allowedMeans goodPlan : Plan → Prop)
    (one : result lawful = rescue)
    (two : result illicit = rescue)
    (life : worthy rescue)
    (choices : allowedMeans lawful ∧ ¬ allowedMeans illicit)
    (full : ∀ p, goodPlan p ↔ worthy (result p) ∧ allowedMeans p) :
    (goodPlan lawful ∧ ¬ goodPlan illicit) ∧ worthy (result illicit) ∧ ¬ (∃ assess : End → Prop, ∀ p, goodPlan p ↔ assess (result p)) := by
  have permitted := (full lawful).2 ⟨one.symm ▸ life, choices.1⟩
  have refused : ¬ goodPlan illicit := fun h => choices.2 ((full illicit).1 h).2
  refine ⟨⟨permitted, refused⟩, two.symm ▸ life, ?_⟩
  rintro ⟨assess, alone⟩
  have same := one.trans two.symm
  exact refused ((alone illicit).2 (same ▸ (alone lawful).1 permitted))

/-- II.41. Prosper 106 supplies the maxim quoted in the Sentences. In the Master’s Romans gloss, a convert eats a food he thinks forbidden, so an operation described as unfaithful does not by itself settle the eater’s profession. SCTA pl-l2d41c1-d1e114. -/
theorem the_converted_eater_in_the_pauline_gloss_distinguishes_a_profession_of_faith_from_acting_in_accord_with_ones_judgment {Person Act : Type}
    (convert : Person)
    (meal : Act)
    (professes : Person → Prop)
    (judgesForbidden performs actsAgainstJudgment actsUnfaithfully : Person → Act → Prop)
    (profession : professes convert)
    (doubt : judgesForbidden convert meal)
    (eating : performs convert meal)
    (conscience : ∀ p x, judgesForbidden p x → performs p x → actsAgainstJudgment p x)
    (gloss : ∀ p x, actsAgainstJudgment p x → actsUnfaithfully p x) :
    (professes convert ∧ actsAgainstJudgment convert meal ∧ actsUnfaithfully convert meal) ∧ ¬ (∀ p x, actsUnfaithfully p x → ¬ professes p) ∧ ¬ (∀ p, professes p → ∀ x, performs p x → ¬ actsAgainstJudgment p x) := by
  have against := conscience convert meal doubt eating
  have manner := gloss convert meal against
  exact ⟨⟨profession,against,manner⟩,fun all => all convert meal manner profession,fun all => all convert profession meal eating against⟩

/-- II.41. The gloss reads the one point in James 2:10 as charity, the root of the precepts. Augustine examines the rich and poor guests and distinguishes offending the common root from committing each forbidden deed. SCTA pl-l2d41c1-d1e118. -/
theorem the_common_root_of_the_commandments_does_not_make_every_particular_transgression_the_act_of_the_same_offender {Person Deed : Type}
    (judge : Person)
    (preference murder : Deed)
    (commits : Person → Deed → Prop)
    (opposesLove : Deed → Prop)
    (offendsRoot answerableToWhole : Person → Prop)
    (seating : commits judge preference)
    (partiality : opposesLove preference)
    (root : ∀ p x, commits p x → opposesLove x → offendsRoot p)
    (james : ∀ p, offendsRoot p → answerableToWhole p)
    (spared : ¬ commits judge murder) :
    (offendsRoot judge ∧ answerableToWhole judge ∧ preference ≠ murder) ∧ ¬ (∀ p, answerableToWhole p → ∀ x, commits p x) := by
  have against := root judge preference seating partiality
  have liable := james judge against
  exact ⟨⟨against,liable,fun eq => spared (eq ▸ seating)⟩,fun all => spared (all judge liable murder)⟩

/-- II.41. Augustine on Galatians 6:13 identifies the moral precepts and hope of eternal goods through faith. The first party separately invokes Hebrews 11:6 to argue about acts that are good without qualification. SCTA pl-l2d41c1-d1e121. -/
theorem outward_observance_in_galatians_does_not_establish_the_hope_required_for_fulfilling_the_moral_law {Act : Type}
    (observance : Act)
    (outward fullLaw charity hopeOfEternalGoods fullyGood pleasesGod fromFaith : Act → Prop)
    (rite : outward observance)
    (withoutFaith : ¬ fromFaith observance)
    (hopeNeedsFaith : ∀ x, hopeOfEternalGoods x → fromFaith x)
    (keeping : ∀ x, fullLaw x → charity x ∧ hopeOfEternalGoods x)
    (approval : ∀ x, fullyGood x → pleasesGod x)
    (necessary : ∀ x, pleasesGod x → fromFaith x) :
    (outward observance ∧ ¬ hopeOfEternalGoods observance ∧ ¬ fullLaw observance ∧ ¬ fullyGood observance) ∧ ¬ (∀ x, outward x → fullLaw x) := by
  have noHope : ¬ hopeOfEternalGoods observance := fun h => withoutFaith (hopeNeedsFaith observance h)
  have noFull : ¬ fullLaw observance := fun h => noHope (keeping observance h).2
  have verdict := the_strict_account_excludes_a_well_performed_command_without_faith pleasesGod fullyGood fromFaith approval necessary observance withoutFaith
  exact ⟨⟨rite,noHope,noFull,verdict⟩,fun rule => noFull (rule observance rite)⟩

/-- II.41. The first school resolves Augustine’s reluctant good and the nest image by distinguishing actual disposition from the kind of work and its possible right performance. SCTA pl-l2d41c1-d1e128. SCTA pl-l2d41c1-d1e131. -/
theorem the_strict_school_allows_the_kind_of_deed_and_its_performance_under_another_disposition_to_be_good {Act Kind : Type}
    (fearful willing : Act)
    (alms : Kind)
    (kindOf : Act → Kind)
    (goodKind : Kind → Prop)
    (rightDisposition doneWell : Act → Prop)
    (one : kindOf fearful = alms)
    (two : kindOf willing = alms)
    (kindGood : goodKind alms)
    (fear : ¬ rightDisposition fearful)
    (required : ∀ x, doneWell x → rightDisposition x)
    (free : doneWell willing) :
    (goodKind (kindOf fearful) ∧ ¬ doneWell fearful) ∧ (kindOf willing = kindOf fearful ∧ doneWell willing) ∧ ¬ (∀ x y, kindOf x = kindOf y → doneWell x → doneWell y) := by
  have same : kindOf willing = kindOf fearful := two.trans one.symm
  have failed : ¬ doneWell fearful := fun h => fear (required fearful h)
  exact ⟨⟨one.symm ▸ kindGood,failed⟩,⟨same,free⟩,fun all => failed (all willing fearful same free)⟩

/-- II.41. The other school allows the good of the work of relief and the natural pity which moves it in both of Lombard’s cases. The separate condition for reward for life restricts that further predication. SCTA pl-l2d41c1-d1e134. SCTA pl-l2d41c2-d1e105. -/
theorem natural_pity_can_produce_the_good_of_assisting_the_neighbor_under_different_professions_without_proving_merit_for_life {Person Act : Type}
    (first second : Person)
    (gift1 gift2 : Act)
    (professes : Person → Prop)
    (pityMoves : Person → Act → Prop)
    (relieves useful goodWill faithDirected meritsLife : Act → Prop)
    (firstProfession : ¬ professes first)
    (secondProfession : professes second)
    (firstMotive : pityMoves first gift1)
    (secondMotive : pityMoves second gift2)
    (effect : ∀ p x, pityMoves p x → relieves x ∧ goodWill x)
    (benefit : ∀ x, relieves x → useful x)
    (absence : ¬ faithDirected gift1)
    (reward : ∀ x, meritsLife x → faithDirected x) :
    (first ≠ second ∧ useful gift1 ∧ goodWill gift1 ∧ useful gift2 ∧ goodWill gift2) ∧ ¬ meritsLife gift1 ∧ ¬ (∀ x, useful x → meritsLife x) := by
  have one := effect first gift1 firstMotive
  have two := effect second gift2 secondMotive
  have scope := a_useful_work_without_the_required_intention_is_not_thereby_meritorious gift1 relieves useful faithDirected meritsLife one.1 benefit absence reward
  have different : first ≠ second := fun eq => firstProfession (eq.symm ▸ secondProfession)
  exact ⟨⟨different,scope.1,one.2,benefit gift2 two.1,two.2⟩,fun h => absence (reward gift1 h),scope.2⟩

/-- II.41. The apparently contrary testimony of Romans 7 concerns an act Paul does not will. The first fault which incurred condemnation is the primary referent of the early maxim. SCTA pl-l2d41c3-d1e120. -/
theorem the_act_unwanted_in_romans_can_follow_a_voluntary_first_fault_without_that_first_fault_being_the_unwanted_act {Event : Type}
    (first later : Event)
    (willed penalty performed : Event → Prop)
    (fromFault : Event → Event → Prop)
    (original : willed first)
    (penal : penalty later)
    (source : fromFault later first)
    (unwanted : ¬ willed later)
    (pauline : performed later) :
    (performed later ∧ ¬ willed later ∧ later ≠ first) ∧ (∃ e, willed e ∧ fromFault later e) ∧ ¬ (∀ e, penalty e → willed e) := by
  have earlier := voluntariness_at_the_origin_need_not_be_a_current_choice_of_every_sufferer first later willed penalty fromFault original penal source unwanted
  have distinct : later ≠ first := fun same => unwanted (same ▸ original)
  exact ⟨⟨pauline,unwanted,distinct⟩,earlier⟩

/-- II.41. Lombard repeats the Augustinian definition with the variant confined to the first kind of object. Both formulations still require an uncompelled movement; Augustine opposes willing to unwillingness with respect to the same object. SCTA pl-l2d41c3-d1e123. -/
theorem the_reading_that_keeps_and_the_reading_that_refuses_both_exclude_a_compelled_movement_under_the_same_description {Motion : Type}
    (keeping refusal forced : Motion)
    (uncompelled directedToKeep directedToRefuse directedToGain : Motion → Prop)
    (older scholastic : Motion → Prop)
    (oldMeaning : ∀ m, older m ↔ uncompelled m ∧ (directedToKeep m ∨ directedToGain m))
    (schoolMeaning : ∀ m, scholastic m ↔ uncompelled m ∧ (directedToRefuse m ∨ directedToGain m))
    (keepCase : uncompelled keeping ∧ directedToKeep keeping)
    (refusalCase : uncompelled refusal ∧ directedToRefuse refusal)
    (constraint : ¬ uncompelled forced) :
    (older keeping ∧ scholastic refusal) ∧ (¬ older forced ∧ ¬ scholastic forced) ∧ (∀ m, uncompelled m → directedToGain m → older m ∧ scholastic m) := by
  constructor
  · exact ⟨(oldMeaning keeping).2 ⟨keepCase.1,Or.inl keepCase.2⟩,(schoolMeaning refusal).2 ⟨refusalCase.1,Or.inl refusalCase.2⟩⟩
  · refine ⟨⟨fun x => constraint ((oldMeaning forced).1 x).1,fun x => constraint ((schoolMeaning forced).1 x).1⟩,?_⟩
    exact fun m free acquisition => ⟨(oldMeaning m).2 ⟨free,Or.inr acquisition⟩,(schoolMeaning m).2 ⟨free,Or.inr acquisition⟩⟩

/-- II.41. Augustine distinguishes willing the concrete deed from willing its transgressive character. He also contrasts a person who does not know the precept with the expressly knowing agents in paradise. SCTA pl-l2d41c3-d1e126. -/
theorem an_ignorant_person_can_will_the_deed_that_breaks_a_precept_without_willing_it_under_the_description_of_a_breach {Person : Type}
    (agent : Person)
    (canRefuse forcedYields performs willingDeed knowsBreach willsAsBreach transgresses : Person → Prop)
    (couldDecline : canRefuse agent)
    (force : ∀ x, forcedYields x → ¬ canRefuse x)
    (deed : performs agent)
    (choice : ∀ x, performs x → ¬ forcedYields x → willingDeed x)
    (ignorance : ¬ knowsBreach agent)
    (intent : ∀ x, willsAsBreach x → knowsBreach x)
    (forbidden : transgresses agent) :
    (willingDeed agent ∧ transgresses agent ∧ ¬ willsAsBreach agent) ∧ ¬ (∀ x, willingDeed x → transgresses x → willsAsBreach x) := by
  have willing := a_person_who_can_resist_without_fault_is_not_compelled_to_yield agent canRefuse forcedYields performs willingDeed couldDecline force deed choice
  have absent : ¬ willsAsBreach agent := fun h => ignorance (intent agent h)
  exact ⟨⟨willing.2,forbidden,absent⟩,fun collapse => absent (collapse agent willing.2 forbidden)⟩

/-- II.41. The Master limits the conclusion to actual mortal fault. Augustine says only the person willing can be charged; the Master’s quotation instead says imputation is to the will. SCTA pl-l2d41c4-d1e111. -/
theorem imputing_an_actual_fault_to_one_who_wills_it_requires_the_persons_own_act_and_a_voluntary_ground_of_imputation {Person Act : Type}
    (agent other : Person)
    (fault right : Act)
    (imputed performs wills : Person → Act → Prop)
    (actualMortal : Act → Prop)
    (ownAct : ∀ p x, imputed p x → performs p x)
    (responsibility : ∀ p x, actualMortal x → performs p x → wills p x)
    (charged : imputed agent fault)
    (kind : actualMortal fault)
    (bystander : ¬ performs other fault)
    (justWill : wills agent right)
    (innocent : ¬ imputed agent right) :
    (performs agent fault ∧ wills agent fault ∧ ¬ imputed other fault) ∧ (∀ p x, actualMortal x → imputed p x → wills p x) ∧ ¬ (∀ p x, wills p x → imputed p x) := by
  have act := ownAct agent fault charged
  exact ⟨⟨act,responsibility agent fault kind act,fun h => bystander (ownAct other fault h)⟩,fun p x k charge => responsibility p x k (ownAct p x charge),fun everyWill => innocent (everyWill agent right justWill)⟩

end Lombard
