import Scholasticism.Lombard.FaultPunishmentAndAuthorshipArguments
namespace Lombard

/-- II.38.1 §2 and 2 explicitly recall I.17.1 on charity. SCTA pl-l2d38c1-d1e114, pl-l2d38c1-d1e118, pl-l2d38c1-d1e123, pl-l2d38c2-d1e108. The charitable act directed to its divine end can retain its proximate object. -/
theorem an_act_of_neighbor_love_ordered_to_charity_reaches_god_as_its_end {Act Object : Type}
    (alms : Act)
    (neighbor charity god : Object)
    (directed : Act → Object → Prop)
    (neighborLove : directed alms neighbor)
    (charityRule : ∀ a, directed a neighbor → directed a charity)
    (identity : charity = god) :
    directed alms neighbor ∧ directed alms god := by
  exact ⟨neighborLove, loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading alms neighbor charity god directed neighborLove charityRule identity⟩

/-- II.38.3 §§1–4. SCTA pl-l2d38c3-d1e108, pl-l2d38c3-d1e111, pl-l2d38c3-d1e116, pl-l2d38c3-d1e123, pl-l2d38c3-d1e128, pl-l2d38c3-d1e131. The preacher’s intermediate aim is ordered further to the kingdom. -/
theorem eating_for_preaching_is_compatible_with_a_single_ultimate_end {End : Type}
    (eating preaching kingdom : End)
    (forSake : End → End → Prop)
    (ultimate : End → Prop)
    (food : forSake eating preaching)
    (mission : forSake preaching kingdom)
    (different : preaching ≠ kingdom)
    (order : ∀ x y z, forSake x y → forSake y z → forSake x z)
    (terminal : ∀ x y, ultimate x → forSake x y → x = y) :
    forSake eating kingdom ∧ ¬ ultimate preaching := by
  exact ⟨order eating preaching kingdom food mission, fun finalEnd => different (terminal preaching kingdom finalEnd mission)⟩

/-- II.38.4, especially the alms example and closing alternative. SCTA pl-l2d38c4-d1e108, pl-l2d38c4-d1e111, pl-l2d38c4-d1e123, pl-l2d38c4-d1e129. The one-act reading of the two objects is coherent under a many-object intention relation. -/
theorem directing_one_act_to_two_objects_does_not_by_itself_exhibit_two_acts {Act Object : Type}
    (alms : Act)
    (relief life : Object)
    (wills : Act → Object → Prop)
    (neighbor : wills alms relief)
    (hope : wills alms life)
    (distinct : relief ≠ life) :
    ¬ (∀ a x y, wills a x → wills a y → x = y) := by
  exact fun single => distinct (single alms relief life neighbor hope)

/-- II.39.1–2. SCTA pl-l2d39c1-d1e108, pl-l2d39c1-d1e111, pl-l2d39c1-d1e114, pl-l2d39c1-d1e118, pl-l2d39c2-d1e108, pl-l2d39c2-d1e111, pl-l2d39c2-d1e114, pl-l2d39c2-d1e118. Rectitude of each elicited act does not follow from the goodness of the enduring faculty. -/
theorem the_natural_power_to_will_does_not_make_each_willing_naturally_upright {Faculty Act : Type}
    (will : Faculty)
    (choice : Act)
    (elicits : Faculty → Act → Prop)
    (goodFaculty : Faculty → Prop)
    (disordered upright : Act → Prop)
    (natural : goodFaculty will)
    (exercise : elicits will choice)
    (misuse : disordered choice)
    (fault : ∀ a, disordered a → ¬ upright a) :
    ¬ (∀ f a, goodFaculty f → elicits f a → upright a) := by
  exact fun transfer => fault choice misuse (transfer will choice natural exercise)

/-- II.39.3 §4. SCTA pl-l2d39c3-d1e132. The reading that posits one motion keeps its objects distinct. -/
theorem wanting_good_in_one_respect_can_coexist_with_a_disordered_desire {Motion Object : Type}
    (movement : Motion)
    (good forbidden : Object)
    (aims : Motion → Object → Prop)
    (right : Object → Prop)
    (natural : aims movement good)
    (attraction : aims movement forbidden)
    (ordered : right good)
    (disorder : ¬ right forbidden) :
    good ≠ forbidden ∧ (∃ m, aims m good ∧ aims m forbidden) := by
  exact ⟨fun identity => disorder (identity ▸ ordered), movement, natural, attraction⟩

/-- II.38 c.4 §§4–6, SCTA pl-l2d38c4-d1e111, pl-l2d38c4-d1e123, pl-l2d38c4-d1e126. On the first reported reading directly willing relief and willing life have different immediate ends. -/
theorem distinct_immediate_ends_distinguish_volitions_on_the_two_act_reading {Volition End : Type}
    (almsgiving hope : Volition)
    (relief life : End)
    (direct ultimate : Volition → End)
    (neighbor : direct almsgiving = relief)
    (homeland : direct hope = life)
    (different : relief ≠ life)
    (ordered : ultimate almsgiving = life)
    (rest : ultimate hope = life) :
    almsgiving ≠ hope ∧ ultimate almsgiving = ultimate hope := by
  refine ⟨?_, ordered.trans rest.symm⟩
  intro same
  exact different (neighbor.symm.trans ((congrArg direct same).trans homeland))

/-- II.38 c.4. The Psalm’s figure of the foot leads to a distinct account of the two senses of end. SCTA pl-l2d38c4-d1e118. -/
theorem relief_of_the_hungry_can_be_the_immediate_object_of_willing_with_life_as_the_ulterior_object_of_intention {End : Type}
    (relief life : End)
    (willed intended : End → Prop)
    (forSakeOf : End → End → Prop)
    (action : willed relief)
    (ordering : forSakeOf relief life)
    (intention : ∀ x y, willed x → forSakeOf x y → intended y)
    (different : relief ≠ life) :
    intended life ∧ (∃ x y, willed x ∧ intended y ∧ x ≠ y) := by
  have ultimate := intention relief life action ordering
  exact ⟨ultimate, ⟨relief, life, action, ultimate, different⟩⟩

/-- II.38. The prohibition on doing justice for spectators is compared with making works visible so that the Father is glorified. SCTA pl-l2d38c3-d1e131. -/
theorem the_two_gospel_instructions_about_visible_works_differ_by_the_end_of_being_seen {Act : Type}
    (display witness : Act)
    (seen seeksPraise directsToGod : Act → Prop)
    (appearance : seen display ∧ seen witness)
    (reputation : seeksPraise display)
    (differentAim : ¬ directsToGod display)
    (glorification : directsToGod witness)
    (humility : ¬ seeksPraise witness) :
    (seen display ∧ seeksPraise display ∧ ¬ directsToGod display) ∧ (seen witness ∧ directsToGod witness ∧ ¬ seeksPraise witness) ∧ ¬ (∀ a, seen a → seeksPraise a) := by
  exact ⟨⟨appearance.1, reputation, differentAim⟩, ⟨appearance.2, glorification, humility⟩, fun all => humility (all witness appearance.2)⟩

/-- II.38. Augustine interprets the psalmist’s hearts and reins in terms of thought and sought delight. SCTA pl-l2d38c4-d1e114. -/
theorem the_visible_work_does_not_determine_the_hidden_aim_toward_which_the_agent_directs_it {Act Appearance End : Type}
    (first second : Act)
    (outward : Act → Appearance)
    (aim : Act → End)
    (similar : outward first = outward second)
    (differ : aim first ≠ aim second) :
    first ≠ second ∧ ¬ (∃ judge : Appearance → End, ∀ a, judge (outward a) = aim a) := by
  constructor
  · intro same
    exact differ (congrArg aim same)
  · rintro ⟨judge, test⟩
    exact differ ((test first).symm.trans ((congrArg judge similar).trans (test second)))

/-- II.39. In Romans 7:15 the sinner naturally approves the lawful good while doing something else. The Master’s Pauline gloss describes the person under the law and separately allows the experience of someone under grace. Here the first construction supplies the question. SCTA pl-l2d39c3-d1e108. -/
theorem approving_what_the_law_commands_does_not_identify_the_good_that_is_actually_carried_out {Person Act : Type}
    (servant : Person)
    (good evil : Act)
    (approves performs : Person → Act → Prop)
    (assisted : Person → Prop)
    (natural : approves servant good)
    (doing : performs servant evil)
    (unaided : ¬ assisted servant)
    (effect : ∀ p, approves p good → performs p good → assisted p) :
    (approves servant good ∧ ¬ performs servant good) ∧ (performs servant evil ∧ good ≠ evil) ∧ ¬ (∀ p x, approves p x → performs p x) := by
  have omitted : ¬ performs servant good := fun h => unaided (effect servant natural h)
  have distinct : good ≠ evil := fun e => omitted (e.symm ▸ doing)
  exact ⟨⟨natural,omitted⟩,⟨doing,distinct⟩,fun all => omitted (all servant good natural)⟩

/-- II.39. The first school derives the word natural from original rectitude. Its quotation is from Fulgentius, On Faith to Peter, rule 22, §66. Compare pl-l2d39c3-d1e118 for the testimony and its application. Fulgentius also expressly affirms the alternative of remaining in obedience. SCTA pl-l2d39c3-d1e114. -/
theorem original_rectitude_and_the_ability_to_obey_leave_the_first_transgression_a_voluntary_misuse {Faculty Act : Type}
    (will : Faculty)
    (obedience transgression : Act)
    (resolves can elicits : Faculty → Act → Prop)
    (goodFaculty : Faculty → Prop)
    (disordered upright : Act → Prop)
    (natural : goodFaculty will)
    (alternative : can will obedience)
    (opportunity : can will transgression)
    (decision : resolves will transgression)
    (chosen : ∀ f x, resolves f x → elicits f x)
    (obedient : upright obedience)
    (sin : disordered transgression)
    (fault : ∀ x, disordered x → ¬ upright x) :
    (can will obedience ∧ can will transgression ∧ obedience ≠ transgression) ∧ (resolves will transgression ∧ elicits will transgression) ∧ ¬ (∀ f x, goodFaculty f → elicits f x → upright x) := by
  have actual := chosen will transgression decision
  have different : obedience ≠ transgression := fun h => fault transgression sin (h ▸ obedient)
  have noTransfer := the_natural_power_to_will_does_not_make_each_willing_naturally_upright will transgression elicits goodFaculty disordered upright natural actual sin fault
  exact ⟨⟨alternative,opportunity,different⟩,⟨decision,actual⟩,noTransfer⟩

/-- II.39. The two-motion account holds that the natural movement survives in Cain, although another movement governs conduct before grace. When grace comes, the rival is overcome and the natural movement assisted to will effectively. The subsequent phase illustrates the account of justification in general; Lombard does not assert Cain’s historical conversion. Compare pl-l2d39c3-d1e118. SCTA pl-l2d39c3-d1e129. -/
theorem cains_surviving_spark_in_the_reported_two_motion_account_can_will_good_before_it_effectively_directs_conduct {Motion Stage : Type}
    (spark rival : Motion)
    (before after : Stage)
    (inclines governs effective : Motion → Stage → Prop)
    (aided : Stage → Prop)
    (survives : ∀ t, inclines spark t)
    (prior : governs rival before)
    (obstruction : ∀ t, governs rival t → ¬ effective spark t)
    (aid : aided after)
    (release : ∀ t, aided t → effective spark t)
    (overcome : ∀ t, aided t → ¬ effective rival t) :
    (inclines spark before ∧ ¬ effective spark before) ∧ (effective spark after ∧ ¬ effective rival after) ∧ (spark ≠ rival ∧ before ≠ after) ∧ ¬ (∀ m t, inclines m t → effective m t) := by
  have impeded := obstruction before prior
  have freed := release after aid
  have checkedRival := overcome after aid
  have twoMotions : spark ≠ rival := fun h => checkedRival (h ▸ freed)
  have twoStages : before ≠ after := fun h => impeded (h.symm ▸ freed)
  exact ⟨⟨survives before,impeded⟩,⟨freed,checkedRival⟩,⟨twoMotions,twoStages⟩,fun all => impeded (all spark before (survives before))⟩

/-- II.39. The second school instead predicates the natural good and the disorder of one movement in different respects. Its account and its rival can agree that both ends attract while differing about their bearers. The preceding transition introduces the divergent answers. SCTA pl-l2d39c3-d1e132. -/
theorem the_agreement_that_good_and_evil_attract_the_agent_does_not_determine_whether_one_movement_or_two_bears_these_descriptions {Motion Object : Type}
    (one natural vicious : Motion)
    (good evil : Object)
    (first second : Motion → Object → Prop)
    (right : Object → Prop)
    (common : second one good ∧ second one evil)
    (ordered : right good)
    (disorder : ¬ right evil)
    (two : first natural good ∧ first vicious evil)
    (separate : ∀ m, first m good → ¬ first m evil) :
    (good ≠ evil ∧ (∃ m, second m good ∧ second m evil)) ∧ ((∃ m, first m good) ∧ (∃ m, first m evil) ∧ natural ≠ vicious ∧ ¬ (∃ m, first m good ∧ first m evil)) := by
  have oneMovement := wanting_good_in_one_respect_can_coexist_with_a_disordered_desire one good evil second right common.1 common.2 ordered disorder
  have different : natural ≠ vicious := fun h => separate vicious (h ▸ two.1) two.2
  exact ⟨oneMovement,⟨natural,two.1⟩,⟨vicious,two.2⟩,different,fun ⟨m,both⟩ => separate m both.1 both.2⟩

end Lombard
