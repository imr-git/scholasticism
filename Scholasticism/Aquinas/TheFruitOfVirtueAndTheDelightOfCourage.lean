import Scholasticism.Aquinas.EnjoymentAndItsEnd
import Scholasticism.Aquinas.MoralFruits
import Scholasticism.Aquinas.TheEndOfCourageItsDelightAndTheEvidenceOfHabitDisputed

namespace Aquinas.TheFruitOfVirtueAndTheDelightOfCourage

/-- I–II.11.3 ad 2, CT 33969. Compare Lombard I.1 c.3 §8 and his Magna glossatura on Galatians 5:22. Aquinas distinguishes what a fruit owes to the tree from what a seeker expects to find in it. Each use allows a further end. -/
theorem the_effect_of_the_spirit_can_also_be_desirable_in_itself_while_both_readings_allow_a_further_end {Good : Type}
    (act beatitude : Good)
    (produced fruit sought loved ultimate : Good → Prop)
    (forEnd : Good → Good → Prop)
    (effect : produced act)
    (pauline : ∀ x, produced x → fruit x)
    (gloss : ∀ x, fruit x → sought x)
    (affection : ∀ x, sought x → loved x)
    (harvest : ∀ x, fruit x → forEnd x beatitude)
    (different : beatitude ≠ act)
    (finalRest : ∀ x y, ultimate x → forEnd x y → y = x) :
    (produced act ∧ fruit act ∧ ¬ (∀ x, fruit x → ultimate x)) ∧ ((sought act ∧ loved act) ∧ forEnd act beatitude ∧ ¬ (∀ x, loved x → ultimate x)) := by
  have named := pauline act effect
  have intrinsic := Lombard.the_fruit_can_be_sought_for_its_own_worth_and_still_direct_the_seeker_to_the_inheritance_for_which_it_bears_fruit act beatitude fruit sought loved ultimate forEnd
    named gloss affection harvest different finalRest
  have relative := EnjoymentAndItsEnd.the_fruit_of_the_spirit_can_be_loved_intrinsically_and_still_be_ordered_to_beatitude act beatitude produced fruit sought loved ultimate
    forEnd effect pauline gloss affection intrinsic.2.1.1 different finalRest
  exact ⟨⟨effect,relative.1,relative.2.2.2⟩,intrinsic.1.2,intrinsic.2.1.1,intrinsic.2.2.1⟩

/-- I–II.70.1 ad 2, CT 36454, with the account of an operation as fruit in the response. Compare Lombard I.1 c.3 §9. The patient’s example tests the two different meanings of being pleasant for itself. The virtue or act is never identified with a medicine. -/
theorem spiritual_fruit_and_sweet_medicine_exemplify_a_formal_ground_of_delight_distinct_from_the_final_good_sought {Person Good : Type}
    (possessor : Person)
    (act beatitude health sweet bitter : Good)
    (has delights : Person → Good → Prop)
    (loved ultimate produced fitting complete fruit pleasant remedy patientEnd : Good → Prop)
    (forEnd : Good → Good → Prop)
    (possession : has possessor act)
    (holyJoy : ∀ p, has p act → delights p act)
    (intrinsic : ∀ x, delights possessor x → loved x)
    (onward : forEnd act beatitude)
    (different : beatitude ≠ act)
    (finalRest : ∀ x y, ultimate x → forEnd x y → y = x)
    (operation : produced act ∧ fitting act ∧ complete act)
    (fittingJoy : ∀ x, fitting x → delights possessor x)
    (metaphor : ∀ x, produced x → complete x → delights possessor x → fruit x)
    (recovery : patientEnd health)
    (medicines : remedy sweet ∧ remedy bitter)
    (flavors : pleasant sweet ∧ ¬ pleasant bitter)
    (treatment : ∀ x, remedy x → forEnd x health ∧ ¬ patientEnd x) :
    (fruit act ∧ delights possessor act ∧ ¬ ultimate act) ∧ (patientEnd health ∧ (pleasant sweet ∧ forEnd sweet health ∧ ¬ patientEnd sweet) ∧ (¬ pleasant bitter ∧ forEnd bitter health)) := by
  have spiritual := Lombard.the_spiritual_delight_a_virtue_gives_its_possessor_does_not_make_the_virtue_the_last_end_of_the_delight possessor act beatitude has delights loved ultimate forEnd
    possession holyJoy intrinsic onward different finalRest
  have fruitOfOperation := MoralFruits.a_spiritual_fruit_is_an_operation_of_its_principle produced fitting (delights possessor) complete
    fruit act operation fittingJoy metaphor
  have mild := treatment sweet medicines.1
  have austere := treatment bitter medicines.2
  exact ⟨⟨fruitOfOperation,spiritual.1.2.1,spiritual.2.1.2⟩,recovery,⟨flavors.1,mild⟩,flavors.2,austere.1⟩

/-- II–II.123.7 arg. 2, CT 44095, read with the joint reply to objections 2–3. Lombard I.1 c.3 §7 quotes the same argument. Augustine’s own argument concerns indifference to the loss of beatitude. Aquinas explicitly adds fortitude as a species of virtue, and distinguishes the end represented in its act. -/
theorem the_augustinian_objection_directs_the_courageous_act_to_beatitude_while_its_expression_of_the_habit_can_be_a_nearer_end {Person Good Act : Type}
    (agent : Person)
    (courage beatitude : Good)
    (deed : Act)
    (loves : Person → Good → Prop)
    (indifferent wantsHappinessToLast wantsLifeToLast : Person → Prop)
    (virtue forBeatitude refers : Good → Prop)
    (exercises nearer directed : Act → Good → Prop)
    (actual : loves agent courage)
    (forTheEnd : ∀ p, loves p courage → loves p beatitude)
    (loss : ∀ p, indifferent p → ¬ loves p beatitude)
    (hold : ∀ p, loves p beatitude → wantsHappinessToLast p)
    (life : ∀ p, wantsHappinessToLast p → wantsLifeToLast p)
    (moral : virtue courage)
    (augustine : ∀ v, virtue v → forBeatitude v)
    (finalOrder : ∀ v, forBeatitude v → refers v)
    (expresses : exercises deed courage)
    (proximate : ∀ d v, exercises d v → nearer d v)
    (ordersAct : ∀ d v, exercises d v → refers v → directed d beatitude)
    (different : courage ≠ beatitude) :
    (loves agent beatitude ∧ ¬ indifferent agent ∧ wantsLifeToLast agent) ∧ (nearer deed courage ∧ directed deed beatitude ∧ ¬ (∀ x y, nearer deed x → directed deed y → x = y)) := by
  have survival := Lombard.augustines_love_of_beatitude_excludes_indifference_to_its_loss_and_explains_why_the_virtues_cannot_counsel_that_indifference agent courage beatitude loves indifferent
    wantsHappinessToLast wantsLifeToLast actual forTheEnd loss hold life
  have finalOrderOfCourage := TheEndOfCourageItsDelightAndTheEvidenceOfHabitDisputed.augustines_ordering_of_the_virtues_to_happiness_denies_that_the_habit_alone_is_the_final_end virtue forBeatitude refers courage moral augustine finalOrder
  have near := proximate deed courage expresses
  have finalEnd := ordersAct deed courage expresses finalOrderOfCourage
  exact ⟨survival.1, near, finalEnd, fun same => different (same courage beatitude near finalEnd)⟩

/-- II–II.123.8 arg. 2, CT 44102, considered with the answer on Eleazar. Lombard I.1 c.3 §9 speaks of holy delight in what is possessed. Aquinas applies language attributed to Ambrose to an operation and distinguishes bodily sensation. A witnessed concurrence need not characterize every act. -/
theorem delight_in_the_good_of_a_courageous_act_can_refresh_the_mind_of_the_agent_whose_body_is_suffering {Person Good : Type}
    (agent : Person)
    (deed beatitude : Good)
    (has delights : Person → Good → Prop)
    (virtuous fruit refreshes wounded comfortable loved ultimate : Good → Prop)
    (forEnd : Good → Good → Prop)
    (possession : has agent deed)
    (holyJoy : ∀ p, has p deed → delights p deed)
    (intrinsic : ∀ x, delights agent x → loved x)
    (onward : forEnd deed beatitude)
    (different : beatitude ≠ deed)
    (finalRest : ∀ x y, ultimate x → forEnd x y → y = x)
    (courage : virtuous deed)
    (gloss : ∀ a, virtuous a → fruit a)
    (refreshment : ∀ a, fruit a → refreshes a)
    (injury : wounded deed)
    (felt : ∀ a, wounded a → ¬ comfortable a) :
    (refreshes deed ∧ delights agent deed ∧ ¬ ultimate deed) ∧ (wounded deed ∧ ¬ comfortable deed ∧ ¬ (∀ a, refreshes a → comfortable a)) := by
  have principalGood := Lombard.the_spiritual_delight_a_virtue_gives_its_possessor_does_not_make_the_virtue_the_last_end_of_the_delight agent deed beatitude has delights loved ultimate forEnd
    possession holyJoy intrinsic onward different finalRest
  have refreshesMind := TheEndOfCourageItsDelightAndTheEvidenceOfHabitDisputed.ambroses_reading_of_the_fruit_of_the_spirit_locates_the_pleasure_in_the_mind virtuous fruit refreshes deed courage gloss refreshment
  have pain := felt deed injury
  exact ⟨⟨refreshesMind,principalGood.1.2.1,principalGood.2.1.2⟩,injury,pain,fun transfer => pain (transfer deed refreshesMind)⟩

end Aquinas.TheFruitOfVirtueAndTheDelightOfCourage
