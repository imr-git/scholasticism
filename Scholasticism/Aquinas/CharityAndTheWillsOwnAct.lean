import Scholasticism.Aquinas.CharityAsFriendship
import Scholasticism.Aquinas.MoralVoluntary
import Scholasticism.Aquinas.MoralMerit
import Scholasticism.Lombard.IndwellingCharityArguments

namespace Aquinas.CharityAndTheWillsOwnAct

/-- II-II.23.2, co. The will is moved by the Spirit in a created act yet has an interior origin and known end. A purely passive recipient would fail the first condition for this properly voluntary loving. -/
theorem the_will_moved_by_the_spirit_to_love_still_has_an_interior_principle_and_a_known_end {Being End : Type}
    (spirit love : Being)
    (god neighbor : End)
    (changes created human interior merelyMoved : Being → Prop)
    (causes : Being → Being → Prop)
    (lovesFor : Being → End → End → Prop)
    (intends knows : Being → End → Prop)
    (divineMotion : causes spirit love)
    (motion : changes love)
    (unchanging : ¬ changes spirit)
    (creaturely : ∀ x, changes x → created x)
    (divine : ¬ created spirit)
    (godForHimself : lovesFor love god god)
    (neighborForGod : lovesFor love neighbor god)
    (actOfWill : human love)
    (voluntaryOrigin : ∀ a, human a → interior a)
    (ends : ∀ a, human a → ∃ z, intends a z)
    (knowledge : ∀ a z, intends a z → knows a z)
    (passivity : ∀ a, merelyMoved a → ¬ interior a) :
    (causes spirit love ∧ created love ∧ spirit ≠ love) ∧ (interior love ∧ ∃ z, intends love z ∧ knows love z) ∧ ¬ merelyMoved love := by
  have movement := Lombard.the_movement_toward_god_and_the_neighbor_is_created_without_identifying_its_divine_mover_with_that_movement spirit love god neighbor changes created causes lovesFor divineMotion motion unchanging creaturely divine godForHimself neighborForGod
  have voluntary := Aquinas.MoralVoluntary.known_end_and_internal_origin human interior intends knows love voluntaryOrigin ends knowledge actOfWill
  exact ⟨⟨divineMotion,movement.1.1,movement.1.2.2⟩,voluntary,fun passive => passivity love passive voluntary.1⟩

/-- II-II.23.2, co. Distinguish an instrument that is a principle from a free agent able to act or refrain. Mere instrumentality would remove the voluntary root of the merit of acts directed by charity. -/
theorem mere_instrumentality_in_loving_would_remove_the_freedom_on_which_merit_through_charity_depends {Act : Type}
    (love service : Act)
    (aPrinciple ableToRefrain mereInstrument freeLove directedByLove directedToGlory meritorious : Act → Prop)
    (acted : aPrinciple love)
    (instrument : ∀ a, mereInstrument a → ¬ ableToRefrain a)
    (freedom : ∀ a, freeLove a → ableToRefrain a)
    (command : directedByLove service)
    (endOfLove : ∀ a, directedByLove a → directedToGlory a)
    (grace : ∀ a, directedByLove a → directedToGlory a → meritorious a)
    (root : ∀ a, directedByLove a → meritorious a → freeLove love) :
    (meritorious service ∧ freeLove love) ∧ (aPrinciple love ∧ ableToRefrain love ∧ ¬ mereInstrument love) ∧ (mereInstrument love → ¬ (∃ a, directedByLove a ∧ meritorious a)) := by
  have benefit := Aquinas.MoralMerit.charity_orders_acts_of_other_virtues_to_the_merited_end directedByLove directedToGlory meritorious service command endOfLove grace
  have chooses := root service command benefit
  have canRefrain := freedom love chooses
  refine ⟨⟨benefit,chooses⟩,⟨acted,canRefrain,fun h => instrument love h canRefrain⟩,?_⟩
  rintro mere ⟨act,direction,credit⟩
  exact instrument love mere (freedom love (root act direction credit))

/-- II-II.23.2, co. Lombard gives the Spirit’s action and mediated faith and hope. Aquinas further requires an added habitual form for the willing of a supernatural good readily and delightfully. -/
theorem the_two_accounts_agree_about_the_divine_mover_and_differ_about_an_intervening_habit_for_love {Act Virtue : Type}
    (belief hope love : Act)
    (faithVirtue hopeVirtue : Virtue)
    (worked ready inward naturalSuffices : Act → Prop)
    (throughMaster throughAquinas : Act → Virtue → Prop)
    (beliefWorked : worked belief)
    (hopeWorked : worked hope)
    (loveWorked : worked love)
    (faith : throughMaster belief faithVirtue)
    (expectation : throughMaster hope hopeVirtue)
    (immediate : ∀ h, ¬ throughMaster love h)
    (eager : ready love)
    (interior : ∀ a, ready a → inward a)
    (perfection : ∀ a, inward a → naturalSuffices a ∨ ∃ h, throughAquinas a h)
    (aboveNature : ¬ naturalSuffices love) :
    (worked belief ∧ worked hope ∧ worked love) ∧ (belief ≠ love ∧ hope ≠ love) ∧ (∃ h, throughAquinas love h ∧ ¬ throughMaster love h) ∧ ¬ (∀ a h, throughAquinas a h ↔ throughMaster a h) := by
  have masters := Lombard.the_masters_examples_of_faith_and_hope_locate_the_dispute_about_charity_in_the_intervening_virtue belief hope love faithVirtue hopeVirtue worked throughMaster beliefWorked hopeWorked loveWorked faith expectation immediate
  obtain ⟨habit,formed⟩ := Aquinas.CharityAsFriendship.a_ready_supernatural_act_requires_an_intrinsic_inclination ready inward naturalSuffices (fun a => ∃ h, throughAquinas a h) love eager interior perfection aboveNature
  exact ⟨masters.1,masters.2.1,⟨habit,formed,immediate habit⟩,fun same => immediate habit ((same love habit).1 formed)⟩

end Aquinas.CharityAndTheWillsOwnAct
