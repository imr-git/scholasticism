import Scholasticism.Lombard.RepentanceAndUndividedConversionArguments
import Scholasticism.Aquinas.ThePastActItsAcceptanceAndTheInterruptionOfItsFruit

namespace Aquinas.TheOriginOfAWorkAndTheTwoReadingsOfDeadWorks

/-- III.89.6, arg. 1. The objection takes the resuscitation of something once alive as more difficult than the first production of life, then transfers the comparison to two sorts of work. -/
theorem the_argument_from_natural_generation_needs_a_common_scale_of_difficulty_for_revivifying_both_kinds_of_work
    {W : Type}
    (interrupted barren : W)
    (easier : W → W → Prop)
    (canLive : W → Prop)
    (revival : canLive interrupted)
    (orderOfDifficulty : easier barren interrupted)
    (transfer : ∀ a c, easier a c → canLive c → canLive a) :
    canLive barren := transfer _ _ orderOfDifficulty revival

/-- III.89.6, ad 1. The reply denies the natural comparison because the defect in an interrupted work is extrinsic, while an act originally without charity lacked its meritorious principle at its origin. Lombard IV.15’s two histories furnish the witnesses. -/
theorem one_and_the_same_restorative_act_can_revive_a_previously_charitable_work_without_reviving_an_act_originally_devoid_of_charity
    {W : Type}
    (earlier barren : W)
    (fromCharity wasAlive interrupted revived : W → Prop)
    (charitable : fromCharity earlier)
    (lifeless : ¬ fromCharity barren)
    (life : ∀ w, wasAlive w ↔ fromCharity w)
    (lost : interrupted earlier)
    (renewal : ∀ w, wasAlive w → interrupted w → revived w)
    (necessary : ∀ w, revived w → wasAlive w) :
    revived earlier ∧ ¬ revived barren ∧ earlier ≠ barren := Lombard.good_works_once_alive_by_charity_can_revive_after_penance_while_works_born_dead_cannot earlier barren fromCharity wasAlive interrupted revived charitable lifeless life lost renewal necessary

/-- III.89.6, arg. 2. The second objection appeals to removal of the cause of deadness. Its conclusion requires that the defect removed by present conversion be the whole privative cause at issue. -/
theorem removing_a_present_defect_would_suffice_if_current_charity_were_the_only_condition_for_the_past_works_life
    (pastWorkLives presentCharity presentDefect : Prop)
    (conversion : presentCharity)
    (removes : presentCharity → ¬ presentDefect)
    (sufficiency : ¬ presentDefect → pastWorkLives) :
    pastWorkLives := sufficiency (removes conversion)

/-- III.89.6, ad 2. Aquinas distinguishes the current condition of the agent from the past principle from which the work proceeded. Even a fully removed present obstruction cannot change that origin. -/
theorem the_removal_of_a_present_defect_does_not_alter_the_origin_of_a_work_formed_without_charity
    {W : Type}
    (work : W)
    (origin currentObstacle : W → Prop)
    (converted : Prop)
    (beganWithoutCharity : ¬ origin work)
    (conversion : converted)
    (clears : converted → ¬ currentObstacle work) :
    ¬ currentObstacle work ∧ ¬ Aquinas.Tertia.meritCanBearFruit origin currentObstacle work := Aquinas.Tertia.a_work_lacking_charity_at_its_origin_does_not_acquire_that_origin_from_a_later_conversion W work origin currentObstacle beganWithoutCharity (clears conversion)

/-- III.89.6, arg. 3. Jerome’s saying as quoted here concerns a good act among wrong deeds. The objection takes remembrance after pardon as a premise for vivification of the earlier work. -/
theorem the_argument_from_jeromes_promise_requires_that_gods_remembering_a_good_deed_always_mean_an_eternal_reward
    {W : Type}
    (deed : W)
    (good remembered meritsLife : W → Prop)
    (someGood : good deed)
    (justice : ∀ w, good w → remembered w)
    (reading : ∀ w, remembered w → meritsLife w) :
    meritsLife deed := reading _ (justice _ someGood)

/-- III.89.6, ad 3. Augustine compares two possible courses of action for the same sufferer. His limited claim concerning a more tolerable judgment is compatible with the requirement of charity for eternal life. Gregory separately cites a temporal reward in the case of the rich man. -/
theorem the_schismatics_confession_can_have_a_lesser_consequence_at_judgment_without_entitling_him_to_the_kingdom
    {A : Type}
    (confession : A)
    (praiseworthy mayMitigate charity meritsLife : A → Prop)
    (steadiness : praiseworthy confession)
    (comparison : mayMitigate confession)
    (absence : ¬ charity confession)
    (need : ∀ a, meritsLife a → charity a) :
    (praiseworthy confession ∧ mayMitigate confession ∧ ¬ meritsLife confession) ∧ ¬ (∀ a, praiseworthy a → meritsLife a) := Lombard.praiseworthy_confession_under_suffering_and_its_possible_lesser_penalty_are_distinct_from_merit_for_eternal_life confession praiseworthy mayMitigate charity meritsLife steadiness comparison absence need

/-- III.89.6, s. c.. First Corinthians 13 identifies the limit of the good done without charity. The argument concerns attainment of the kingdom, and the last reply considers benefits of a different kind. -/
theorem pauls_case_of_almsgiving_without_charity_excludes_its_meritorious_profit_even_where_its_outward_object_is_good
    {W : Type}
    (alms : W)
    (goodInKind fromCharity profitsForLife : W → Prop)
    (gift : goodInKind alms)
    (lacks : ¬ fromCharity alms)
    (pauline : ∀ w, profitsForLife w → fromCharity w) :
    goodInKind alms ∧ ¬ profitsForLife alms ∧ ¬ (∀ w, goodInKind w → profitsForLife w) := by
  have no := fun h => lacks (pauline _ h)
  exact ⟨gift,no,fun all => no (all _ gift)⟩

/-- III.89.6, co.. Hebrews describes death-dealing acts; James gives faith without works as an example of privation. Aquinas distinguishes fault to be removed from a good by its kind whose original absence of charity precludes meritorious life. -/
theorem a_death_dealing_sin_and_an_outward_good_lacking_a_living_principle_require_different_explanations_of_deadness
    {W : Type}
    (wrong alms : W)
    (kills goodInKind fromCharity abolished meritsLife : W → Prop)
    (sin : kills wrong)
    (pardon : ∀ w, kills w → abolished w)
    (gift : goodInKind alms ∧ ¬ fromCharity alms)
    (origin : ∀ w, meritsLife w → fromCharity w)
    (difference : ∀ w, kills w → ¬ goodInKind w) :
    abolished wrong ∧ (goodInKind alms ∧ ¬ meritsLife alms) ∧ wrong ≠ alms := ⟨pardon _ sin,⟨gift.1,fun h => gift.2 (origin _ h)⟩,fun eq => difference _ sin (eq ▸ gift.1)⟩

end Aquinas.TheOriginOfAWorkAndTheTwoReadingsOfDeadWorks
