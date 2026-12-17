import Scholasticism.Lombard.DecalogueAndVeracityArguments
import Scholasticism.Aquinas.TheInterruptedMovementGrowthAndPerseverance

namespace Aquinas.TheCommonFortunesOfHumanLifeAndTheEndOfReward

/-- I-II.114.10, arg. 1. Deuteronomy 28 promises blessings under obedience. The objection argues from the actual vocabulary of promise and reward. -/
theorem the_temporal_promises_in_deuteronomy_supply_a_case_of_temporal_goods_named_as_rewards
    {G : Type}
    (blessing : G)
    (temporal promisedForObedience calledReward : G → Prop)
    (deuteronomy : temporal blessing ∧ promisedForObedience blessing)
    (description : ∀ g, promisedForObedience g → calledReward g) :
    ∃ g, temporal g ∧ calledReward g := ⟨blessing,deuteronomy.1,description blessing deuteronomy.2⟩

/-- I-II.114.10, ad 1. Augustine’s answer to Faustus distinguishes temporal adherence from the prophetic function of a people’s life. The lesser good can signify a further promise. -/
theorem the_same_temporal_blessing_can_be_a_present_promise_and_a_figure_of_a_spiritual_good
    {G : Type}
    (land spiritualGood : G)
    (promised present : G → Prop)
    (figures : G → G → Prop)
    (history : promised land ∧ present land)
    (typology : figures land spiritualGood)
    (beyond : ¬ present spiritualGood) :
    (promised land ∧ figures land spiritualGood) ∧ land ≠ spiritualGood := ⟨⟨history.1,typology⟩,fun eq => beyond (eq ▸ history.2)⟩

/-- I-II.114.10, arg. 2. Exodus 1 and Ezekiel 29 supply distinct temporal goods in the objection. The Gregorian gloss reads the midwives’ houses through a comparison with the possible eternal reward of kindness. -/
theorem the_examples_of_the_midwives_and_the_babylonian_army_present_temporal_returns_without_by_themselves_identifying_the_morality_of_every_means
    {A G : Type}
    (rescue service : A)
    (houses egypt : G)
    (temporal : G → Prop)
    (returnedFor : G → A → Prop)
    (temporalReturn : A → Prop)
    (exodus : temporal houses ∧ returnedFor houses rescue)
    (ezekiel : temporal egypt ∧ returnedFor egypt service)
    (sense : ∀ a g, temporal g → returnedFor g a → temporalReturn a) :
    temporalReturn rescue ∧ temporalReturn service := ⟨sense rescue houses exodus.1 exodus.2,sense service egypt ezekiel.1 ezekiel.2⟩

/-- I-II.114.10, ad 2. The midwives’ rescue and their false statement receive separate moral assessments, as in Lombard III.38. Ezekiel’s king can serve a providential aim without subjectively intending to serve God. -/
theorem the_midwives_intention_to_save_the_children_and_the_kings_ambition_do_not_receive_the_same_moral_attribution_as_every_event_in_their_service
    {A : Type}
    (rescue lie royalService : A)
    (rewarded faulty servesGodsPurpose intendsToServeGod : A → Prop)
    (contributes : A → A → Prop)
    (mercy : rewarded rescue)
    (means : contributes lie rescue)
    (fault : faulty lie)
    (quaFault : ∀ a, faulty a → ¬ rewarded a)
    (royal : servesGodsPurpose royalService ∧ ¬ intendsToServeGod royalService) :
    ((rewarded rescue ∧ ¬ rewarded lie) ∧ ¬ (∀ x y, contributes x y → rewarded y → rewarded x)) ∧ ¬ (∀ a, servesGodsPurpose a → intendsToServeGod a) := ⟨Lombard.a_saving_effect_can_be_rewarded_without_making_the_falsehood_rewardable rescue lie rewarded faulty contributes mercy means fault quaFault,fun all => royal.2 (all royalService royal.1)⟩

/-- I-II.114.10, arg. 3. The objection invokes the narrative in Genesis 19 and a proposed symmetry between goods and evils. -/
theorem the_punishment_at_sodom_would_imply_a_temporal_reward_under_a_symmetry_of_merit_and_demerit
    {E : Type}
    (sodomEvent blessing : E)
    (temporalPenalty temporalReward : E → Prop)
    (opposite : E → E → Prop)
    (genesis : temporalPenalty sodomEvent)
    (counterpart : opposite sodomEvent blessing)
    (symmetry : ∀ x y, temporalPenalty x → opposite x y → temporalReward y) :
    temporalReward blessing := symmetry sodomEvent blessing genesis counterpart

/-- I-II.114.10, ad 3. Aquinas distinguishes the effect and function of a temporal evil in two persons. The qualification concerns the function for the person undergoing it. -/
theorem a_temporal_affliction_can_have_a_medicinal_office_for_a_person_it_helps_toward_the_final_end
    {P : Type}
    (pilgrim offender : P)
    (suffers helpsTowardEnd medicine punitive : P → Prop)
    (common : suffers pilgrim ∧ suffers offender)
    (directions : helpsTowardEnd pilgrim ∧ ¬ helpsTowardEnd offender)
    (discipline : ∀ p, suffers p → helpsTowardEnd p → medicine p)
    (penalty : ∀ p, suffers p → ¬ helpsTowardEnd p → punitive p) :
    (medicine pilgrim ∧ punitive offender) ∧ pilgrim ≠ offender := ⟨⟨discipline pilgrim common.1 directions.1,penalty offender common.2 directions.2⟩,fun eq => directions.2 (eq ▸ directions.1)⟩

/-- I-II.114.10, s. c.. Ecclesiastes 9:2 compares what happens to the righteous and wicked, clean and unclean, sacrificer and nonsacrificer. The observation concerns a common occurrence. -/
theorem the_shared_temporal_experience_of_the_just_and_unjust_cannot_by_itself_identify_the_bearers_righteousness
    {P G : Type}
    (justPerson unjustPerson : P)
    (event : G)
    (righteous : P → Prop)
    (undergoes : P → G → Prop)
    (shared : undergoes justPerson event ∧ undergoes unjustPerson event)
    (characters : righteous justPerson ∧ ¬ righteous unjustPerson) :
    (righteous justPerson ∧ undergoes justPerson event) ∧ ¬ (∀ p, undergoes p event → righteous p) := ⟨⟨characters.1,shared.1⟩,fun all => characters.2 (all unjustPerson shared.2)⟩

/-- I-II.114.10, ad 4. The final reply answers the sed contra as the fourth argument. The printed marginal reference identifies that role. The closing sentence marks the end of the account of morals in general. -/
theorem the_same_outward_event_can_be_ordered_to_beatitude_in_one_life_and_lack_that_end_in_another
    {P E : Type}
    (justPerson unjustPerson : P)
    (occurrence : E)
    (experiences leadsToEnd : P → E → Prop)
    (outward : experiences justPerson occurrence ∧ experiences unjustPerson occurrence)
    (ends : leadsToEnd justPerson occurrence ∧ ¬ leadsToEnd unjustPerson occurrence) :
    (experiences justPerson occurrence ∧ experiences unjustPerson occurrence) ∧ ¬ (∀ p q e, experiences p e → experiences q e → (leadsToEnd p e ↔ leadsToEnd q e)) := ⟨outward,fun all => ends.2 ((all justPerson unjustPerson occurrence outward.1 outward.2).1 ends.1)⟩

/-- I-II.114.10, co.. Aquinas distinguishes a qualified temporal return and a temporal aid subordinate to the ultimate end. Calling a temporal good an aid to beatitude does not identify it with beatitude itself. -/
theorem a_finite_good_considered_as_a_local_reward_differs_from_its_possible_role_in_good_works_leading_to_beatitude
    {G : Type}
    (localGood aid : G)
    (servesLocal qualifiedReturn ultimate temporal helpsVirtue leadsToBeatitude : G → Prop)
    (finite : temporal localGood)
    (purpose : servesLocal localGood)
    (recompense : ∀ g, servesLocal g → qualifiedReturn g)
    (notUltimate : ∀ g, temporal g → ¬ ultimate g)
    (helpful : temporal aid ∧ helpsVirtue aid)
    (path : ∀ g, helpsVirtue g → leadsToBeatitude g) :
    (qualifiedReturn localGood ∧ ¬ ultimate localGood) ∧ leadsToBeatitude aid ∧ ¬ ultimate aid := ⟨Aquinas.MoralMerit.temporal_goods_can_be_rewards_under_a_qualified_end servesLocal qualifiedReturn ultimate temporal localGood finite purpose recompense notUltimate,path aid helpful.2,notUltimate aid helpful.1⟩

end Aquinas.TheCommonFortunesOfHumanLifeAndTheEndOfReward
