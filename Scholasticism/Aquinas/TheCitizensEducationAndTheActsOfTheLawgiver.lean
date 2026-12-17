import Scholasticism.Lombard.CardinalVirtuesAndFearArguments
import Scholasticism.Aquinas.WhatTheAugustinianDefinitionIncludes
import Scholasticism.Aquinas.LearningVirtueUnderLawAndTheActsProperToALawgiver

namespace Aquinas.TheCitizensEducationAndTheActsOfTheLawgiver

/-- I-II.92.1, arg. 1. The definition cited in the objection has a specifically efficient-causal clause. The earlier analysis at I–II.55.4 supplies both a good virtue given by infusion and a good habit acquired through practice. The latter refutes unrestricted extension of the clause. -/
theorem a_virtue_formed_in_repeated_acts_is_a_counterexample_to_extending_the_efficient_cause_clause_to_every_good_habit
    {H : Type}
    (acquired infused good gift : H → Prop)
    (practiceVirtue givenVirtue : H)
    (training : acquired practiceVirtue)
    (given : infused givenVirtue)
    (exercise : ∀ h, acquired h → good h ∧ ¬ gift h)
    (infusion : ∀ h, infused h → good h ∧ gift h) :
    (∃ h, good h ∧ gift h) ∧ (∃ h, good h ∧ ¬ gift h) ∧ practiceVirtue ≠ givenVirtue ∧ ¬ (∀ h, good h → gift h) := by
  have pair := Aquinas.WhatTheAugustinianDefinitionIncludes.adding_the_efficient_cause_clause_restricts_the_definition_to_a_proper_subclass acquired infused good gift practiceVirtue givenVirtue training given exercise infusion
  obtain ⟨w, isGood, notGiven⟩ := pair.2.1
  exact ⟨pair.1,⟨w,isGood,notGiven⟩,pair.2.2,fun all => notGiven (all _ isGood)⟩

/-- I-II.92.1, s. c.. Aristotle Ethics II.1 distinguishes what every legislator wishes from their ability to achieve it. The Leonine text gives citizens. Witnesses with omnes or homines do not by themselves warrant success in every person. A citizen of another polity separates the limits of the affected class. -/
theorem lawgivers_who_aim_to_habituate_citizens_can_differ_in_whether_the_training_succeeds_and_in_whom_it_reaches
    {L P : Type}
    (successful failing : L)
    (pupil outsider : P)
    (intendsEducation succeeds : L → Prop)
    (citizen reaches : L → P → Prop)
    (intention : ∀ l, intendsEducation l)
    (outcomes : succeeds successful ∧ ¬ succeeds failing)
    (jurisdiction : ∀ l p, reaches l p → citizen l p)
    (pupilHere : reaches successful pupil)
    (outside : ¬ citizen successful outsider) :
    (intendsEducation failing ∧ ¬ succeeds failing) ∧ (citizen successful pupil ∧ ¬ reaches successful outsider) ∧ successful ≠ failing ∧ ¬ (∀ l, intendsEducation l → succeeds l) := by
  exact ⟨⟨intention _,outcomes.2⟩,⟨jurisdiction _ _ pupilHere,fun h => outside (jurisdiction _ _ h)⟩,fun eq => outcomes.2 (eq ▸ outcomes.1),fun all => outcomes.2 (all _ (intention _))⟩

/-- I-II.92.1, ad 1. Aquinas assigns to habituation not only preparation for infusion but preservation and promotion of an infused virtue already present. The already existing gift and a later practice that sustains it exclude the identification of every sustaining cause with its first giver. -/
theorem a_practice_entered_after_infusion_can_preserve_and_further_what_it_could_not_have_been_the_first_to_give
    {T : Type}
    (giftTime exerciseTime : T)
    (holds trains sustains furthers firstGives : T → Prop)
    (before : T → T → Prop)
    (prior : holds giftTime ∧ before giftTime exerciseTime)
    (practice : trains exerciseTime)
    (retention : ∀ t u, holds t → before t u → trains u → sustains u ∧ furthers u)
    (firstGift : ∀ t u, holds t → before t u → ¬ firstGives u) :
    (sustains exerciseTime ∧ furthers exerciseTime ∧ ¬ firstGives exerciseTime) ∧ ¬ (∀ t, sustains t → firstGives t) := by
  have care := retention _ _ prior.1 prior.2 practice
  have earlier := firstGift _ _ prior.1 prior.2
  exact ⟨⟨care.1,care.2,earlier⟩,fun all => earlier (all _ care.1)⟩

/-- I-II.92.1, ad 3. Politics III.4 distinguishes the particular excellence of a rower and a pilot from the common purpose of the voyage. Different civic functions can likewise contribute to one political good. -/
theorem aristotles_rower_and_pilot_can_share_the_safety_of_the_voyage_as_their_end_without_sharing_their_distinctive_tasks
    {P A E : Type}
    (rower pilot : P)
    (rowing steering : A)
    (safety : E)
    (task : P → A)
    (serves : A → E → Prop)
    (roles : task rower = rowing ∧ task pilot = steering)
    (differ : rowing ≠ steering)
    (commonEnd : serves rowing safety ∧ serves steering safety) :
    (serves (task rower) safety ∧ serves (task pilot) safety) ∧ rower ≠ pilot ∧ ¬ (∀ p q e, serves (task p) e → serves (task q) e → task p = task q) := by
  have a : serves (task rower) safety := roles.1.symm ▸ commonEnd.1
  have b : serves (task pilot) safety := roles.2.symm ▸ commonEnd.2
  have n : task rower ≠ task pilot := fun eq => differ (roles.1.symm.trans (eq.trans roles.2))
  exact ⟨⟨a,b⟩,fun eq => n (congrArg task eq),fun all => n (all _ _ _ a b)⟩

/-- I-II.92.1, ad 3. Confessions III.8.15 applies the part and whole maxim to a custom binding both citizen and visitor. A command of the king which is novel can nevertheless bind in virtue of the standing pact of obedience. Augustine then argues from the king to the priority of a divine command. -/
theorem augustines_new_royal_command_can_depart_from_a_local_custom_while_obedience_preserves_the_bond_of_the_community
    {A : Type}
    (novel usual : A)
    (established commanded withinPower owed honorsPact : A → Prop)
    (customary : established usual)
    (novelty : ¬ established novel)
    (edict : commanded novel ∧ withinPower novel)
    (pact : ∀ a, commanded a → withinPower a → owed a)
    (bond : ∀ a, owed a → honorsPact a) :
    (owed novel ∧ honorsPact novel ∧ ¬ established novel) ∧ usual ≠ novel ∧ ¬ (∀ a, honorsPact a → established a) := by
  have debt := pact _ edict.1 edict.2
  have honor := bond _ debt
  exact ⟨⟨debt,honor,novelty⟩,fun eq => novelty (eq ▸ customary),fun all => novelty (all _ honor)⟩

/-- I-II.92.1, ad 4. The tyrant can secure obedience serviceable to his own advantage. The private end leaves the established common-good condition unsatisfied even in a subject genuinely effective for the aims of that regime. -/
theorem fitness_for_a_regime_advancing_the_private_end_of_its_ruler_is_consistent_with_failure_of_the_measure_of_just_civic_goodness
    {P E : Type}
    (subject : P)
    (aim : E)
    (serves : P → E → Prop)
    (merelyPrivate common : E → Prop)
    (usefulToRegime justByThisEnd : P → Prop)
    (conduct : serves subject aim)
    (advantage : merelyPrivate aim)
    (opposition : ∀ e, merelyPrivate e → ¬ common e)
    (fitness : ∀ p, serves p aim → usefulToRegime p)
    (measure : ∀ p, justByThisEnd p → common aim) :
    (usefulToRegime subject ∧ ¬ justByThisEnd subject) ∧ ¬ (∀ p, usefulToRegime p → justByThisEnd p) := by
  have fits := fitness _ conduct
  have fails : ¬ justByThisEnd subject := fun h => opposition _ advantage (measure subject h)
  exact ⟨⟨fits,fails⟩,fun all => fails (all _ fits)⟩

/-- I-II.92.2, arg. 1. The running text calls the other three superfluous, whereas the apparatus reports four. Counting all four is different from counting what remains after the admitted positive command has been removed. Papinian’s broader account also expressly mentions the correction of offenses. -/
theorem modestinuss_explicit_four_functions_leave_three_after_command_is_removed_from_the_list
    {X : Type}
    (command forbid permit punish : X)
    (operations : List X)
    (enumeration : operations = [command, forbid, permit, punish]) :
    List.length operations = 4 ∧ List.drop 1 operations = [forbid, permit, punish] ∧ List.length (List.drop 1 operations) = 3 ∧ List.length (List.drop 1 operations) ≠ 4 := by
  subst operations
  exact ⟨rfl,rfl,rfl,show (3 : Nat) ≠ 4 from by decide⟩

/-- I-II.92.2, s. c.. Isidore’s brave person may ask for a reward. This legal permission can coexist with the award being made or withheld. Thus the example of permission does not add rewarding as a necessary distinctive act of legislation. -/
theorem permission_to_request_a_reward_in_isidore_does_not_guarantee_that_the_request_will_be_granted
    {P : Type}
    (first second : P)
    (brave mayRequest requests granted : P → Prop)
    (both : brave first ∧ brave second)
    (liberty : ∀ p, brave p → mayRequest p)
    (applications : requests first ∧ requests second)
    (outcomes : granted first ∧ ¬ granted second) :
    (mayRequest first ∧ requests first ∧ granted first) ∧ (mayRequest second ∧ requests second ∧ ¬ granted second) ∧ ¬ (∀ p, mayRequest p → requests p → granted p) := by
  exact ⟨⟨liberty _ both.1,applications.1,outcomes.1⟩,⟨liberty _ both.2,applications.2,outcomes.2⟩,fun all => outcomes.2 (all _ (liberty _ both.2) applications.2)⟩

/-- I-II.92.2, ad 2. The quotation is from 1 Corinthians 7:12, concerning a willing unbelieving spouse. The abridged exposition of Peter of Tarentaise inserted in the Pauline commentary distinguishes Paul speaking from the Lord and Christ personally speaking a precept. It treats retaining the spouse as counsel in this case. Verse 25 expressly introduces a separate counsel concerning virgins. -/
theorem the_apostles_counsel_to_a_convert_with_a_willing_unbelieving_spouse_can_have_divine_authority_without_being_a_dominical_precept_spoken_in_person
    {A : Type}
    (marriage virginity : A)
    (advises fromLord directPrecept concernsMarriage concernsVirginity : A → Prop)
    (exposition : advises marriage ∧ fromLord marriage)
    (mode : ¬ directPrecept marriage)
    (subject : concernsMarriage marriage ∧ concernsVirginity virginity)
    (otherMatter : ∀ a, concernsVirginity a → ¬ concernsMarriage a) :
    (advises marriage ∧ fromLord marriage ∧ ¬ directPrecept marriage) ∧ marriage ≠ virginity ∧ ¬ (∀ a, fromLord a → directPrecept a) := by
  exact ⟨⟨exposition.1,exposition.2,mode⟩,fun eq => otherMatter _ subject.2 (eq ▸ subject.1),fun all => mode (all _ exposition.2)⟩

/-- I-II.92.2, arg. 4. Augustine against the Pelagians II.9.21 tests the agent’s inward will by what he would prefer were the penalty removed. Lombard III.34 also distinguishes the early act of charity from purely servile performance. The analysis can acknowledge the good deed and distinguish the motives. -/
theorem the_unwilling_agent_who_would_omit_the_good_with_impunity_does_not_supply_the_love_of_justice_exercised_in_initial_charity
    {P : Type}
    (beginner servant : P)
    (hasCharity purelyServile assents trusts doesGood doesWell wouldOmitIfSafe : P → Prop)
    (love : hasCharity beginner)
    (motive : purelyServile servant)
    (outward : assents servant ∧ doesGood servant)
    (charity : ∀ p, hasCharity p → trusts p ∧ doesWell p)
    (servility : ∀ p, purelyServile p → ¬ trusts p ∧ ¬ doesWell p)
    (preference : wouldOmitIfSafe servant) :
    (doesWell beginner ∧ ¬ purelyServile beginner) ∧ (doesGood servant ∧ wouldOmitIfSafe servant ∧ ¬ doesWell servant) ∧ ¬ (∀ p, doesGood p → doesWell p) := by
  have pair := Lombard.the_masters_test_of_believing_into_god_and_doing_good_well_excludes_merely_servile_fear_even_from_inchoate_charity beginner servant hasCharity purelyServile assents trusts doesGood doesWell love motive outward charity servility
  have defect := pair.2.1.2.2.2
  exact ⟨pair.1.2,⟨pair.2.1.2.1,preference,defect⟩,fun all => defect (all _ pair.2.1.2.1)⟩

/-- I-II.92.2, co.. In his discussion of the four proper acts, Cajetan distinguishes an authoritative permission and silence by someone who could object. He also allows a private participant to follow a rule that already governs how to proceed. The source does not make every case of waiting a legislative decision. -/
theorem cajetans_private_bystander_who_merely_stays_silent_exercises_a_different_act_from_a_superior_giving_authoritative_permission
    {P : Type}
    (holder bystander : P)
    (leavesUnopposed office authorizes : P → Prop)
    (conduct : leavesUnopposed holder ∧ leavesUnopposed bystander)
    (decision : authorizes holder)
    (privatePerson : ¬ office bystander)
    (competence : ∀ p, authorizes p → office p) :
    (leavesUnopposed holder ∧ authorizes holder) ∧ (leavesUnopposed bystander ∧ ¬ authorizes bystander) ∧ holder ≠ bystander ∧ ¬ (∀ p, leavesUnopposed p → authorizes p) := by
  have noDecision := fun h => privatePerson (competence _ h)
  exact ⟨⟨conduct.1,decision⟩,⟨conduct.2,noDecision⟩,fun eq => noDecision (eq ▸ decision),fun all => noDecision (all _ conduct.2)⟩

/-- I-II.92.2, co.. Aquinas describes acts indifferent by kind and then extends the term in a qualified way to slight goods or evils. The extension explains how a permitted slight fault can fail moral indifference in the strict sense. -/
theorem a_minor_fault_left_unprohibited_by_the_civil_rule_need_not_be_morally_indifferent_in_its_object
    {A : Type}
    (neutral slight : A)
    (indifferentByKind minorFault leftOpen : A → Prop)
    (kind : indifferentByKind neutral)
    (fault : minorFault slight)
    (morality : ∀ a, minorFault a → ¬ indifferentByKind a)
    (civilScope : ∀ a, indifferentByKind a ∨ minorFault a → leftOpen a) :
    (leftOpen neutral ∧ indifferentByKind neutral) ∧ (leftOpen slight ∧ ¬ indifferentByKind slight) ∧ neutral ≠ slight ∧ ¬ (∀ a, leftOpen a → indifferentByKind a) := by
  have n := morality _ fault
  have openS := civilScope _ (Or.inr fault)
  exact ⟨⟨civilScope _ (Or.inl kind),kind⟩,⟨openS,n⟩,fun eq => n (eq ▸ kind),fun all => n (all _ openS)⟩

/-- I-II.92.2, ad 3. In his own commentary on Ethics II.1 Aquinas includes rewards alongside precepts and penalties as means by which legislators habituate. Isidore’s example of an authorized petition and the legal minister’s distinctive authority are compatible with legislative use of a reward. -/
theorem the_lawgiver_can_use_a_reward_in_education_even_when_the_power_to_offer_a_reward_is_shared_with_a_private_person
    {P : Type}
    (legislator neighbor : P)
    (inOffice rewards educates usesInTraining : P → Prop)
    (publicTeacher : inOffice legislator ∧ usesInTraining legislator)
    (means : ∀ p, usesInTraining p → rewards p ∧ educates p)
    (benefactor : rewards neighbor ∧ ¬ inOffice neighbor) :
    (inOffice legislator ∧ rewards legislator ∧ educates legislator) ∧ (rewards neighbor ∧ ¬ inOffice neighbor) ∧ ¬ (∀ p, rewards p → inOffice p) := by
  exact ⟨⟨publicTeacher.1,means _ publicTeacher.2⟩,benefactor,fun all => benefactor.2 (all _ benefactor.1)⟩

/-- I-II.92.2, ad 4. The passive assuefieri describes becoming habituated, F offers assuescere, and the other cited witnesses have active assuefacere. The active form introduces a relation without identifying its unexpressed object. A trainer and a learner can participate in the same change. -/
theorem a_person_becoming_accustomed_and_a_person_accustoming_another_can_belong_to_one_episode_without_being_the_same_person
    {P : Type}
    (guide pupil : P)
    (trains : P → P → Prop)
    (takesPart becomesAccustomed : P → Prop)
    (teaching : trains guide pupil)
    (result : ∀ p q, trains p q → becomesAccustomed q)
    (agency : ∀ p q, trains p q → takesPart p)
    (countercase : ¬ becomesAccustomed guide) :
    (takesPart guide ∧ becomesAccustomed pupil) ∧ guide ≠ pupil ∧ ¬ (∀ p q, trains p q → becomesAccustomed p) := by
  have learned := result _ _ teaching
  exact ⟨⟨agency _ _ teaching,learned⟩,fun eq => countercase (eq.symm ▸ learned),fun all => countercase (all _ _ teaching)⟩

end Aquinas.TheCitizensEducationAndTheActsOfTheLawgiver
