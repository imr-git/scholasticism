import Scholasticism.Aquinas.LoveOfTheEndAndChoiceOfGoodsForItsSake
import Scholasticism.Aquinas.TheGiftThatRewardsAndTheTurningThatPrepares
import Scholasticism.Aquinas.SensoryMovementsDeliberationAndTheLastEnd
import Scholasticism.Aquinas.AngelicKnowledge
import Scholasticism.Aquinas.OriginalFaultAndTheFirstExerciseOfDeliberation

namespace Aquinas.VenialFaultsTheSourcesAndLimitsOfTheArguments

/-- I-II.89.1, s. c.. The interlinear gloss takes spot generically and gives concealed grave wrongdoing as the gloss on wrinkle. An open criminal offense and the example of concealed deceit distinguish the two descriptions in the longer quotation. -/
theorem adding_the_wrinkle_to_the_bridal_quotation_does_not_restrict_every_criminal_stain_to_concealed_fraud
    {F : Type}
    (openFault hiddenFraud : F)
    (criminal concealed spot wrinkle : F → Prop)
    (openCase : criminal openFault ∧ ¬ concealed openFault)
    (deceit : criminal hiddenFraud ∧ concealed hiddenFraud)
    (spotGloss : ∀ f, criminal f → spot f)
    (wrinkleGloss : ∀ f, criminal f → concealed f → wrinkle f) :
    (spot openFault ∧ ¬ concealed openFault) ∧ (spot hiddenFraud ∧ wrinkle hiddenFraud) ∧ ¬ (∀ f, spot f → concealed f) := by
  have s := spotGloss _ openCase.1
  exact ⟨⟨s,openCase.2⟩,⟨spotGloss _ deceit.1,wrinkleGloss _ deceit.1 deceit.2⟩,fun h => openCase.2 (h _ s)⟩

/-- I-II.89.2, co.. Aquinas tests a second proposal against the principle that good works referred to charity belong to the precious materials. The excessive attachment mixed with the work can burn while that worthy work remains. -/
theorem care_for_a_household_and_excess_attachment_in_performing_it_fall_under_different_materials_in_the_pauline_figure
    {A : Type}
    (care excess : A)
    (ordered goodWork precious combustible : A → Prop)
    (household : ordered care)
    (charity : ∀ a, ordered a → goodWork a)
    (preciousWork : ∀ a, goodWork a → precious a)
    (survives : ∀ a, precious a → ¬ combustible a)
    (attachment : combustible excess) :
    (precious care ∧ ¬ combustible care) ∧ (combustible excess ∧ ¬ precious excess) ∧ care ≠ excess := by
  have p := preciousWork _ (charity _ household)
  have n := survives _ p
  exact ⟨⟨p,n⟩,⟨attachment,fun h => survives _ h attachment⟩,fun h => n (h ▸ attachment)⟩

/-- I-II.89.2, co.. The model treats tribulation in this life and purgation after it as two proposed settings of the image. Saved builders in either setting can lose the accumulated material. -/
theorem the_two_locations_of_the_purifying_fire_allow_the_loss_of_an_attachment_with_the_foundation_and_final_salvation_preserved
    {P : Type}
    (suffering departed : P)
    (earthlyFire laterFire losesAttachment foundation saved : P → Prop)
    (earth : earthlyFire suffering)
    (later : laterFire departed)
    (builds : foundation suffering ∧ foundation departed)
    (loss : ∀ p, earthlyFire p ∨ laterFire p → losesAttachment p)
    (promise : ∀ p, foundation p → losesAttachment p → saved p) :
    (foundation suffering ∧ losesAttachment suffering ∧ saved suffering) ∧ (foundation departed ∧ losesAttachment departed ∧ saved departed) := by
  have e := loss _ (Or.inl earth)
  have d := loss _ (Or.inr later)
  exact ⟨⟨builds.1,e,promise _ builds.1 e⟩,builds.2,d,promise _ builds.2 d⟩

/-- I-II.89.3, arg. 2. Genesis 3:3 is read in the objection as evidence of Eve’s doubt. The Hebrew prevention clause and the Greek negative purpose construction can be used by a speaker who accepts the warning. Doubt requires an additional interpretive premise. -/
theorem repeating_a_warning_about_death_can_express_its_preventive_purpose_without_establishing_the_speakers_doubt
    {P : Type}
    (certain uncertain : P)
    (repeatsWarning seeksToAvoidDeath doubts : P → Prop)
    (words : repeatsWarning certain ∧ repeatsWarning uncertain)
    (aim : ∀ p, repeatsWarning p → seeksToAvoidDeath p)
    (response : ¬ doubts certain ∧ doubts uncertain) :
    (seeksToAvoidDeath certain ∧ ¬ doubts certain) ∧ (seeksToAvoidDeath uncertain ∧ doubts uncertain) ∧ ¬ (∀ p, repeatsWarning p → doubts p) := ⟨⟨aim _ words.1,response.1⟩,⟨aim _ words.2,response.2⟩,fun h => response.1 (h _ words.1)⟩

/-- I-II.89.4, co.. The Prima gives immediate insight into consequences in their principles. The practical application also requires that an isolated disorder presuppose an end omitted in considering the means. -/
theorem the_analogy_of_conclusions_to_chosen_means_excludes_a_separate_disorder_about_means_only_with_a_practical_bridge
    {E : Type}
    (choice : E)
    (follows seenInPrinciple absentEnd discordMeans discordEnd : E → Prop)
    (insight : ∀ x, follows x → seenInPrinciple x)
    (immediacy : ∀ x, seenInPrinciple x → ¬ absentEnd x)
    (practical : follows choice)
    (separation : ∀ x, discordMeans x → ¬ discordEnd x → absentEnd x) :
    ¬ absentEnd choice ∧ ¬ (discordMeans choice ∧ ¬ discordEnd choice) := by
  have n := Aquinas.Prima.principles_contain_conclusions_without_acquisition_by_discourse E follows seenInPrinciple absentEnd insight immediacy choice practical
  exact ⟨n,fun h => n (separation _ h.1 h.2)⟩

/-- I-II.89.5, co.. Apply the earlier distinction of sensory appetite and the capacity to reverse the last end. A movement produced by that power alone has the same limit under both professions of faith. -/
theorem the_shared_nature_of_the_sensitive_faculty_excludes_mortal_fault_in_its_unconsented_movement_in_either_person
    {P S : Type}
    (believer nonbeliever : P)
    (faculty : P → S)
    (sensitive capableOfEnd capableMortal : S → Prop)
    (mortalMovement : P → Prop)
    (appetite : sensitive (faculty believer))
    (limit : ¬ capableOfEnd (faculty believer))
    (mortality : ∀ s, capableMortal s → capableOfEnd s)
    (sameNature : faculty nonbeliever = faculty believer)
    (alone : ∀ p, mortalMovement p → capableMortal (faculty p)) :
    (¬ mortalMovement believer ∧ ¬ mortalMovement nonbeliever) ∧ sensitive (faculty nonbeliever) := by
  have k := Aquinas.SensoryMovementsDeliberationAndTheLastEnd.the_faculty_incapable_of_ordering_to_the_ultimate_end_is_incapable_of_mortal_fault_by_itself_even_when_it_can_produce_a_sensitive_movement (faculty believer) sensitive capableOfEnd capableMortal appetite limit mortality
  constructor
  · exact ⟨fun h => k.1.2 (alone _ h),fun h => k.1.2 (sameNature ▸ alone _ h)⟩
  · exact sameNature ▸ k.1.1

/-- I-II.89.5, co.. 1 Timothy 1:13 names ignorance in unbelief in the explanation of Paul’s mercy. Hebrews 10:29 considers a person who treats the covenant blood in which he was sanctified as profane. The argument gives distinct grounds of mitigation and aggravation. -/
theorem ignorance_in_pauls_account_and_contempt_of_a_received_gift_in_hebrews_give_different_grounds_for_judging_an_act
    {P : Type}
    (persecutor apostate : P)
    (ignorant received despises groundsForMercy aggravated : P → Prop)
    (paul : ignorant persecutor)
    (ignorance : ∀ p, ignorant p → groundsForMercy p)
    (gift : received apostate)
    (contempt : despises apostate)
    (sacrilege : ∀ p, received p → despises p → aggravated p) :
    groundsForMercy persecutor ∧ (received apostate ∧ aggravated apostate) := ⟨ignorance _ paul,gift,sacrilege _ gift contempt⟩

/-- I-II.89.6, co.. Apply the distinction between inward divine motion and a preexisting habit. In the favorable branch Aquinas adds remission through grace to the agent’s turning to the due end. -/
theorem the_graced_turn_at_first_discretion_can_remove_inherited_fault_without_requiring_a_prior_habit_in_the_person_who_turns
    {P : Type}
    (child : P)
    (prepares turns moved priorHabit inheritedAfter : P → Prop)
    (discretion : prepares child)
    (direction : ∀ p, prepares p → turns p)
    (firstEnd : ∀ p, turns p → moved p)
    (firstGift : ¬ priorHabit child)
    (pardon : ∀ p, moved p → turns p → ¬ inheritedAfter p) :
    (turns child ∧ moved child ∧ ¬ inheritedAfter child) ∧ ¬ (∀ p, prepares p → priorHabit p) := by
  have n := Aquinas.TheGiftThatRewardsAndTheTurningThatPrepares.the_turning_toward_the_first_end_requires_an_inward_motion_even_when_no_anterior_habit_is_presupposed child prepares turns moved priorHabit discretion direction firstEnd firstGift
  have t := direction _ discretion
  exact ⟨⟨t,n.1.1,pardon _ n.1.1 t⟩,n.2⟩

/-- I-II.89.6, ad 3. The order of the end in intending and the order of carrying out the means run in opposite directions. The obligation to turn now enters through the application of the affirmative command at discretion. -/
theorem priority_in_intention_leaves_the_first_due_time_of_the_affirmative_command_as_a_distinct_premise
    {K T : Type}
    (lastEnd means : K)
    (inReason inAction : K → Nat)
    (firstTime : T)
    (discretion dueToTurn turns omits : T → Prop)
    (intends : inReason lastEnd < inReason means)
    (performs : inAction means < inAction lastEnd)
    (readiness : discretion firstTime)
    (precept : ∀ t, discretion t → dueToTurn t)
    (delay : ¬ turns firstTime)
    (failure : ∀ t, dueToTurn t → ¬ turns t → omits t) :
    (lastEnd ≠ means ∧ ¬ (∀ x y, inReason x < inReason y → inAction x < inAction y)) ∧ (dueToTurn firstTime ∧ omits firstTime) := by
  have o := Aquinas.Prima.the_end_can_be_first_in_practical_reasoning_and_later_in_the_performance_that_obtains_it K lastEnd means inReason inAction intends performs
  have d := precept _ readiness
  exact ⟨o,d,failure _ d delay⟩

/-- I-II.89.1, co.. Aquinas compares two sources of bodily radiance with the settled and exercised virtues. Losing the passing light leaves the enduring source available for a later act. -/
theorem the_light_supplied_by_a_passing_act_can_cease_while_the_habit_that_enables_further_acts_remains
    {T : Type}
    (hindered later : T)
    (hasHabit exercises shines : T → Prop)
    (persists : hasHabit hindered ∧ hasHabit later)
    (now : ¬ exercises hindered)
    (resumes : exercises later)
    (light : ∀ t, shines t ↔ exercises t) :
    (hasHabit hindered ∧ ¬ shines hindered) ∧ (hasHabit later ∧ shines later) ∧ hindered ≠ later := by
  have lack := fun h => now ((light _).mp h)
  have again := (light _).mpr resumes
  exact ⟨⟨persists.1,lack⟩,⟨persists.2,again⟩,fun e => now (e ▸ resumes)⟩

/-- I-II.89.3, co.. Aquinas distinguishes a lower appetite escaping reason, rational execution escaping higher deliberation, and means escaping their rule from the end. Each presupposes the failure of a corresponding subordination. -/
theorem the_three_subordinations_in_original_justice_exclude_sudden_sensory_impulse_undeliberated_reason_and_disorder_of_means_with_the_end_intact
    {P : Type}
    (person : P)
    (underGod senseRuled reasonRuled meansRuled impulse rashReason disorderedMeans : P → Prop)
    (integrity : underGod person)
    (harmony : ∀ p, underGod p → senseRuled p ∧ reasonRuled p ∧ meansRuled p)
    (sense : ∀ p, impulse p → ¬ senseRuled p)
    (execution : ∀ p, rashReason p → ¬ reasonRuled p)
    (direction : ∀ p, disorderedMeans p → ¬ meansRuled p) :
    (¬ impulse person ∧ ¬ rashReason person ∧ ¬ disorderedMeans person) ∧ ¬ (∃ p, underGod p ∧ (impulse p ∨ rashReason p ∨ disorderedMeans p)) := by
  have all : ∀ p, underGod p → ¬ impulse p ∧ ¬ rashReason p ∧ ¬ disorderedMeans p := by
    intro p h
    have order := harmony _ h
    exact ⟨fun i => sense _ i order.1,fun r => execution _ r order.2.1,fun m => direction _ m order.2.2⟩
  constructor
  · exact all _ integrity
  · rintro ⟨p,h,bad⟩
    have ok := all _ h
    exact bad.elim ok.1 (fun rest => rest.elim ok.2.1 ok.2.2)

/-- I-II.89.3, ad 1. The reply construes venial as easily pardonable in the gloss. The expectation belongs to the agent and the comparison by object belongs to the act. -/
theorem a_person_may_expect_the_offense_to_be_easily_pardoned_while_its_object_opposes_the_end
    {P A : Type}
    (adam : P)
    (eating : A)
    (expectsPardon : P → A → Prop)
    (opposesEnd lightByObject : A → Prop)
    (presumption : expectsPardon adam eating)
    (choice : opposesEnd eating)
    (contrast : ∀ a, lightByObject a → ¬ opposesEnd a) :
    (expectsPardon adam eating ∧ ¬ lightByObject eating) ∧ ¬ (∀ p a, expectsPardon p a → lightByObject a) := by
  have n := fun h => contrast _ h choice
  exact ⟨⟨presumption,n⟩,fun h => n (h _ _ presumption)⟩

/-- I-II.89.3, co.. A higher station can aggravate an act. Reclassification of a light object requires an additional formal disorder, such as a violation of obedience or a vow; the first state alone supplies neither. -/
theorem an_agents_dignity_can_aggravate_a_lesser_act_without_the_new_opposition_that_changes_its_kind
    {A : Type}
    (act : A)
    (elevated lightObject aggravated newDisorder reclassified : A → Prop)
    (rank : elevated act)
    (objectOfAct : lightObject act)
    (weight : ∀ a, elevated a → aggravated a)
    (condition : ∀ a, lightObject a → reclassified a → newDisorder a)
    (noAddition : ¬ newDisorder act) :
    (aggravated act ∧ ¬ reclassified act) ∧ ¬ (∀ a, elevated a → reclassified a) := by
  have w := weight _ rank
  have n := fun r => noAddition (condition _ objectOfAct r)
  exact ⟨⟨w,n⟩,fun h => n (h _ rank)⟩

end Aquinas.VenialFaultsTheSourcesAndLimitsOfTheArguments
