import Scholasticism.Lombard.SignsAndPermissionArguments
import Scholasticism.Aquinas.WorldlyAdherenceAndNamesAppliedToCreatedThings
import Scholasticism.Lombard.DecalogueAndVeracityArguments
import Scholasticism.Aquinas.WhoseGoodFollowsFromTheWithdrawal

namespace Aquinas.TheWatchmansObligationAndTheReferentsOfAPropheticJudgment

/-- I-II.79.1, ad 2. Wisdom distinguishes the material fashioned by a craftsman from the worship for which it is appointed. The Master explicitly treats the real material in III.37. The wrong use can ensnare its user while lying outside the end of its creation. -/
theorem the_snare_of_the_foolish_in_wisdom_can_arise_when_a_real_created_material_is_appointed_for_worship
    {C : Type}
    (idol : C)
    (hasForm made setForWorship disorder snare intendedAsSnare : C → Prop)
    (matter : hasForm idol)
    (creation : ∀ x, hasForm x → made x)
    (worship : setForWorship idol)
    (perversion : ∀ x, setForWorship x → disorder x)
    (folly : ∀ x, setForWorship x → snare x)
    (endOfCreation : ∀ x, made x → ¬ intendedAsSnare x) :
    (made idol ∧ disorder idol ∧ snare idol ∧ ¬ intendedAsSnare idol) ∧ ¬ (∀ x, snare x → intendedAsSnare x) := by
  have h := Lombard.a_real_artifact_can_come_from_created_matter_while_its_idolatrous_use_is_disordered idol hasForm made setForWorship disorder matter creation worship perversion
  have t := folly idol worship
  have n := endOfCreation idol h.1.1
  exact ⟨⟨h.1.1,h.1.2,t,n⟩,fun all => n (all _ t)⟩

/-- I-II.79.1, co.. Ezekiel 3:17–19 compares the watchman who remains silent with one who warns and is ignored. The hearer persists and dies in either case. The watchman’s responsibility instead depends on fulfillment of the commission to warn. -/
theorem the_same_failure_of_a_hearer_to_turn_can_leave_a_silent_sentinel_liable_and_a_faithful_sentinel_clear
    {E : Type}
    (silent faithful : E)
    (commissioned warns persists dies liable : E → Prop)
    (charge : commissioned silent ∧ commissioned faithful)
    (contrast : ¬ warns silent ∧ warns faithful)
    (refusal : persists silent ∧ persists faithful)
    (consequence : ∀ e, persists e → dies e)
    (duty : ∀ e, commissioned e → (liable e ↔ ¬ warns e)) :
    (dies silent ∧ liable silent) ∧ (dies faithful ∧ ¬ liable faithful) ∧ silent ≠ faithful ∧ ¬ (∀ e, dies e → liable e) := by
  have n := fun h => (duty faithful charge.2).1 h contrast.2
  have d := consequence _ refusal.2
  exact ⟨⟨consequence _ refusal.1,(duty _ charge.1).2 contrast.1⟩,⟨d,n⟩,fun eq => contrast.1 (eq.symm ▸ contrast.2),fun all => n (all _ d)⟩

/-- I-II.79.1, ad 1. Lombard’s commentary offers two senses of desertion. A good not added and an earlier gift withdrawn can both be absent at the later stage. The present absence alone does not establish that the gift previously existed. -/
theorem not_adding_a_gift_and_withdrawing_a_gift_previously_present_have_different_histories_under_the_pauline_gloss
    {E : Type}
    (neverGiven withdrawn : E)
    (earlier later omitted reclaimed : E → Prop)
    (cases : omitted neverGiven ∧ reclaimed withdrawn)
    (first : ∀ e, omitted e → ¬ earlier e ∧ ¬ later e)
    (second : ∀ e, reclaimed e → earlier e ∧ ¬ later e) :
    (¬ earlier neverGiven ∧ ¬ later neverGiven) ∧ (earlier withdrawn ∧ ¬ later withdrawn) ∧ neverGiven ≠ withdrawn ∧ ¬ (∀ e, ¬ later e → earlier e) := by
  have f := first _ cases.1
  have s := second _ cases.2
  exact ⟨f,s,fun eq => f.1 (eq.symm ▸ s.1),fun all => f.1 (all _ f.2)⟩

/-- I-II.79.2, arg. 1. Augustine distinguishes the soul, its avarice and its act of taking. Hearing the prohibition and rebuking oneself can occur while avarice remains. The distinction parallels the foot, persistent impairment, and limping on an occasion of walking. -/
theorem the_avaricious_person_who_rebukes_his_condition_can_refrain_from_robbery_while_the_condition_remains
    {E : Type}
    (idle walking : E)
    (hasAvarice rebukes servesGreed takes defectiveFoot steps limps : E → Prop)
    (person : hasAvarice idle ∧ rebukes idle ∧ ¬ servesGreed idle)
    (action : ∀ e, takes e → servesGreed e)
    (rest : defectiveFoot idle ∧ ¬ steps idle)
    (walk : defectiveFoot walking ∧ steps walking)
    (pattern : ∀ e, limps e ↔ defectiveFoot e ∧ steps e) :
    (hasAvarice idle ∧ rebukes idle ∧ ¬ takes idle) ∧ (defectiveFoot idle ∧ ¬ limps idle) ∧ limps walking ∧ ¬ (∀ e, hasAvarice e → takes e) := by
  have n := fun h => person.2.2 (action _ h)
  exact ⟨⟨person.1,person.2.1,n⟩,⟨rest.1,fun h => rest.2 ((pattern _).1 h).2⟩,(pattern _).2 walk,fun all => n (all _ person.1)⟩

/-- I-II.79.2, co.. Aquinas gives two routes to a first cause. Existing things depend on first being. Each exercise is from an actual agent, whose actuality is itself reduced to first act. The same movement lies at the end of both routes. Its lack of rectitude belongs to the deficient secondary cause. -/
theorem the_dependence_of_an_act_as_being_and_as_actual_exercise_can_converge_on_one_step_while_its_defect_has_a_different_source
    {E A : Type}
    (step : E)
    (first mover : A)
    (existsAsBeing exercise : E → Prop)
    (agentOf dependsForAct deficientIn sourceOfBeing sourceOfExercise sourceOfDefect : A → E → Prop)
    (motion : existsAsBeing step ∧ exercise step)
    (being : ∀ e, existsAsBeing e → sourceOfBeing first e)
    (immediate : agentOf mover step)
    (actuality : ∀ a e, agentOf a e → exercise e → dependsForAct a e)
    (reduction : ∀ a e, dependsForAct a e → sourceOfExercise first e)
    (defect : deficientIn mover step)
    (localSource : ∀ a e, sourceOfDefect a e ↔ deficientIn a e)
    (firstPerfect : ¬ deficientIn first step) :
    (sourceOfBeing first step ∧ sourceOfExercise first step) ∧ (sourceOfDefect mover step ∧ ¬ sourceOfDefect first step) ∧ first ≠ mover := by
  exact ⟨⟨being _ motion.1,reduction _ _ (actuality _ _ immediate motion.2)⟩,⟨(localSource _ _).2 defect,fun h => firstPerfect ((localSource _ _).1 h)⟩,fun eq => firstPerfect (eq.symm ▸ defect)⟩

/-- I-II.79.3, arg. 3. The Summa objection uses the adversary as referent. Aquinas’s Corinthians lecture also reads the title of the creator acting judicially and of an appetite chosen as a final end. The reading assigning an analogical title to each of two created objects cannot make either a second maker of the world. -/
theorem the_three_referents_of_the_title_in_second_corinthians_leave_only_one_creator_and_distinguish_judgment_suggestion_and_attachment
    {P K : Type}
    (god tempter appetite : P)
    (adherent : K)
    (worldly : K → Prop)
    (follows : K → P → Prop)
    (calledGod madeWorld trueGod judges suggests obstructs : P → Prop)
    (distinctions : tempter ≠ god ∧ appetite ≠ god)
    (attachment : worldly adherent ∧ follows adherent tempter)
    (title : ∀ a p, worldly p → follows p a → calledGod a)
    (creation : madeWorld god)
    (unique : ∀ a, madeWorld a → a = god)
    (divinity : ∀ a, trueGod a → madeWorld a)
    (third : calledGod appetite)
    (readings : judges god ∧ suggests tempter ∧ obstructs appetite) :
    (madeWorld god ∧ judges god) ∧ (calledGod tempter ∧ suggests tempter ∧ ¬ madeWorld tempter) ∧ (calledGod appetite ∧ obstructs appetite ∧ ¬ madeWorld appetite) ∧ ¬ (∀ x, calledGod x → trueGod x) := by
  have h := Aquinas.Prima.a_worldly_adherents_title_for_the_tempter_and_pauls_parallel_about_the_belly_have_no_power_to_make_either_a_creator P K god tempter appetite adherent worldly follows calledGod madeWorld trueGod distinctions attachment title creation unique divinity third
  exact ⟨⟨creation,readings.1⟩,⟨h.1.1,readings.2.1,h.1.2⟩,⟨h.2.1.1,readings.2.2,h.2.1.2⟩,h.2.2⟩

/-- I-II.79.4, co.. Augustine compares the Gospel accounts with Acts. Some hearers come to penitence after the Resurrection despite earlier lack of belief. Others do not profit. These two groups distinguish both the time of healing and the extent of its application. -/
theorem the_conversion_of_some_hearers_after_the_resurrection_does_not_require_that_the_same_hearers_had_believed_at_the_time_of_the_parables
    {P T : Type}
    (penitent other : P)
    (parables later : T)
    (grasp believes converted : P → T → Prop)
    (closed : P → Prop)
    (obscured : ¬ grasp penitent parables)
    (reception : ∀ p t, believes p t → grasp p t)
    (compunction : converted penitent later)
    (faith : ∀ p t, converted p t → believes p t)
    (shared : closed penitent ∧ closed other)
    (exceptions : ¬ converted other later) :
    (¬ believes penitent parables ∧ believes penitent later ∧ parables ≠ later) ∧ (closed penitent ∧ converted penitent later) ∧ ¬ (∀ p, closed p → converted p later) := by
  have early := fun h => obscured (reception _ _ h)
  have f := faith _ _ compunction
  exact ⟨⟨early,f,fun eq => early (eq.symm ▸ f)⟩,⟨shared.1,compunction⟩,fun all => exceptions (all _ shared.2)⟩

/-- I-II.79.4, arg. 3. In the next section of his Gospel question Augustine distinguishes understanding the words proposed for belief from the fuller understanding to which faith leads. A hearer who has grasped the words but has not believed can lack the latter understanding. -/
theorem grasping_what_is_said_before_assent_and_understanding_what_is_ineffable_after_faith_impose_no_circular_requirement
    {P : Type}
    (hearer : P)
    (understandsWords believes understandsEnd : P → Prop)
    (proposition : ∀ p, believes p → understandsWords p)
    (order : ∀ p, understandsEnd p → believes p)
    (situation : understandsWords hearer ∧ ¬ believes hearer) :
    (∀ p, understandsEnd p → understandsWords p) ∧ (understandsWords hearer ∧ ¬ understandsEnd hearer) ∧ ¬ (∀ p, understandsWords p → understandsEnd p) := by
  have n := fun h => situation.2 (order _ h)
  exact ⟨fun p h => proposition _ (order _ h),⟨situation.1,n⟩,fun all => n (all _ situation.1)⟩

/-- I-II.79.4, ad 1. Lombard distinguishes a benefit providentially drawn from wrong and the moral character of the wrong itself. Aquinas supplies a further distinction concerning its bearer, illustrating it by the good of the martyrs. -/
theorem the_benefit_received_by_a_martyr_gives_neither_moral_goodness_to_the_persecutors_deed_nor_a_benefit_to_every_person_involved
    {A B P : Type}
    (wrong : A)
    (fruit : B)
    (martyr tyrant : P)
    (occasions : A → B → Prop)
    (goodFruit : B → Prop)
    (goodInItself : A → Prop)
    (receives : P → B → Prop)
    (occasion : occasions wrong fruit)
    (profit : goodFruit fruit)
    (fault : ¬ goodInItself wrong)
    (recipients : receives martyr fruit ∧ ¬ receives tyrant fruit) :
    ((∃ b, occasions wrong b ∧ goodFruit b) ∧ ¬ goodInItself wrong) ∧ (receives martyr fruit ∧ martyr ≠ tyrant) ∧ ¬ (∀ p, receives p fruit) := by
  have h := Lombard.a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself wrong fruit occasions goodFruit goodInItself occasion profit fault
  exact ⟨h,⟨recipients.1,fun eq => recipients.2 (eq ▸ recipients.1)⟩,fun all => recipients.2 (all _)⟩

/-- I-II.79.2, ad 3. Aquinas’s Scriptum on the Master adds that a defective action need never occur apart from that defect for its positive character to have a distinct source. The example of the formation of an eye and its blindness explains why inseparability of occurrence is too weak to transfer causal explanation. -/
theorem inseparability_of_a_defect_in_every_instance_of_an_act_does_not_transfer_every_cause_of_its_positive_character_to_its_defect
    {C K E : Type}
    (first creature : C)
    (motion flaw : K)
    (actual : E)
    (explains : C → K → Prop)
    (existsAsAct goodAsBeing orderly culpable : K → Prop)
    (present : E → K → Prop)
    (movement : explains first motion)
    (damaged : explains creature flaw ∧ ¬ explains first flaw)
    (occurs : existsAsAct motion)
    (being : ∀ a, existsAsAct a → goodAsBeing a)
    (sin : culpable motion)
    (defect : ∀ a, culpable a → ¬ orderly a)
    (occurrence : present actual motion)
    (inseparable : ∀ e, present e motion → present e flaw) :
    (present actual motion ∧ present actual flaw ∧ motion ≠ flaw) ∧ (explains first motion ∧ ¬ explains first flaw) ∧ ¬ (∀ k j, (∀ e, present e k → present e j) → explains first k → explains first j) := by
  have h := Aquinas.TheActTheLimpAndTheMotivePower.one_limping_step_can_derive_its_movement_from_a_power_without_its_unevenness_deriving_from_that_power first creature motion flaw explains existsAsAct goodAsBeing orderly culpable movement damaged occurs being sin defect
  exact ⟨⟨occurrence,inseparable _ occurrence,h.2.1⟩,⟨h.1.1.1,h.1.2⟩,fun all => h.1.2 (all _ _ inseparable h.1.1.1)⟩

/-- I-II.79.3, s. c.. Aquinas’s Isaiah commentary supplies two readings of Isaiah 6:10. The prophet can address God asking for the judgment, or God can instruct the prophet to announce the existing condition. A prophetic word of judgment need not ascribe authorship of the people’s resistance to the speaker. -/
theorem a_prophet_asking_for_a_judgment_and_a_prophet_commanded_to_proclaim_it_can_both_speak_without_producing_the_resistance_described
    {R : Type}
    (petition commission : R)
    (asks announces producesResistance wordOfJudgment : R → Prop)
    (prayer : asks petition ∧ ¬ announces petition)
    (report : announces commission)
    (petitionary : ∀ r, asks r → wordOfJudgment r ∧ ¬ producesResistance r)
    (declarative : ∀ r, announces r → wordOfJudgment r ∧ ¬ producesResistance r) :
    (wordOfJudgment petition ∧ wordOfJudgment commission ∧ petition ≠ commission) ∧ (¬ producesResistance petition ∧ ¬ producesResistance commission) ∧ ¬ (∀ r, wordOfJudgment r → producesResistance r) := by
  have p := petitionary _ prayer.1
  have c := declarative _ report
  exact ⟨⟨p.1,c.1,fun eq => prayer.2 (eq.symm ▸ report)⟩,⟨p.2,c.2⟩,fun all => p.2 (all _ p.1)⟩

end Aquinas.TheWatchmansObligationAndTheReferentsOfAPropheticJudgment
