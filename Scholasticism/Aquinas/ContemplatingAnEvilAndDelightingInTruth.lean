import Scholasticism.Aquinas.WhatJoyAndSorrowAreAbout
import Scholasticism.Aquinas.EnjoyingTheEndAndJudgingTheWill
import Scholasticism.Aquinas.TheBreadthOfTheHeartAndTheThirstOfWisdom

namespace Aquinas.ContemplatingAnEvilAndDelightingInTruth

/-- I-II.35.5 arg. 1, co., ad 1. Paul's case distinguishes the act by
which a person perceives a sin from the object of that person's sorrow.
His promise about repentance is a separate scriptural premise. -/
theorem the_sin_considered_can_move_a_penitent_to_sorrow_while_consideration_remains_a_good
    {G : Type} (sin act : G) (contraryToLove grieves inquiryIntoTruth trueConsideration intellectualGood : G → Prop)
    (offense : contraryToLove sin) (penitent : ∀ x, contraryToLove x → grieves x)
    (reflects : inquiryIntoTruth act) (truth : ∀ x, inquiryIntoTruth x → trueConsideration x)
    (perfection : ∀ x, trueConsideration x → intellectualGood x)
    (targets : ∀ x, intellectualGood x → ¬ contraryToLove x)
    (repents : Prop) (paul : grieves sin → repents) :
    (grieves sin ∧ repents) ∧ (intellectualGood act ∧ ¬ contraryToLove act) ∧ sin ≠ act := by
  have sorrow := penitent sin offense
  have good := perfection act (truth act reflects)
  exact ⟨⟨sorrow,paul sorrow⟩,⟨good,targets act good⟩,fun eq => targets act good (eq ▸ offense)⟩

/-- Arg. 2, co., ad 2. The very contrast between objects can be a means
of knowing them in one science. Physical contrariety therefore does not
carry over to the acts under the description of knowing. -/
theorem a_contrast_that_gives_knowledge_of_its_opposite_need_not_divide_the_science
    {G K : Type} (science : G → K) (physical contrast : G → G → Prop)
    (contrary : K → K → Prop) (hot cold : G) (opposites : physical hot cold)
    (throughTheOther : ∀ x y, physical x y → contrast x y)
    (sameInquiry : ∀ x y, contrast x y → science x = science y)
    (irreflexive : ∀ k, ¬ contrary k k) :
    (physical hot cold ∧ ¬ contrary (science hot) (science cold)) ∧
      ¬ (∀ x y, physical x y → contrary (science x) (science y)) := by
  have together := sameInquiry hot cold (throughTheOther hot cold opposites)
  have noOpposition := MoralSorrow.no_per_se_contrary_to_delight_in_contemplating
    science contrary hot cold together irreflexive
  exact ⟨⟨opposites,noOpposition⟩,fun map => noOpposition (map hot cold opposites)⟩

/-- The finished operation can delight when no removal of a lack is
under way. The claim about drinking is restricted to its pleasure as
relief from this thirst, as Aquinas's example requires. -/
theorem the_pleasure_of_knowing_can_outlast_lack_while_drinking_as_relief_requires_thirst
    {A : Type} (pupil thinker : A) (contemplates known pleasant learns : A → Prop)
    (lesson : learns pupil ∧ pleasant pupil) (vision : contemplates thinker) (possession : known thinker)
    (joy : ∀ a, contemplates a → pleasant a) (novelty : ∀ a, learns a → ¬ known a)
    (thirst relief : Prop) (drink : relief → thirst) (quenched : ¬ thirst) :
    (∃ a, pleasant a ∧ ¬ learns a) ∧ ¬ relief ∧ ¬ (∀ a, pleasant a → learns a) := by
  have result := EnjoyingTheEndAndJudgingTheWill.joy_in_learning_and_joy_in_contemplating_a_known_truth_need_not_be_the_same_kind_of_change
    pupil thinker contemplates known pleasant learns lesson vision possession joy novelty
  exact ⟨result.2.1,fun h => quenched (drink h),result.2.2⟩

/-- Arg. 3, ad 3. Contemplating a less worthy truth can preclude a
better use of time. A second extrinsic fault is a disordered appetite
for the thing considered. Either leaves truth the intellect's good. -/
theorem displacement_of_a_higher_inquiry_and_disordered_affection_are_distinct_objections_to_an_exercise
    {A : Type} (lesser higher other : A) (takesSlot : A → A → Prop)
    (considersTrue worthwhile disordered unfitting : A → Prop)
    (questions : considersTrue lesser ∧ considersTrue other) (perfection : ∀ a, considersTrue a → worthwhile a)
    (conflict : takesSlot lesser higher) (priority : ∀ a, takesSlot a higher → unfitting a)
    (affection : disordered other) (misuse : ∀ a, disordered a → unfitting a) :
    (worthwhile lesser ∧ unfitting lesser) ∧ (worthwhile other ∧ unfitting other) ∧
      ¬ (∀ a, unfitting a → ¬ worthwhile a) := by
  have good := perfection lesser questions.1
  have cost := priority lesser conflict
  exact ⟨⟨good,cost⟩,⟨perfection other questions.2,misuse other affection⟩,
    fun all => all lesser cost good⟩

/-- Arg. 5, sed contra, co., ad 5. Bitter stimuli and the excess of
prolonged stimulation affect an organ directly. The human mind's use
of a sensitive power accounts for the indirect burden of long study. -/
theorem the_sense_organ_can_tire_in_the_service_of_a_mind_which_has_no_bodily_organ
    {F : Type} (mind sense : F) (organ directlyAfflicted burdened : F → Prop) (uses : F → F → Prop)
    (bitter prolonged : F → Prop) (depends : uses mind sense) (immaterial : ¬ organ mind)
    (organic : organ sense) (experience : bitter sense ∨ prolonged sense)
    (injury : ∀ f, organ f → bitter f → directlyAfflicted f)
    (excess : ∀ f, organ f → prolonged f → directlyAfflicted f)
    (direct : ∀ f, directlyAfflicted f → organ f)
    (transmission : ∀ f g, uses f g → directlyAfflicted g → burdened f) :
    (directlyAfflicted sense ∧ burdened mind) ∧ ¬ directlyAfflicted mind ∧ mind ≠ sense := by
  have tired := experience.elim (injury sense organic) (excess sense organic)
  exact ⟨⟨tired,transmission mind sense depends tired⟩,fun h => immaterial (direct mind h),
    fun eq => immaterial (eq ▸ organic)⟩

/-- Even when physical fatigue ends an exercise the person may still
relish its object. This is the accidental conjunction addressed in
Ecclesiastes and Wisdom under different descriptions. -/
theorem physical_weariness_can_interrupt_study_while_the_wisdom_studied_is_still_welcome
    {P : Type} (p : P) (longStudy tired continues relishes : P → Prop)
    (study : longStudy p) (weariness : ∀ x, longStudy x → tired x)
    (limit : ∀ x, tired x → ¬ continues x) (welcomes : relishes p) :
    (tired p ∧ ¬ continues p ∧ relishes p) ∧ ¬ (∀ x, ¬ continues x → ¬ relishes x) := by
  have strain := weariness p study
  have result := TheBreadthOfTheHeartAndTheThirstOfWisdom.fatigue_of_a_supporting_power_can_halt_contemplation_without_satiety_with_its_object
    p tired continues relishes strain limit welcomes
  exact ⟨⟨strain,result.1,result.2.1⟩,result.2.2⟩

/-- Co., ad 4. Grief when a desired exercise is stopped, or is made
difficult, has a specific affinity with joy in its exercise. Bodily
soreness belongs to a different order of objects. -/
theorem grieving_an_obstacle_to_contemplation_expresses_the_orientation_of_delight_in_its_exercise
    {A G K : Type} (pursues rejects : A → G → Prop) (opposed : G → G → Prop)
    (aligned : A → A → Prop) (kind : G → K) (joy grief : A) (exercise obstacle fatigue : G)
    (desire : pursues joy exercise) (opposesWork : opposed exercise obstacle)
    (stops makesHard : G → Prop) (interruption : stops obstacle ∨ makesHard obstacle)
    (aversion : ∀ x, stops x ∨ makesHard x → rejects grief x)
    (direction : ∀ a b g e, pursues a g → rejects b e → opposed g e → aligned a b)
    (disparate : kind fatigue ≠ kind exercise) :
    aligned joy grief ∧ fatigue ≠ exercise := by
  have accord := MoralSorrow.sorrow_and_joy_can_agree_in_direction pursues rejects opposed
    aligned joy grief exercise obstacle desire (aversion obstacle interruption) opposesWork direction
  exact ⟨accord,fun eq => disparate (congrArg kind eq)⟩

/-- Co. A putative intrinsic contrary would require contrary intelligible
accounts under the same inquiry. The two accidental cases would require,
respectively, opposition in direction or a common genus. The three-case
division is Aquinas's substantive premise about sorrow in contemplation. -/
theorem the_three_sources_of_sorrow_leave_no_specific_contrary_to_joy_in_the_act_of_contemplating
    {A G K : Type} (s : A) (intrinsic atObstacle atFatigue contraryToJoy aligned sameGenus : A → Prop)
    (science : G → K) (object comparison : G) (opposes : K → K → Prop)
    (casesOfSorrow : intrinsic s ∨ atObstacle s ∨ atFatigue s)
    (oneScience : intrinsic s → science object = science comparison)
    (irreflexive : ∀ k, ¬ opposes k k)
    (fromObject : intrinsic s → contraryToJoy s → opposes (science object) (science comparison))
    (inAgreement : atObstacle s → aligned s) (opposition : contraryToJoy s → ¬ aligned s)
    (otherGenus : atFatigue s → ¬ sameGenus s) (commonGenus : contraryToJoy s → sameGenus s) :
    ¬ contraryToJoy s := by
  intro presumed
  rcases casesOfSorrow with h | h | h
  · exact MoralSorrow.no_per_se_contrary_to_delight_in_contemplating science opposes object
      comparison (oneScience h) irreflexive (fromObject h presumed)
  · exact opposition presumed (inAgreement h)
  · exact otherGenus h (commonGenus presumed)


end Aquinas.ContemplatingAnEvilAndDelightingInTruth
