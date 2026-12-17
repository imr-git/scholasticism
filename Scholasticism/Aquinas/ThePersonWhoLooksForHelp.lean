import Scholasticism.Aquinas.MoralHope
import Scholasticism.Lombard.FaithAndCharity

namespace Aquinas.ThePersonWhoLooksForHelp

/-- A presentation of a good can be complete in the knower while no
tendency toward attaining it follows. When the person does hope, the
preceding apprehension and the appetitive movement are distinguishable. -/
theorem a_person_can_have_the_relevant_apprehension_without_the_movement_of_hope
    {T : Type} (seeker spectator : T) (hopes considers reaches appetitive : T → Prop)
    (inHope : hopes seeker) (merelyConsiders : considers spectator ∧ ¬ reaches spectator)
    (object : ∀ t, hopes t → considers t ∧ reaches t) (motion : ∀ t, reaches t → appetitive t) :
    (considers seeker ∧ appetitive seeker) ∧ (considers spectator ∧ ¬ hopes spectator) ∧
    ¬ (∀ t, considers t → hopes t) := by
  have both := MoralHope.hope_is_appetite_following_knowledge hopes considers reaches appetitive seeker object motion inHope
  have absent := fun h : hopes spectator => merelyConsiders.2 (object spectator h).2
  exact ⟨both,⟨merelyConsiders.1,absent⟩,fun all => absent (all spectator merelyConsiders.1)⟩

/-- Aquinas gives two grounds of attainability. Depending on another
can coexist with using one's own ability. The restrictive case is hope
from one's own ability alone. -/
theorem the_proper_sense_of_waiting_for_help_distinguishes_own_power_alone_from_assisted_hope
    {T : Type} (own assisted : T) (hopes reliesOnSelf reliesOnHelp waits : T → Prop)
    (alone : hopes own ∧ reliesOnSelf own ∧ ¬ reliesOnHelp own)
    (together : hopes assisted ∧ reliesOnSelf assisted ∧ reliesOnHelp assisted)
    (sense : ∀ t, waits t ↔ hopes t ∧ reliesOnHelp t) :
    (hopes own ∧ ¬ waits own) ∧ (reliesOnSelf assisted ∧ waits assisted) ∧ ¬ (∀ t, hopes t → waits t) := by
  have unaided := fun h : waits own => alone.2.2 ((sense own).1 h).2
  exact ⟨⟨alone.1,unaided⟩,⟨together.2.1,(sense assisted).2 ⟨together.1,together.2.2⟩⟩,
    fun all => unaided (all own alone.1)⟩

/-- The quotation in Sirach continues with the absence of human help.
Looking for aid is compatible with receiving none from the source to
which one initially looked. -/
theorem sirachs_search_for_human_help_does_not_entail_that_a_human_helper_was_found
    {Source : Type} (human divine : Source) (lookedTo helped rememberedMercy : Source → Prop)
    (sought : lookedTo human) (alone : ¬ helped human) (recalls : rememberedMercy divine)
    (turns : ∀ s, rememberedMercy s → lookedTo s) :
    (lookedTo human ∧ ¬ helped human) ∧ lookedTo divine ∧ ¬ (∀ s, lookedTo s → helped s) := by
  exact ⟨⟨sought,alone⟩,turns divine recalls,fun all => alone (all human sought)⟩

/-- Lombard III.26 distinguishes what is believed from what can still
be hoped for. A past event can be believed with certainty without being
the future good towards which the act of hope reaches. -/
theorem the_priority_of_belief_leaves_some_objects_of_faith_outside_the_range_of_hope
    {G : Type} (passion beatitude : G) (believed future possessed hoped : G → Prop)
    (faith : believed passion) (past : ¬ future passion) (vision : possessed beatitude)
    (anticipation : ∀ g, hoped g → future g ∧ ¬ possessed g) :
    (believed passion ∧ ¬ hoped passion) ∧ ¬ hoped beatitude ∧ ¬ (∀ g, believed g → hoped g) := by
  have distinction := Lombard.past_passion_is_believed_without_being_hoped_as_future
    passion beatitude believed future possessed hoped faith past vision anticipation
  exact ⟨distinction.1,distinction.2,fun all => distinction.1.2 (all passion faith)⟩

/-- Confidence is named from an antecedent belief. The two acts can
stand in the relation of source and effect even when only the source
is an act of judgment. The name is explicable without a change of faculty. -/
theorem confidence_can_take_its_name_from_a_belief_that_belongs_to_a_distinct_act
    {A : Type} (judgment expectation : A) (knows tends : A → Prop) (fromBelief namedFrom : A → A → Prop)
    (prior : knows judgment ∧ ¬ tends judgment) (response : tends expectation)
    (source : fromBelief expectation judgment)
    (naming : ∀ e c, fromBelief e c → knows c → namedFrom e c) :
    namedFrom expectation judgment ∧ expectation ≠ judgment ∧ (knows judgment ∧ tends expectation) := by
  exact ⟨naming expectation judgment source prior.1,fun eq => prior.2 (eq ▸ response),prior.1,response⟩

/-- For Aquinas the direction of a stone is assigned by a knowing
cause. A directed motion need not be an act of knowing on the part
of the thing in motion. -/
theorem the_certainty_of_a_directed_motion_does_not_assign_knowledge_to_the_stone
    {T : Type} (stone director : T) (knows movesCertainly : T → Prop) (directs : T → T → Prop)
    (ordination : directs director stone ∧ knows director) (insensible : ¬ knows stone)
    (direction : ∀ a b, directs a b → knows a → movesCertainly b) :
    (movesCertainly stone ∧ ¬ knows stone) ∧ ¬ (∀ t, movesCertainly t → knows t) := by
  have motion := direction director stone ordination.1 ordination.2
  exact ⟨⟨motion,insensible⟩,fun all => insensible (all stone motion)⟩

end Aquinas.ThePersonWhoLooksForHelp
