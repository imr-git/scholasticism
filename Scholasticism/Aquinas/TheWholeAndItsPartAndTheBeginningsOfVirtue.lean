import Scholasticism.Aquinas.MoralHabitCauses
import Scholasticism.Aquinas.HumanKnowledge
import Scholasticism.Aquinas.AngelicKnowledge

namespace Aquinas.TheWholeAndItsPartAndTheBeginningsOfVirtue

/-- I–II.51.1 ad 1. The origin of a power and the principle controlling
its exercise answer different questions. An exercise that varies with a
deliberate choice can still have a natural power as its necessary ground. -/
theorem voluntary_exercise_can_depend_on_a_power_belonging_to_human_nature
    {T : Type} (use choose : T → Prop) (reason : Prop) (exercise rest : T)
    (acts : use exercise) (suspends : ¬ choose rest)
    (requiresChoice : ∀ t, use t → choose t) (requiresReason : ∀ t, choose t → reason) :
    reason ∧ choose exercise ∧ ¬ use rest ∧ exercise ≠ rest := by
  have willing := requiresChoice exercise acts
  exact ⟨requiresReason exercise willing, willing, fun h => suspends (requiresChoice rest h),
    fun h => suspends (h ▸ willing)⟩

/-- The common bodily disposition admits a latitude. Species-wide bounds
therefore leave room for individuals with different degrees. -/
theorem a_common_range_of_bodily_disposition_allows_different_individual_degrees :
    ∃ degree : Bool → Nat, (∀ p, 1 ≤ degree p ∧ degree p ≤ 2) ∧ degree false < degree true := by
  refine ⟨fun p => if p then 2 else 1, ?_, by decide⟩
  intro p
  cases p <;> decide

/-- Health obtained without an exterior art and health obtained with its help
can share a natural cause. In the second case the natural contribution does
not entail that the art makes no causal contribution. -/
theorem natural_recovery_and_physician_assisted_recovery_differ_in_their_causal_histories
    {H : Type} (natural aid recovery : H → Prop) (unaided assisted : H)
    (internal : natural unaided ∧ natural assisted) (alone : ¬ aid unaided)
    (treatment : aid assisted) (healsAlone : natural unaided → recovery unaided)
    (healsWithHelp : natural assisted → aid assisted → recovery assisted) :
    recovery unaided ∧ recovery assisted ∧ unaided ≠ assisted ∧
      ¬ (∀ h, natural h → recovery h → ¬ aid h) := by
  have a := healsAlone internal.1
  have b := healsWithHelp internal.2 treatment
  exact ⟨a, b, fun eq => alone (eq ▸ treatment), fun h => h assisted internal.2 b treatment⟩

/-- The sensory acquisition of the terms and the immediate recognition of
the first principle are different stages. The premises on the agent
intellect and the sense-image are those used in I.84.6. -/
theorem two_terms_received_from_sense_can_ground_an_immediate_judgment_about_whole_and_part
    {I F : Type} (wholeImage partImage : I) (wholeTerm partTerm : F)
    (sensible : I → Prop) (represents : I → F → Prop) (abstracted actual : F → Prop)
    (senseAlone : I → Prop) (judges : Prop)
    (seen : sensible wholeImage ∧ sensible partImage)
    (contents : represents wholeImage wholeTerm ∧ represents partImage partTerm)
    (abstraction : ∀ i f, sensible i → represents i f → abstracted f)
    (light : ∀ f, abstracted f → actual f)
    (limit : ∀ i f, represents i f → abstracted f → ¬ senseAlone i)
    (immediate : actual wholeTerm → actual partTerm → judges) :
    judges ∧ actual wholeTerm ∧ actual partTerm ∧ ¬ senseAlone wholeImage ∧ ¬ senseAlone partImage := by
  have w := Prima.sensory_origin_and_intellectual_actualization_both_contribute
    I F wholeImage wholeTerm sensible represents abstracted actual senseAlone
    seen.1 contents.1 abstraction light limit
  have p := Prima.sensory_origin_and_intellectual_actualization_both_contribute
    I F partImage partTerm sensible represents abstracted actual senseAlone
    seen.2 contents.2 abstraction light limit
  exact ⟨immediate w.1 p.1, w.1, p.1, w.2, p.2⟩

/-- A finite magnitude supplies an instance of the judgment in the text.
The positive remainder states what makes this a proper quantitative part. -/
theorem a_positive_remainder_makes_a_finite_whole_greater_than_its_part
    (part remainder whole : Nat) (positive : 0 < remainder) (composition : whole = part + remainder) :
    part < whole := composition ▸ Nat.lt_add_of_pos_right positive

/-- General principles of right and a bodily readiness for gentleness
can be present while the acquired disposition still needs practice. The
common inclination of the faculty and the particular temperament enter
as separate premises. -/
theorem the_seeds_of_virtue_and_a_gentle_temperament_can_precede_the_completed_virtue
    {P : Type} (inclines seed temperament begins needsPractice formed : P → Prop) (p : P)
    (naturalEnd : inclines p) (right : ∀ x, inclines x → seed x) (gentle : temperament p)
    (beginnings : ∀ x, temperament x → begins x) (exercise : needsPractice p)
    (mature : ∀ x, formed x → ¬ needsPractice x) :
    seed p ∧ begins p ∧ ¬ formed p ∧ ¬ (∀ x, seed x → formed x) := by
  have b := MoralHabitCauses.natural_beginning_and_acquired_completion
    temperament begins needsPractice formed p gentle beginnings exercise mature
  have s := right p naturalEnd
  exact ⟨s, b.1, b.2, fun h => b.2 (h p s)⟩

/-- Where the creature's essence cannot adequately represent a known
object, an added intelligible likeness is required. I.55.1 supplies the
distinct medium. I.55.2 supplies its connatural origin under the stated
premises about natural angelic knowledge. -/
theorem an_angel_can_have_a_connatural_medium_of_knowledge_distinct_from_its_essence
    {E F O : Type} (angel : E) (essence : F) (known : O → Prop)
    (adequate : F → O → Prop) (through : O → F → Prop)
    (natural abstracted connatural : F → E → Prop) (needsSense : E → Prop)
    (range : ∃ x, known x ∧ ¬ adequate essence x)
    (medium : ∀ x f, through x f → adequate f x) (forms : ∀ x, known x → ∃ f, through x f)
    (naturalKnowledge : ∀ x f, through x f → natural f angel)
    (sources : ∀ f, natural f angel → abstracted f angel ∨ connatural f angel)
    (abstraction : ∀ f, abstracted f angel → needsSense angel) (separate : ¬ needsSense angel) :
    ∃ x f, through x f ∧ f ≠ essence ∧ connatural f angel := by
  obtain ⟨x, f, represents, distinct⟩ := Prima.one_finite_essence_cannot_represent_every_object
    O F essence known adequate through range medium forms
  have innate := Prima.connatural_species_without_sensory_abstraction
    E F angel natural abstracted connatural needsSense sources abstraction separate
  exact ⟨x, f, represents, distinct, innate f (naturalKnowledge x f represents)⟩

/-- The third objection requires a uniform manner of causing everything
needed for good operation. Receiving one necessary disposition partly
from nature leaves open a distinct necessary disposition that requires
another source. -/
theorem the_need_for_several_habits_does_not_uniformly_determine_their_origin
    {H : Type} (necessary fromNature : H → Prop) (first further : H)
    (required : necessary first ∧ necessary further) (given : fromNature first)
    (otherOrigin : ¬ fromNature further) :
    (∃ h, necessary h ∧ fromNature h) ∧ (∃ h, necessary h ∧ ¬ fromNature h) ∧
      first ≠ further ∧ ¬ (∀ h, necessary h → fromNature h) := by
  exact ⟨⟨first, required.1, given⟩, ⟨further, required.2, otherOrigin⟩,
    fun eq => otherOrigin (eq ▸ given), fun h => otherOrigin (h further required.2)⟩

end Aquinas.TheWholeAndItsPartAndTheBeginningsOfVirtue

