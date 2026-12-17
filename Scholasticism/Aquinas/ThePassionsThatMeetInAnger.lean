import Scholasticism.Aquinas.MoralAnger
import Scholasticism.Aquinas.MoralLoveCauses

namespace Aquinas.ThePassionsThatMeetInAnger
open MoralPassions MoralPassionOrder

/-- A faculty's name may be taken from its most manifest, terminal
movement. The ordering itself supplies cases in the faculty which differ
from the passion after which it is named. -/
theorem the_terminal_passion_need_not_be_predicated_of_every_movement_in_its_faculty :
    (∀ p, faculty p = .irascible → p ≠ .anger → stage p < stage .anger) ∧
    ¬ (∀ p, faculty p = .irascible → p = .anger) := by
  refine ⟨fun p belonging different => (anger_last_among_irascibles p belonging).resolve_left different,?_⟩
  intro all
  have h := all .hope rfl
  cases h

def contributesToAnger (p : Passion) : Prop := p = .sorrow ∨ p = .desire ∨ p = .hope

/-- The internal contributions of hope for a good and sorrow at an evil
are compatible with the absence of an externally paired contrary. -/
theorem opposed_valences_within_angers_causes_can_coexist_with_no_external_partner :
    (contributesToAnger .hope ∧ objectOf .hope = .arduousGood) ∧
    (contributesToAnger .sorrow ∧ objectOf .sorrow = .evil) ∧
    (paired .anger = none ∧ ¬ ∃ p, paired .anger = some p) := by
  have missing := (anger_has_no_paired_contrary .anger).mpr rfl
  exact ⟨⟨.inr (.inr rfl),rfl⟩,⟨.inl rfl,rfl⟩,missing,fun ⟨p,h⟩ => by rw [missing] at h; cases h⟩

/-- A contributing cause of an effect need not be a species of that
effect. Sorrow is required for anger, but an injured person without hope
of redress can be sorrowful without being angry. -/
theorem sorrow_can_enter_the_production_of_anger_without_being_a_species_of_anger
    {E : Type} (case_ : E) (hurt grieves angry hopes : E → Prop)
    (given : hurt case_) (injury : ∀ e, hurt e → grieves e)
    (contributes : ∀ e, angry e → grieves e) (needs : ∀ e, angry e → hopes e)
    (closed : ¬ hopes case_) :
    (∀ e, angry e → grieves e) ∧ (grieves case_ ∧ ¬ angry case_) ∧
    ¬ (∀ e, grieves e → angry e) := by
  have example_ := MoralAnger.anger_requires_grief_and_prospective_redress hurt grieves angry hopes
    case_ given injury needs closed
  exact ⟨contributes,example_,fun predicated => example_.2 (predicated case_ example_.1)⟩

/-- Love is called general by way of causal priority. In the order
under consideration even an angry person already loves some good, so
anger cannot be prior to every occurrence of love. -/
theorem a_passion_with_many_antecedents_does_not_thereby_acquire_loves_universal_priority
    {E : Type} (anger : E) (love grief hope : E → Prop) (prior : E → E → Prop)
    (root : ∃ e, love e ∧ prior e anger) (causes : ∃ s h, grief s ∧ hope h ∧ prior s anger ∧ prior h anger)
    (strict : ∀ x y, prior x y → ¬ prior y x) :
    (∃ s h, grief s ∧ hope h ∧ prior s anger ∧ prior h anger) ∧ ¬ (∀ e, love e → prior anger e) := by
  exact ⟨causes,MoralLoveCauses.another_passion_cannot_originate_all_love love prior anger root strict⟩

/-- Aristotle's anticipated satisfaction concerns a possible future
redress. Its pleasure belongs to imagining that prospect; the already
suffered injury can remain painful and the redress itself unrealized. -/
theorem pain_over_an_injury_can_coexist_with_pleasure_in_a_prospect_of_redress
    {O : Type} (injury remedy : O) (realized hurts hoped pleasantToImagine : O → Prop)
    (loss : realized injury ∧ hurts injury) (open_ : hoped remedy ∧ ¬ realized remedy)
    (prospect : ∀ x, hoped x → pleasantToImagine x) :
    (hurts injury ∧ pleasantToImagine remedy ∧ injury ≠ remedy) ∧
    ¬ (∀ x, pleasantToImagine x → realized x) := by
  have pleasing := prospect remedy open_.1
  exact ⟨⟨loss.2,pleasing,fun eq => open_.2 (eq ▸ loss.1)⟩,fun all => open_.2 (all remedy pleasing)⟩

/-- Aquinas's commentary on Dionysius distinguishes the sun's action on
suitable recipients from creation. One cause of many distinct effects
can communicate different perfections without any effect being a sun. -/
theorem universality_of_an_agents_effects_is_distinct_from_generality_as_a_predicate
    {R : Type} (seen growing : R) (recipient illuminated nourished isSun : R → Prop)
    (both : recipient seen ∧ recipient growing) (acts : ∀ r, recipient r → illuminated r ∨ nourished r)
    (light : illuminated seen ∧ ¬ nourished seen) (growth : nourished growing)
    (different : ¬ isSun growing) :
    (∀ r, recipient r → illuminated r ∨ nourished r) ∧ seen ≠ growing ∧ ¬ (∀ r, recipient r → isSun r) := by
  exact ⟨acts,fun eq => light.2 (eq.symm ▸ growth),fun genus => different (genus growing both.2)⟩

/-- Cajetan distinguishes the final species in an ordering from a final
episode occurring in every individual sequence. A sequence containing
hope alone refutes an attempted inference from the former to the latter. -/
theorem angers_final_rank_does_not_require_every_episode_of_hope_to_end_in_anger :
    (∀ p, faculty p = .irascible → p ≠ .anger → stage p < stage .anger) ∧
    (∃ course : List Passion, Passion.hope ∈ course ∧ Passion.anger ∉ course) := by
  exact ⟨the_terminal_passion_need_not_be_predicated_of_every_movement_in_its_faculty.1,
    ⟨[.hope],by simp,by decide⟩⟩

end Aquinas.ThePassionsThatMeetInAnger
