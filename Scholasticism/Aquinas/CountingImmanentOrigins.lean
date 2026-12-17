import Scholasticism.Aquinas.FormsAndEnds
import Scholasticism.Aquinas.TheLikenessConceivedAndTheInclinationOfLove

namespace Aquinas.Prima

/-- ST I. 27.5, arg. 1 A third origin from power. -/
theorem three_attributes_supply_three_processions_only_under_an_injective_assignment_from_attributes
    (Kind : Type)
    (knowledge will power : Kind)
    (assigns : Kind → Kind)
    (inward : Kind → Prop)
    (distinctions : power ≠ knowledge ∧ power ≠ will)
    (assignment : inward (assigns power))
    (injectivity : ∀ a c, assigns a = assigns c → a = c)
    : inward (assigns power) ∧ assigns power ≠ assigns knowledge ∧ assigns power ≠ assigns will := ⟨assignment,fun e => distinctions.1 (injectivity _ _ e),fun e => distinctions.2 (injectivity _ _ e)⟩

/-- ST I. 27.5, arg. 2 Can goodness supply an additional procession. -/
theorem diffusion_by_an_end_can_be_exemplified_without_the_end_being_a_distinct_productive_agent
    (Kind : Type)
    (endGood agent effect : Kind)
    (moves produces : Kind → Kind → Prop)
    (motive : moves endGood agent)
    (production : produces agent effect)
    (distinct : endGood ≠ agent)
    : (∃ p, moves endGood p ∧ produces p effect ∧ endGood ≠ p) ∧ ¬ (∀ p, moves endGood p → produces p effect → endGood = p) := by
  have h := Aquinas.FormsAndEnds.goodness_can_move_an_agent_to_communicate_a_good_without_being_that_agent endGood agent effect moves produces motive production distinct
  obtain ⟨p,m,e,n⟩ := h
  exact ⟨⟨p,m,e,n⟩,fun r => n (r _ m e)⟩

/-- ST I. 27.5, arg. 3 From word to word and love to love. -/
theorem created_fecundity_in_a_chain_of_words_would_transfer_to_god_only_if_greater_fecundity_preserves_that_chain
    (Kind : Type)
    (first second : Kind)
    (image : Kind → Kind)
    (humanNext divineNext : Kind → Kind → Prop)
    (chain : humanNext first second)
    (different : first ≠ second)
    (transfer : ∀ x y, humanNext x y → divineNext (image x) (image y))
    (preserve : ∀ x y, image x = image y → x = y)
    : ∃ x y, divineNext x y ∧ x ≠ y := ⟨_,_,transfer _ _ chain,fun h => different (preserve _ _ h)⟩

/-- ST I. 27.5, s. c. Counting from the proceeding persons. -/
theorem the_two_proceeding_persons_bound_the_number_of_processions_given_one_origin_for_each_personal_terminus
    (Person Kind : Type)
    (son spirit : Person)
    (word love : Kind)
    (terminus : Kind → Person)
    (procession : Kind → Prop)
    (origins : procession word ∧ procession love)
    (endpoints : terminus word = son ∧ terminus love = spirit)
    (persons : son ≠ spirit)
    (allEnds : ∀ p, procession p → terminus p = son ∨ terminus p = spirit)
    (identifies : ∀ p q, procession p → procession q → terminus p = terminus q → p = q)
    : word ≠ love ∧ (∀ p, procession p → p = word ∨ p = love) := by
  have d := two_distinct_processions_from_distinct_termini Person Kind son spirit word love terminus procession origins.1 origins.2 endpoints.1 endpoints.2 persons
  refine ⟨d.2.2,?_⟩
  intro p h
  rcases allEnds p h with s | t
  · exact Or.inl (identifies _ _ h origins.1 (s.trans endpoints.1.symm))
  · exact Or.inr (identifies _ _ h origins.2 (t.trans endpoints.2.symm))

/-- ST I. 27.5, co. Testing the candidate from sensation. -/
theorem sensation_requires_exterior_reception_and_therefore_cannot_add_a_third_divine_immanent_operation
    (Kind : Type)
    (word love : Kind)
    (procession knows wills senses receives : Kind → Prop)
    (classification : ∀ p, procession p → knows p ∨ wills p ∨ senses p)
    (passivity : ∀ p, senses p → receives p)
    (purity : ∀ p, procession p → ¬ receives p)
    (verbal : ∀ p, knows p → p = word)
    (voluntary : ∀ p, wills p → p = love)
    (distinct : word ≠ love)
    (actual : procession word ∧ procession love)
    : (procession word ∧ procession love ∧ word ≠ love) ∧ (∀ p, procession p → p = word ∨ p = love) := by
  have bifurcation : ∀ p, procession p → knows p ∨ wills p := by
    intro p h
    rcases classification p h with k | w | s
    · exact Or.inl k
    · exact Or.inr w
    · exact (purity p h (passivity p s)).elim
  have h := only_word_and_love_as_immanent_origins Kind word love procession knows wills bifurcation verbal voluntary distinct
  exact ⟨⟨actual.1,actual.2,h.1⟩,h.2⟩

/-- ST I. 27.5, ad 1 What proceeds as the work of power. -/
theorem a_created_terminus_falls_within_active_power_without_becoming_an_immanent_personal_origin
    (Kind : Type)
    (work : Kind)
    (withinPower produced created immanent : Kind → Prop)
    (action : withinPower work ∧ produced work)
    (effect : ∀ p, produced p → created p)
    (inward : ∀ p, immanent p → ¬ created p)
    : (withinPower work ∧ created work) ∧ ¬ immanent work ∧ ¬ (∀ p, withinPower p → immanent p) := by
  have c := effect _ action.2
  have n : ¬ immanent work := fun h => inward _ h c
  exact ⟨⟨action.1,c⟩,n,fun r => n (r _ action.1)⟩

/-- ST I. 27.5, ad 2 An object and the operation directed toward it. -/
theorem goodness_as_object_of_an_act_does_not_add_another_kind_of_act_to_knowing_and_loving
    (Kind : Type)
    (knowledge love goodness : Kind)
    (directed : Kind → Kind → Prop)
    (operation : Kind → Prop)
    (operations : operation knowledge ∧ operation love)
    (objects : directed knowledge goodness ∧ directed love goodness)
    (essentialGood : ¬ operation goodness)
    : (∃ a, operation a ∧ directed a goodness) ∧ ¬ (∀ a g, operation a → directed a g → operation g) := ⟨⟨knowledge,operations.1,objects.1⟩,fun r => essentialGood (r _ _ operations.2 objects.2)⟩

/-- ST I. 27.5, ad 3 Fecundity and multiplicity of objects. -/
theorem two_distinct_objects_of_one_perfect_act_supply_no_new_word_or_love_by_their_multiplicity
    (Kind : Type)
    (x y goodness : Kind)
    (reasonFor actFor expression : Kind → Kind)
    (ends : reasonFor x = goodness ∧ reasonFor y = goodness)
    (acts : ∀ p, actFor p = actFor (reasonFor p))
    (distinct : x ≠ y)
    : x ≠ y ∧ expression (actFor x) = expression (actFor y) ∧ ¬ (∀ p q, expression (actFor p) = expression (actFor q) → p = q) := by
  have h := two_willed_objects_can_terminate_one_volition_when_the_same_goodness_is_their_formal_reason Kind x y goodness reasonFor actFor ends acts distinct
  have e := congrArg expression h.1
  exact ⟨h.2,e,fun r => h.2 (r _ _ e)⟩

end Aquinas.Prima
