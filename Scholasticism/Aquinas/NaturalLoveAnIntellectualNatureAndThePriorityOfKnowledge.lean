import Scholasticism.Aquinas.IntellectualLoveJoyAndTheNamesOfTheSensitivePassions
import Scholasticism.Aquinas.MoralLoveCauses
import Scholasticism.Lombard.AngelicNatureAndFault

namespace Aquinas.Prima

/-- ST I. 60.1, arg. 1 The list in the Hymns of Love. -/
theorem classifying_angelic_love_as_intellectual_excludes_only_the_kind_of_natural_love_defined_to_lack_cognition
    (Kind : Type)
    (angelicLove : Kind)
    (intellectual merelyNatural cognitivelyDirected : Kind → Prop)
    (mode : intellectual angelicLove)
    (insight : ∀ x, intellectual x → cognitivelyDirected x)
    (bareNature : ∀ x, merelyNatural x → ¬ cognitivelyDirected x)
    : ¬ merelyNatural angelicLove ∧ cognitivelyDirected angelicLove := by
  have k := insight _ mode
  exact ⟨fun n => bareNature _ n k,k⟩

/-- ST I. 60.1, arg. 2 Being moved and acting. -/
theorem an_argument_from_agency_to_the_absence_of_natural_inclination_needs_to_exclude_every_received_principle_of_free_action
    (Person : Type)
    (angel : Person)
    (acts received purePassivity : Person → Prop)
    (agency : acts angel)
    (passivity : ∀ x, purePassivity x → ¬ acts x)
    (conflation : ∀ x, received x → purePassivity x)
    : ¬ purePassivity angel ∧ ¬ received angel := by
  have n := fun p => passivity _ p agency
  exact ⟨n,fun r => n (conflation _ r)⟩

/-- ST I. 60.1, arg. 3 An incomplete division of rectitude. -/
theorem making_charity_exhaust_all_right_love_and_fault_exhaust_all_other_love_would_exclude_natural_love_under_the_proposed_division
    (Kind : Type)
    (natural : Kind)
    (naturalLove charity fault : Kind → Prop)
    (divides : ∀ x, naturalLove x → charity x ∨ fault x)
    (aboveNature : ¬ charity natural)
    (opposed : ¬ fault natural)
    : ¬ naturalLove natural := by
  intro h
  exact (divides _ h).elim aboveNature opposed

/-- ST I. 60.1, s. c. What Augustine establishes about the unknown. -/
theorem the_impossibility_of_loving_a_wholly_unknown_good_does_not_make_every_naturally_known_good_an_actually_loved_good
    (Person Kind : Type)
    (angel : Person)
    (unknown known : Kind)
    (loves presented understood : Person → Kind → Prop)
    (objectRule : ∀ a g, loves a g → presented a g)
    (reception : ∀ a g, presented a g → understood a g)
    (absent : ¬ understood angel unknown)
    (limit : understood angel known ∧ ¬ loves angel known)
    : ¬ loves angel unknown ∧ ¬ (∀ x, understood angel x → loves angel x) := by
  have n := Aquinas.MoralLoveCauses.knowledge_required_for_elicited_love loves presented understood angel unknown objectRule reception absent
  exact ⟨n,fun all => limit.2 (all _ limit.1)⟩

/-- ST I. 60.1, co. The preservation of nature in intellect. -/
theorem an_intellectual_nature_can_retain_its_natural_inclination_and_exercise_it_through_the_will
    (Person : Type)
    (angel : Person)
    (angelic intellectual inclined naturalLove exercisedByWill : Person → Prop)
    (creature : angelic angel)
    (nature : ∀ x, angelic x → intellectual x ∧ inclined x)
    (love : ∀ x, intellectual x → inclined x → naturalLove x)
    (mode : ∀ x, intellectual x → naturalLove x → exercisedByWill x)
    : naturalLove angel ∧ exercisedByWill angel := by
  have k := natural_love_in_an_intellectual_nature Person angelic intellectual inclined naturalLove nature love angel creature
  exact ⟨k,mode _ (nature _ creature).1 k⟩

/-- ST I. 60.1, ad 1 Two uses of natural. -/
theorem natural_as_a_common_feature_and_natural_as_the_lowest_member_of_the_list_have_different_extensions
    (Person : Type)
    (angel : Person)
    (inclination bare intellect : Person → Prop)
    (facts : inclination angel ∧ intellect angel)
    (narrow : ∀ x, bare x ↔ inclination x ∧ ¬ intellect x)
    : inclination angel ∧ ¬ bare angel ∧ ¬ (∀ x, inclination x → bare x) := by
  have n := fun b => ((narrow _).mp b).2 facts.2
  exact ⟨facts.1,n,fun uniform => n (uniform _ facts.1)⟩

/-- ST I. 60.1, ad 2 The source of the nature and the agent of the choice. -/
theorem an_agent_can_receive_the_inclination_it_acts_through_and_still_be_the_agent_of_its_own_choice
    (Person Kind : Type)
    (creator angel : Person)
    (inclination course : Kind)
    (bestows : Person → Kind → Person → Prop)
    (chooses : Person → Kind → Prop)
    (source : bestows creator inclination angel)
    (action : chooses angel course)
    (distinct : creator ≠ angel)
    : (∃ a, a ≠ angel ∧ bestows a inclination angel) ∧ ¬ (∀ x, (∃ a i, bestows a i x) → (∀ c, ¬ chooses x c)) := by
  exact ⟨⟨creator,distinct,source⟩,fun inert => inert angel ⟨creator,inclination,source⟩ course action⟩

/-- ST I. 60.1, ad 3 Natural rectitude and the gift of grace. -/
theorem a_right_love_grounded_in_nature_can_be_distinguished_from_meritorious_love_without_settling_when_grace_was_bestowed
    (Person : Type)
    (angel : Person)
    (origin maker fellows loves merit grace right : Person → Prop)
    (natural : origin angel ∧ maker angel ∧ fellows angel ∧ loves angel)
    (hypothesis : ¬ grace angel)
    (gift : ∀ x, merit x → grace x)
    (rectitude : ∀ x, origin x → maker x → fellows x → loves x → right x)
    : (loves angel ∧ right angel) ∧ ¬ merit angel := by
  have h := Lombard.AngelicNatureAndFault.natural_knowledge_and_love_can_precede_the_grace_required_for_merit angel origin maker fellows loves merit grace natural hypothesis gift
  exact ⟨⟨h.2.1,rectitude _ h.1.1 h.1.2.1 h.1.2.2 h.2.1⟩,h.2.2⟩

end Aquinas.Prima
