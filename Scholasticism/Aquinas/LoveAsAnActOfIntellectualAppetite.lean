import Scholasticism.Aquinas.TheFiveSignsAndTheirObjects

namespace Aquinas.Prima

/-- ST I. 20.1, arg. 1 The first objection about passion. -/
theorem calling_all_love_a_passion_would_exclude_love_from_an_impassible_agent
    (Kind : Type)
    (god : Kind)
    (loves undergoesPassion : Kind → Prop)
    (classification : ∀ x, loves x → undergoesPassion x)
    (impassible : ¬ undergoesPassion god)
    : ¬ loves god := fun h => impassible (classification _ h)

/-- ST I. 20.1, arg. 2 What classifications of emotion establish. -/
theorem a_common_classification_of_love_anger_and_sorrow_does_not_on_its_own_transfer_figurative_predication
    (Kind : Type)
    (love anger : Kind)
    (affection figurative : Kind → Prop)
    (classifies : affection love ∧ affection anger)
    (metaphor : figurative anger)
    (transfer : ∀ x y, affection x → affection y → figurative y → figurative x)
    : figurative love := transfer _ _ classifies.1 classifies.2 metaphor

/-- ST I. 20.1, arg. 3 What kind of unity does love establish?. -/
theorem dionysiuss_unifying_power_would_require_composition_only_if_every_union_joined_really_distinct_parts
    (Kind : Type)
    (god : Kind)
    (loves unites composite : Kind → Prop)
    (dionysius : ∀ x, loves x → unites x)
    (material : ∀ x, unites x → composite x)
    (simple : ¬ composite god)
    : ¬ loves god := fun h => simple (material _ (dionysius _ h))

/-- ST I. 20.1, s. c. The confession that God is love. -/
theorem the_first_letter_of_john_attributes_love_to_god_as_its_source
    (Kind : Type)
    (god community : Kind)
    (sendsSonForLife willsLifeFor loves : Kind → Kind → Prop)
    (john : sendsSonForLife god community)
    (intention : ∀ x y, sendsSonForLife x y → willsLifeFor x y)
    (witness : ∀ x y, willsLifeFor x y → loves x y)
    : loves god community ∧ (∃ y, willsLifeFor god y) := by
  have h := intention _ _ john
  exact ⟨witness _ _ h,⟨community,h⟩⟩

/-- ST I. 20.1, co. The common good presupposed by desire and joy. -/
theorem a_present_good_enjoyed_or_an_absent_good_desired_has_already_been_taken_as_lovable
    (Kind : Type)
    (desired enjoyed loved : Kind → Prop)
    (act : ∃ x, desired x ∨ enjoyed x)
    (absent : ∀ x, desired x → loved x)
    (present : ∀ x, enjoyed x → loved x)
    : ∃ x, loved x := desire_and_joy_presuppose_love Kind desired enjoyed loved act absent present

/-- ST I. 20.1, co. Why the unfavorable acts also depend on love. -/
theorem hatred_of_what_opposes_a_loved_good_and_sorrow_at_its_loss_presuppose_some_love
    (Kind : Type)
    (hated sorrowful loved : Kind → Prop)
    (opposes lossOf : Kind → Kind → Prop)
    (hatred : ∀ x, hated x → (∃ y, loved y ∧ opposes x y))
    (grief : ∀ x, sorrowful x → (∃ y, loved y ∧ lossOf x y))
    (movement : ∃ x, hated x ∨ sorrowful x)
    : ∃ y, loved y := by
  obtain ⟨x,h|s⟩ := movement
  · obtain ⟨y,h,_⟩ := hatred _ h
    exact ⟨y,h⟩
  · obtain ⟨y,h,_⟩ := grief _ s
    exact ⟨y,h⟩

/-- ST I. 20.1, ad 1 Intellectual and sensitive appetite. -/
theorem love_in_sense_appetite_can_be_a_bodily_passion_without_all_intellectual_love_requiring_a_bodily_change
    (Kind : Type)
    (sensory intellectual : Kind)
    (actOfLove bodilyChange passion : Kind → Prop)
    (animal : actOfLove sensory ∧ bodilyChange sensory)
    (divine : actOfLove intellectual ∧ ¬ bodilyChange intellectual)
    (condition : ∀ x, passion x → bodilyChange x)
    : ¬ passion intellectual ∧ ¬ (∀ x, actOfLove x → passion x) := ⟨fun h => divine.2 (condition _ h),fun h => divine.2 (condition _ (h _ divine.1))⟩

/-- ST I. 20.1, ad 2 Anger as hot blood and a desire for redress. -/
theorem an_attendant_bodily_change_and_a_defect_in_the_formal_account_of_an_affection_are_different_conditions
    (Kind : Type)
    (desire grief love joy : Kind)
    (lacksGood presentEvil formallyDeficient : Kind → Prop)
    (casesOfDefect : lacksGood desire ∧ presentEvil grief)
    (criteria : (∀ x, lacksGood x → formallyDeficient x) ∧ (∀ x, presentEvil x → formallyDeficient x))
    (properAffections : ¬ formallyDeficient love ∧ ¬ formallyDeficient joy)
    : formallyDeficient desire ∧ formallyDeficient grief ∧ ¬ formallyDeficient love ∧ ¬ formallyDeficient joy := ⟨criteria.1 _ casesOfDefect.1,criteria.2 _ casesOfDefect.2,properAffections⟩

/-- ST I. 20.1, ad 3 The good and the beneficiary. -/
theorem willing_good_for_another_establishes_a_relation_to_the_beloved_without_adding_a_component_to_the_lover
    (Kind : Type)
    (god ownGood creature gift : Kind)
    (willsFor : Kind → Kind → Prop)
    (partOf : Kind → Kind → Prop)
    (self : willsFor ownGood god ∧ ownGood = god)
    (benevolence : willsFor gift creature)
    (distinction : creature ≠ god)
    (simple : ∀ x, partOf x god → x = god)
    : willsFor god god ∧ willsFor gift creature ∧ ¬ partOf creature god := ⟨self.2 ▸ self.1,benevolence,fun h => distinction (simple _ h)⟩

end Aquinas.Prima
