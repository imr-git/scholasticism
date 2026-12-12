import Scholasticism.Aquinas.MoralAttainment
import Scholasticism.Aquinas.TheSoulAndItsObject

namespace Aquinas.ParticipationAndAttainment

/-- I-II.3.1 arg. 1 and ad 1. What a person receives is a participation
    in beatitude. Boethius' essential predicate applies to its divine source. -/
theorem essential_beatitude_and_its_received_participation_have_distinct_bearers {G : Type}
    (god gift : G) (essential created : G → Prop) (shares : G → G → Prop)
    (boethius : essential god) (humanGift : shares gift god)
    (received : ∀ x y, shares x y → created x)
    (underived : ∀ x, essential x → ¬ created x) :
    created gift ∧ ¬ essential gift ∧ gift ≠ god := by
  have made := received _ _ humanGift
  exact ⟨made, fun h => underived _ h made, fun eq => underived _ boethius (eq ▸ made)⟩

/-- I-II.3.1 arg. 2 and ad 2. Uniqueness identifies any two supreme
    objects. It does not identify attainment of a supreme object with it. -/
theorem the_unique_supreme_object_can_be_attained_by_a_distinct_good {G : Type}
    (god target enjoyment : G) (supreme : G → Prop) (enjoys : G → G → Prop)
    (divine : supreme god) (objective : supreme target)
    (unique : ∀ x y, supreme x → supreme y → x = y)
    (act : enjoys enjoyment target) (distinct : enjoyment ≠ god) :
    target = god ∧ enjoys enjoyment god ∧ ¬ supreme enjoyment := by
  have same := unique _ _ objective divine
  exact ⟨same, same ▸ act, fun h => distinct (unique _ _ h divine)⟩

/-- I-II.3.1 arg. 3 and ad 3. Augustine reserves ultimate enjoyment
    for one object. The term 'end' can also name the enjoyment of it. -/
theorem reserving_fruition_for_god_leaves_room_for_a_created_act_called_an_end {G : Type}
    (god act : G) (enjoys : G → G → Prop) (ultimateObject created : G → Prop)
    (proper : ∀ a o, enjoys a o → ultimateObject o)
    (exclusive : ∀ o, ultimateObject o → o = god)
    (occurs : ∃ o, enjoys act o) (gift : created act) (uncreated : ¬ created god) :
    enjoys act god ∧ (∃ o, ultimateObject o ∧ enjoys act o) ∧ act ≠ god := by
  obtain ⟨o, h⟩ := occurs
  have obj := proper _ _ h
  exact ⟨exclusive _ obj ▸ h, ⟨o, obj, h⟩, fun eq => uncreated (eq ▸ gift)⟩

/-- I-II.3.1 s.c. Augustine's expression 'make us happy' supplies a
    cause of the attained condition. The rule about what is made is
    applied to its effect and does not transfer creation to the cause. -/
theorem the_effect_of_a_beatifying_cause_is_made_even_when_its_cause_is_uncreated {G : Type}
    (cause happiness : G) (produces : G → G → Prop) (made : G → Prop)
    (efficacy : produces cause happiness) (effect : ∀ x y, produces x y → made y)
    (source : ¬ made cause) :
    made happiness ∧ happiness ≠ cause ∧ ¬ (∀ x y, produces x y → made x) := by
  have produced := effect _ _ efficacy
  exact ⟨produced, fun eq => source (eq ▸ produced), fun all => source (all _ _ efficacy)⟩

/-- I-II.3.1 co. I-II.2.8 identifies the adequate object. Apply the
    article's distinction to an act of attaining that object in a creature. -/
theorem identifying_the_adequate_object_preserves_the_createdness_of_its_attainment {G : Type}
    (god target act : G) (desired created participated inheres : G → Prop) (supplies : G → G → Prop)
    (division : ∀ g, g = god ∨ created g) (receives : ∀ g, created g → participated g)
    (limit : ∀ g, participated g → ∃ x, desired x ∧ ¬ supplies g x)
    (adequate : Aquinas.MoralCandidates.Adequate desired supplies target)
    (uncreated : ¬ created god) (humanAct : inheres act) (creaturely : ∀ g, inheres g → created g) :
    target = god ∧ ¬ created target ∧ created act ∧ target ≠ act := by
  have unique := (Aquinas.TheSoulAndItsObject.a_witness_of_complete_satisfaction_identifies_the_object_as_god
    god desired created participated supplies division receives limit ⟨target, adequate⟩).2
  have same := unique target adequate
  exact ⟨same, Aquinas.MoralAttainment.uncreated_object_created_attainment
    created inheres god target act same uncreated humanAct creaturely⟩

/-- I-II.3.1 arg. 1. If the expression denotes happiness itself by
    identity with God, Boethius' premise entails uncreatedness. -/
theorem identity_with_the_divine_essence_entails_uncreatedness_in_the_objectors_sense {G : Type}
    (happiness god : G) (created : G → Prop)
    (identity : god = happiness) (source : ¬ created god) : ¬ created happiness :=
  identity ▸ source

/-- I-II.3.1 arg. 3. The step from natural inclination to what it
    ought to enjoy needs the rectitude of natural appetite. -/
theorem identifying_the_natural_object_by_augustines_rule_requires_rectitude {G : Type}
    (g god : G) (natural ought : G → Prop) (endOfWill : natural g)
    (order : ∀ x, natural x → ought x) (reserved : ∀ x, ought x → x = god) : g = god :=
  reserved _ (order _ endOfWill)

end Aquinas.ParticipationAndAttainment
