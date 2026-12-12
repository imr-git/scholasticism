import Scholasticism.Aquinas.PriesthoodOfChrist

namespace Aquinas.ThePriestAndTheOffering

/-- III.22.1 arg. 1 and ad 1. Hebrews compares Christ and angels under two respects. The priest in Zechariah does not establish one universal ranking. -/
theorem a_reversal_of_rank_between_glory_and_passibility_requires_distinct_respects {Person Respect : Type}
    (glory passibility : Respect)
    (christ angel : Person)
    (higher : Respect → Person → Person → Prop)
    (fullness : higher glory christ angel)
    (lowered : higher passibility angel christ)
    (asymmetry : ∀ r x y, higher r x y → ¬ higher r y x) :
    glory ≠ passibility ∧ ¬ (∀ r, higher r angel christ) := by
  have no := asymmetry glory christ angel fullness
  exact ⟨fun same => no (same ▸ lowered), fun all => no (all glory)⟩

/-- III.22.1 arg. 2 and ad 2. Hebrews supplies the Judahite origin. A figure can point to a priestly office without transmitting the tribe of its bearer. -/
theorem a_different_tribal_descent_marks_a_difference_between_figure_and_fulfilment {Person Tribe : Type}
    (priest christ : Person)
    (tribe : Person → Tribe)
    (figures : Person → Person → Prop)
    (figure : figures priest christ)
    (differentLine : tribe priest ≠ tribe christ) :
    priest ≠ christ ∧ ¬ (∀ x y, figures x y → tribe x = tribe y) := by
  exact ⟨fun same => differentLine (congrArg tribe same), fun all => differentLine (all priest christ figure)⟩

/-- III.22.1 arg. 3 and ad 3. Exodus distributes offices. The reply invokes the fullness of the head and Isaiah’s threefold predication. -/
theorem the_distribution_of_offices_between_moses_and_aaron_need_not_restrict_the_head {Office Person : Type}
    (moses aaron christ : Person)
    (law priest king : Office)
    (holds : Person → Office → Prop)
    (legislator : holds moses law)
    (aaronic : holds aaron priest)
    (distinct : moses ≠ aaron)
    (fulness : ∀ item, item = law ∨ item = priest ∨ item = king → holds christ item) :
    (holds moses law ∧ holds aaron priest ∧ moses ≠ aaron) ∧ (holds christ law ∧ holds christ priest ∧ holds christ king) ∧ ¬ (∀ p, holds p law → ¬ holds p priest) := by
  have l := fulness law (Or.inl rfl)
  have q := fulness priest (Or.inr (Or.inl rfl))
  exact ⟨⟨legislator, aaronic, distinct⟩, ⟨l, q, fulness king (Or.inr (Or.inr rfl))⟩, fun all => all christ l q⟩

/-- III.22.1 s.c. and co. Hebrews names the high priest. The conjunction of giving divine gifts and reconciling the people explains that identification. -/
theorem the_high_priest_named_in_hebrews_has_both_directions_of_mediation {Person : Type}
    (christ god people : Person)
    (mediates : Person → Person → Person → Prop)
    (highPriest priest : Person → Prop)
    (hebrews : highPriest christ)
    (gift : mediates christ god people)
    (reconciliation : mediates christ people god)
    (office : ∀ p, mediates p god people → mediates p people god → priest p)
    (different : god ≠ people) :
    (highPriest christ ∧ priest christ) ∧ (∃ p, mediates p god people ∧ mediates p people god) ∧ god ≠ people := by
  obtain ⟨priestly, _⟩ := Aquinas.PriesthoodOfChrist.the_two_directions_of_priestly_mediation christ god people mediates priest gift reconciliation office different
  exact ⟨⟨hebrews, priestly⟩, ⟨christ, gift, reconciliation⟩, different⟩

/-- III.22.2 arg. 1, s.c. and ad 1. Ephesians gives the identity of the offerer and the offering. Isaiah supplies voluntariness. The argument distinguishes personal offering from efficient agency. -/
theorem offering_oneself_and_being_the_efficient_agent_of_ones_death_are_distinct_predications {Person : Type}
    (christ : Person)
    (offers causesDeath : Person → Person → Prop)
    (willing : Person → Prop)
    (acceptance : willing christ)
    (selfGift : ∀ p, willing p → offers p p)
    (distinctAgency : ¬ causesDeath christ christ) :
    offers christ christ ∧ ¬ (∀ p q, offers p q → causesDeath p q) := by
  have givenGift := selfGift christ acceptance
  exact ⟨givenGift, fun all => distinctAgency (all christ christ givenGift)⟩

/-- III.22.2 arg. 2 and ad 2. A single event admits opposed volitional relations. The censure of an agent’s intention does not transfer to the sufferer’s offering. -/
theorem the_moral_description_of_an_offering_depends_on_whose_intention_is_examined {Event Person : Type}
    (other willing : Person)
    (event : Event)
    (involved offers wrongful : Person → Event → Prop)
    (both : involved other event ∧ involved willing event)
    (sin : wrongful other event)
    (noOffering : ¬ offers other event)
    (voluntary : offers willing event) :
    (wrongful other event ∧ ¬ offers other event) ∧ offers willing event ∧ other ≠ willing ∧ ¬ (∀ p q e, involved p e → involved q e → (offers p e ↔ offers q e)) := by
  refine ⟨⟨sin, noOffering⟩, voluntary, fun same => noOffering (same ▸ voluntary), ?_⟩
  intro all
  exact noOffering ((all other willing event both.1 both.2).mpr voluntary)

/-- III.22.2 co. Augustine’s account of visible sacrifice and the psalm on a broken spirit supply the relation of sign to inward offering. -/
theorem a_visible_oblation_has_sacrificial_significance_through_its_order_to_an_inward_offering {Inward Visible : Type}
    (v : Visible)
    (heart : Inward)
    (signifies : Visible → Inward → Prop)
    (offered : Visible → Prop)
    (turned : Inward → Prop)
    (sacrifice : Visible → Prop)
    (presented : offered v)
    (sign : signifies v heart)
    (psalm : turned heart)
    (augustine : ∀ x, offered x → (∃ h, signifies x h ∧ turned h) → sacrifice x) :
    sacrifice v ∧ (∃ h, signifies v h ∧ turned h) := by
  have link : ∃ h, signifies v h ∧ turned h := ⟨heart, sign, psalm⟩
  exact ⟨augustine v presented link, link⟩

open Aquinas.PriesthoodOfChrist

/-- III.22.2 co. The witnesses belong to a single offering, so for any
    two of the three ends the same oblation can serve both. -/
theorem remission_peace_and_union_can_have_one_common_offering {O : Type}
    (offering : O) (serves : O → SacrificialEnd → Prop)
    (pardon : serves offering .remission) (grace : serves offering .peace)
    (glory : serves offering .union) :
    ∃ item, ∀ e f, serves item e ∧ serves item f := by
  have every := one_offering_serves_each_of_the_three_sacrificial_ends offering serves pardon grace glory
  exact ⟨offering, fun e f => ⟨every e, every f⟩⟩

/-- III.22.2 arg. 3 and the supplied reply printed in the Leonine apparatus. A new sacrificial relation can begin while antecedent holiness endures. -/
theorem holiness_from_the_beginning_and_consecration_as_an_actual_offering_have_different_temporal_conditions
    (passion : Nat)
    (holy offered sanctifiedAsVictim : Nat → Prop)
    (fromFirst : ∀ t, holy t)
    (later : 0 < passion)
    (actualOblation : ∀ t, offered t ↔ t = passion)
    (sacrificialSense : ∀ t, sanctifiedAsVictim t ↔ holy t ∧ offered t) :
    (holy 0 ∧ ¬ sanctifiedAsVictim 0) ∧ (holy passion ∧ sanctifiedAsVictim passion) ∧ ¬ (∀ t, holy t → sanctifiedAsVictim t) := by
  have no : ¬ sanctifiedAsVictim 0 := by
    intro h
    have same := (actualOblation 0).mp ((sacrificialSense 0).mp h).2
    exact (Nat.ne_of_lt later) same
  have actual := (sacrificialSense passion).mpr ⟨fromFirst passion, (actualOblation passion).mpr rfl⟩
  exact ⟨⟨fromFirst 0, no⟩, ⟨fromFirst passion, actual⟩, fun all => no (all 0 (fromFirst 0))⟩

end Aquinas.ThePriestAndTheOffering
