import Scholasticism.Aquinas.OriginFromTheFatherAndTheArgumentForTheFilioque

namespace Aquinas.Prima

/-- ST I. 36.3, arg. 1 Does every mediation remove immediacy. -/
theorem equating_through_with_nonimmediacy_in_every_respect_would_exclude_immediate_origin_from_the_father
    (Kind : Type)
    (father : Kind)
    (immediate throughAnother : Kind → Prop)
    (direct : immediate father)
    (exclusion : ∀ x, throughAnother x → ¬ immediate x)
    : ¬ throughAnother father := fun h => exclusion _ h direct

/-- ST I. 36.3, arg. 2 What the maxim about the cause would require. -/
theorem greater_dependence_on_the_father_follows_from_reception_only_if_every_received_power_is_weaker
    (Person : Type)
    (father son : Person)
    (receives greater : Person → Person → Prop)
    (origin : receives son father)
    (equalPower : ¬ greater father son)
    : ¬ (∀ a b, receives b a → greater a b) := fun all => equalPower (all _ _ origin)

/-- ST I. 36.3, arg. 3 A temporal reading of through. -/
theorem requiring_a_gap_between_generation_and_procession_would_contradict_the_spirits_eternal_procession
    (Kind : Type)
    (born proceeds : Kind → Prop)
    (temporalOrder : Prop)
    (meaning : temporalOrder → (∃ t, born t ∧ ¬ proceeds t))
    (eternity : ∀ t, proceeds t)
    : ¬ temporalOrder := by
  intro h
  obtain ⟨t,_,absent⟩ := meaning h
  exact absent (eternity t)

/-- ST I. 36.3, arg. 4 The king and his bailiff. -/
theorem an_unrestricted_converse_for_acts_through_would_force_the_unaccepted_reverse_formula
    (Person : Type)
    (father son : Person)
    (through : Person → Person → Prop)
    (converse : ∀ x y, through x y → through y x)
    (reverse : ¬ through son father)
    : ¬ through father son := fun h => reverse (converse _ _ h)

/-- ST I. 36.3, s. c. The prayer that closes Hilary’s treatise. -/
theorem hilarys_prayer_names_the_father_as_source_and_the_only_begotten_as_the_one_through_whom_the_spirit_is
    (Person : Type)
    (father son spirit : Person)
    (fromSource through : Person → Person → Prop)
    (comprehendsMode : Person → Prop)
    (prayer : fromSource spirit father ∧ through spirit son)
    (limit : ¬ comprehendsMode spirit)
    : (fromSource spirit father ∧ through spirit son) ∧ ¬ (∀ x, through x son → comprehendsMode x) := ⟨prayer,fun all => limit (all _ prayer.2)⟩

/-- ST I. 36.3, co. The artisan’s purpose, art and commission. -/
theorem the_end_the_art_and_the_order_of_another_can_explain_an_artisans_action_in_different_respects
    (Kind : Type)
    (gain art order : Kind)
    (explanatory : Kind → Prop)
    (kindOf : Kind → Kind)
    (examples : explanatory gain ∧ explanatory art ∧ explanatory order)
    (distinction : kindOf gain ≠ kindOf art ∧ kindOf art ≠ kindOf order)
    : (explanatory gain ∧ explanatory art ∧ explanatory order) ∧ ¬ (∀ x y, explanatory x → explanatory y → kindOf x = kindOf y) := ⟨examples,fun all => distinction.1 (all _ _ examples.1 examples.2.1)⟩

/-- ST I. 36.3, co. The hammer and the finished work. -/
theorem acting_through_a_hammer_makes_the_hammer_a_principle_at_the_effect_without_making_it_the_reason_the_artisan_acts
    (Kind : Type)
    (hammer artisan work : Kind)
    (helpsProduce directs : Kind → Kind → Prop)
    (getsPower : Kind → Kind → Prop)
    (instrument : helpsProduce hammer work ∧ getsPower hammer artisan)
    (choice : ¬ directs hammer artisan)
    : (helpsProduce hammer work ∧ getsPower hammer artisan) ∧ ¬ (∀ x, helpsProduce x work → directs x artisan) := ⟨instrument,fun all => choice (all _ instrument.1)⟩

/-- ST I. 36.3, co. The personal order in the formula. -/
theorem the_father_through_the_son_depends_on_the_order_of_communication_of_the_one_spirative_power
    (Person : Type)
    (father son spirit : Person)
    (communicates spirates : Person → Person → Prop)
    (through : Person → Person → Person → Prop)
    (gift : communicates father son)
    (filial : spirates son spirit)
    (mediation : ∀ a c x, communicates a c → spirates c x → through a c x)
    (underived : ¬ communicates son father)
    (rightSense : through son father spirit → communicates son father)
    : through father son spirit ∧ ¬ through son father spirit := ⟨the_father_spirates_through_the_son Person father son spirit communicates spirates through gift filial mediation,fun h => underived (rightSense h)⟩

/-- ST I. 36.3, ad 1 Adam, Eve and Abel. -/
theorem an_immediate_parent_and_a_two_step_origin_can_both_belong_to_abel_through_different_relations
    (Person : Type)
    (adam eve abel : Person)
    (fromSource : Person → Person → Prop)
    (paternity : fromSource abel adam)
    (maternity : fromSource abel eve)
    (derivation : fromSource eve adam)
    : (fromSource abel adam ∧ (∃ p, fromSource abel p ∧ fromSource p adam)) ∧ ¬ (∀ x y, (∃ p, fromSource x p ∧ fromSource p y) → ¬ fromSource x y) := by
  have path : ∃ p, fromSource abel p ∧ fromSource p adam := ⟨eve,maternity,derivation⟩
  exact ⟨⟨paternity,path⟩,fun all => all abel adam path paternity⟩

/-- ST I. 36.3, ad 1 Agents and their power. -/
theorem the_distinction_of_spirating_persons_does_not_supply_an_intervening_second_power
    (Person Kind : Type)
    (father son : Person)
    (power : Person → Kind)
    (fromSource : Person → Person → Prop)
    (generation : fromSource son father)
    (unity : power son = power father)
    (distinct : son ≠ father)
    : (fromSource son father ∧ power son = power father) ∧ ¬ (∀ x y, x ≠ y → power x ≠ power y) := ⟨⟨generation,unity⟩,fun all => all _ _ distinct unity⟩

/-- ST I. 36.3, ad 2 Equal efficacy and the Father’s principality. -/
theorem identity_of_the_spirative_power_grounds_equal_efficacy_even_though_the_son_receives_it_from_the_father
    (Kind Person : Type)
    (father son : Person)
    (power : Person → Kind)
    (efficacy : Kind → Nat)
    (has hasFromFather : Kind → Prop)
    (life : Kind)
    (atTime : Kind → Prop)
    (one : power father = power son)
    (lifeGift : has life)
    (spirative : has (power son))
    (reception : ∀ x, has x → hasFromFather x)
    (eternal : ∀ t, atTime t)
    : (efficacy (power father) = efficacy (power son) ∧ hasFromFather (power son)) ∧ ¬ (∃ t, ¬ atTime t) := by
  have h := Lombard.the_sons_possession_of_spirative_power_and_the_source_of_all_he_has_explain_the_fathers_principality life (power son) has hasFromFather atTime lifeGift spirative reception eternal
  exact ⟨⟨congrArg efficacy one,h.2.1⟩,h.2.2⟩

/-- ST I. 36.3, ad 3 Order without an interval. -/
theorem coeternal_generation_and_communicated_spiration_leave_no_stage_of_the_father_spirating_without_the_son
    (Kind : Type)
    (born fatherSpirates sonSpirates : Kind → Prop)
    (coeternal : ∀ t, born t)
    (source : ∀ t, fatherSpirates t)
    (communicates : ∀ t, born t → fatherSpirates t → sonSpirates t)
    : (∀ t, sonSpirates t) ∧ ¬ (∃ t, fatherSpirates t ∧ ¬ sonSpirates t) := ⟨fun t => communicates t (coeternal t) (source t),Lombard.no_interval_between_spirations born fatherSpirates sonSpirates coeternal communicates⟩

/-- ST I. 36.3, ad 4 Why a bailiff can act by the king. -/
theorem the_bailiff_and_the_hammer_distinguish_personal_agency_from_a_purely_instrumental_role
    (Kind : Type)
    (bailiff hammer : Kind)
    (ordered selfAgent actsBy : Kind → Prop)
    (office : ordered bailiff ∧ selfAgent bailiff)
    (tool : ordered hammer ∧ ¬ selfAgent hammer)
    (agency : ∀ x, actsBy x ↔ ordered x ∧ selfAgent x)
    : (actsBy bailiff ∧ ¬ actsBy hammer) ∧ ¬ (∀ x, ordered x → actsBy x) := by
  have n : ¬ actsBy hammer := fun h => tool.2 ((agency _).mp h).2
  exact ⟨⟨(agency _).mpr office,n⟩,fun all => n (all _ tool.1)⟩

/-- ST I. 36.3, ad 4 The limit of the royal comparison. -/
theorem the_order_that_can_be_reversed_between_distinct_powers_cannot_be_transferred_to_a_single_power
    (Person Kind : Type)
    (father son : Person)
    (power : Person → Kind)
    (receives : Person → Person → Prop)
    (prior : Kind → Kind → Prop)
    (subjects : receives son father)
    (same : power father = power son)
    (strict : ∀ x, ¬ prior x x)
    : receives son father ∧ ¬ prior (power son) (power father) := by
  refine ⟨subjects,?_⟩
  rw [same]
  exact strict _

end Aquinas.Prima
