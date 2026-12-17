import Scholasticism.Aquinas.TheNamesOfTheMakerAndTheGrammarOfGenesis

namespace Aquinas.Prima

/-- ST I. 74.3, ad 4 An attributed wind and the Spirit. -/
theorem attributing_a_wind_to_god_does_not_identify_the_wind_with_god_or_ascribe_its_motion_to_him
    (Kind : Type)
    (sender wind : Kind)
    (moves : Kind → Prop)
    (sends : Kind → Kind → Prop)
    (source : sends sender wind)
    (moving : moves wind)
    (immobile : ¬ moves sender)
    : (sender ≠ wind ∧ sends sender wind) ∧ ¬ (∀ x y, sends x y → moves y → moves x) := by
  exact ⟨⟨fun e => immobile (e ▸ moving),source⟩,fun all => immobile (all _ _ source moving)⟩

/-- ST I. 74.3, ad 4 The brooding bird and baptismal water. -/
theorem giving_the_waters_a_capacity_for_life_and_signifying_rebirth_by_water_have_distinct_terms
    (Kind : Type)
    (animal baptised : Kind)
    (throughWater naturallyAlive reborn : Kind → Prop)
    (brood : throughWater animal ∧ naturallyAlive animal)
    (scope : ¬ reborn animal)
    (sacrament : throughWater baptised ∧ reborn baptised)
    : (animal ≠ baptised ∧ naturallyAlive animal ∧ reborn baptised) ∧ ¬ (∀ x, throughWater x → reborn x) := by
  exact ⟨⟨fun e => scope (e ▸ sacrament.2),brood.2,sacrament.2⟩,fun all => scope (all _ brood.1)⟩

/-- ST I. 74.3, ad 5 The clauses in Genesis 1:6--7. -/
theorem the_firmaments_two_verbal_clauses_reverse_their_relative_position_between_the_greek_and_the_hebrew_latin_order
    (Kind : Type)
    (greekVault latinVault latinLights : Kind)
    (making summary : Kind → Nat)
    (greek : summary greekVault < making greekVault)
    (latin : making latinVault < summary latinVault)
    (lights : summary latinLights < making latinLights)
    : (greekVault ≠ latinVault ∧ latinVault ≠ latinLights) ∧ ¬ (∀ x, summary x < making x) := by
  refine ⟨⟨?_,?_⟩,fun all => (Nat.not_lt_of_ge (Nat.le_of_lt latin)) (all latinVault)⟩
  · intro e
    subst greekVault
    omega
  · intro e
    subst latinVault
    omega

/-- ST I. 74.3, ad 5 The threefold being of one work. -/
theorem one_work_can_be_considered_in_the_word_in_angelic_knowledge_and_in_its_own_nature_without_three_created_firmaments
    (Kind Person : Type)
    (word angelic natural : Kind)
    (vault : Person)
    (intended : Kind → Person)
    (rank : Kind → Nat)
    (common : intended word = vault ∧ intended angelic = vault ∧ intended natural = vault)
    (order : rank word < rank angelic ∧ rank angelic < rank natural)
    : (intended word = intended natural ∧ intended angelic = intended natural) ∧ word ≠ angelic ∧ angelic ≠ natural ∧ word ≠ natural := by
  have different : ∀ x y, rank x < rank y → x ≠ y := fun x y h e => Nat.ne_of_lt h (congrArg rank e)
  exact ⟨⟨common.1.trans common.2.2.symm,common.2.1.trans common.2.2.symm⟩,different _ _ order.1,different _ _ order.2,different _ _ (Nat.lt_trans order.1 order.2)⟩

/-- ST I. 74.3, ad 5 A knower and a maker of the same work. -/
theorem an_angel_may_know_the_visible_work_whose_maker_the_narration_names_as_god
    (Person Kind : Type)
    (god angel : Person)
    (vault : Kind)
    (makes knows : Person → Kind → Prop)
    (angelic : Person → Prop)
    (maker : makes god vault)
    (unique : ∀ p q w, makes p w → makes q w → p = q)
    (different : ∀ p, angelic p → p ≠ god)
    (spirit : angelic angel)
    (cognition : knows angel vault)
    : (knows angel vault ∧ ¬ makes angel vault) ∧ ¬ (∀ p w, knows p w → makes p w) := by
  have n := the_making_clause_excludes_a_rival_creator Person Kind god vault makes angelic maker unique different angel spirit
  exact ⟨⟨cognition,n⟩,fun all => n (all _ _ cognition)⟩

/-- ST I. 74.3, ad 6 The angelic interpretation of morning and evening. -/
theorem the_morning_and_evening_knowledge_of_one_work_can_use_distinct_terms_without_two_temporal_parts_of_its_existence
    (Kind Person : Type)
    (work : Kind)
    (exemplar nature : Person)
    (originates terminates morning evening : Kind → Person → Prop)
    (source : originates work exemplar)
    (formed : terminates work nature)
    (prior : ∀ x f, originates x f → morning x f)
    (completed : ∀ x f, terminates x f → evening x f)
    (distinct : exemplar ≠ nature)
    : (morning work exemplar ∧ evening work nature) ∧ ¬ (∀ f g, morning work f → evening work g → f = g) := by
  have h := morning_and_evening_knowledge_of_one_creature Kind Person work exemplar nature originates terminates morning evening source formed prior completed
  exact ⟨h,fun all => distinct (all _ _ h.1 h.2)⟩

/-- ST I. 74.3, ad 6 Daylight and the natural day. -/
theorem an_interior_evening_can_bound_daylight_without_ending_the_whole_interval_from_one_morning_to_the_next
    (dawn noon evening nextDawn : Nat)
    (sequence : dawn < noon ∧ noon < evening ∧ evening < nextDawn)
    : (dawn < evening ∧ evening < nextDawn ∧ evening ≠ nextDawn) ∧ (noon ≠ dawn ∧ noon ≠ evening) := by omega

/-- ST I. 74.3, ad 7 One day as a measure. -/
theorem twenty_four_hours_can_measure_the_whole_day_when_daylight_and_darkness_have_unequal_lengths
    (light dark : Nat)
    (unequal : light = 15 ∧ dark = 9)
    : light + dark = 24 ∧ light ≠ dark ∧ light + dark = 12 + 12 := by omega

/-- ST I. 74.3, ad 7 Daily return, weekly recurrence and the eighth day. -/
theorem one_week_can_return_to_the_initial_day_name_without_identifying_its_first_and_eighth_occurrences
    (Kind : Type)
    (first seventh eighth : Kind)
    (following : Kind → Kind)
    (name : Kind → Kind)
    (date : Kind → Nat)
    (after : following seventh = eighth)
    (cycle : name (following seventh) = name first)
    (elapsed : date eighth = date first + 7)
    : (name eighth = name first ∧ first ≠ eighth) ∧ ¬ (∀ x y, name x = name y → x = y) := by
  have h := the_eighth_day_returns_to_the_weekly_beginning Kind first seventh eighth following name after cycle
  have n : first ≠ eighth := by
    intro e
    have := congrArg date e
    omega
  exact ⟨⟨h,n⟩,fun all => n (all _ _ h.symm)⟩

end Aquinas.Prima
