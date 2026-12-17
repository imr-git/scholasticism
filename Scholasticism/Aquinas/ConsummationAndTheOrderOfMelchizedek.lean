import Scholasticism.Aquinas.ExpiationAndThePriestsPrayer

namespace Aquinas.ConsummationAndTheOrderOfMelchizedek

/-- III.22.5 arg. 1 and ad 1. Isaiah describes the saints as just. Revelation depicts the Lamb as their light. The need for consummation can continue after expiation. -/
theorem the_absence_of_future_fault_leaves_open_dependence_on_the_lamb_for_glory {Person : Type}
    (saint : Person)
    (guilty needsPardon illumined dependsForGlory : Person → Prop)
    (isaiah : ¬ guilty saint)
    (pardon : ∀ p, needsPardon p → guilty p)
    (lamp : illumined saint)
    (consummation : ∀ p, illumined p → dependsForGlory p) :
    (¬ needsPardon saint ∧ dependsForGlory saint) ∧ ¬ (∀ p, dependsForGlory p → needsPardon p) := by
  have no : ¬ needsPardon saint := fun h => isaiah (pardon saint h)
  have dep := consummation saint lamp
  exact ⟨⟨no, dep⟩, fun all => no (all saint dep)⟩

/-- III.22.5 arg. 2, s.c., co. and ad 2. The everlasting predicate
    can concern attainment by the beneficiaries. A single offering then
    suffices even though there is no repeated act at any later time. -/
theorem a_single_temporal_offering_can_ground_an_effect_at_every_later_stage :
    ∃ offered attained : Nat → Prop, (∃ t, offered t ∧ ∀ u, offered u → u = t) ∧
      (∀ t, 0 < t → attained t) ∧ ¬ (∀ t, attained t → offered t) := by
  obtain ⟨o, a, ⟨start, made, only⟩, later, noRepeat, continuing⟩ :=
    Aquinas.PriesthoodOfChrist.an_oblation_once_made_can_have_an_enduring_consummation
  exact ⟨o, a, ⟨start, made, only⟩, later, fun all => noRepeat (all 1 continuing)⟩

/-- III.22.5 co. and ad 3. In the legal figure the sacrifice outside and the entry within are distinct. Their spatial order supports the distinction of oblation and consummation. -/
theorem the_entry_into_the_sanctuary_distinguishes_offering_from_the_way_opened_to_others {Place Rite : Type}
    (sacrifice entry : Rite)
    (outside inside : Place)
    (whereAt : Rite → Place)
    (opensWay : Rite → Prop)
    (oblation : whereAt sacrifice = outside)
    (sanctuary : whereAt entry = inside)
    (distinct : outside ≠ inside)
    (access : opensWay entry) :
    sacrifice ≠ entry ∧ (∃ x, whereAt x = inside ∧ opensWay x) := by
  refine ⟨?_, ⟨entry, sanctuary, access⟩⟩
  intro same
  exact distinct (oblation.symm.trans ((congrArg whereAt same).trans sanctuary))

/-- III.22.5 arg. 3 and ad 3. Distinguish one entry per year from one entry over the entire history. The legal figure marks unity while falling short of unrepeatable efficacy. -/
theorem one_entry_in_each_year_is_compatible_with_many_entries_across_years {Event : Type}
    (entry : Nat → Event)
    (year : Event → Nat)
    (calendar : ∀ n, year (entry n) = n) :
    (∀ n m, entry n = entry m → n = m) ∧ entry 0 ≠ entry 1 := by
  have inj : ∀ n m, entry n = entry m → n = m := by
    intro n m eq
    exact (calendar n).symm.trans ((congrArg year eq).trans (calendar m))
  exact ⟨inj, fun same => Nat.zero_ne_one (inj 0 1 same)⟩

/-- III.22.6 arg. 1, s.c. and ad 1. The Psalm supplies the designation. Figuring superiority over Levi and exercising authority over Christ are different relations. -/
theorem naming_an_order_after_a_figure_does_not_subordinate_the_fulfilment_to_that_figure {Person : Type}
    (christ melchizedek levi : Person)
    (namedAfter figuresOver subordinate : Person → Person → Prop)
    (psalm : namedAfter christ melchizedek)
    (sign : figuresOver melchizedek levi)
    (source : ¬ subordinate christ melchizedek) :
    (namedAfter christ melchizedek ∧ figuresOver melchizedek levi) ∧ ¬ (∀ p q, namedAfter p q → subordinate p q) := by
  exact ⟨⟨psalm, sign⟩, fun all => source (all christ melchizedek psalm)⟩

/-- III.22.6 co. The tithe figured in Levi is the intermediate conclusion in the argument from Hebrews 7. -/
theorem abrahams_tithe_yields_levitical_precedence_only_under_the_rule_of_ancestral_representation {Person : Type}
    (abraham levi melchizedek : Person)
    (tithes descends figuredTithe precedes : Person → Person → Prop)
    (payment : tithes abraham melchizedek)
    (line : descends levi abraham)
    (solidarity : ∀ x p r, descends x p → tithes p r → figuredTithe x r)
    (office : ∀ p r, figuredTithe p r → precedes r p)
    (asymmetric : ∀ p q, precedes p q → ¬ precedes q p) :
    figuredTithe levi melchizedek ∧ precedes melchizedek levi ∧ ¬ precedes levi melchizedek := by
  obtain ⟨figurative, high⟩ := Aquinas.PriesthoodOfChrist.the_tithe_figures_precedence_over_the_levitical_priesthood abraham levi melchizedek tithes descends figuredTithe precedes payment line solidarity office
  exact ⟨figurative, high, asymmetric melchizedek levi high⟩

/-- III.22.6 arg. 2 and ad 2. The Law more vividly figures the oblation; bread and wine figure the communicants’ participation and unity. -/
theorem the_two_priestly_figures_reverse_order_when_the_aspect_of_comparison_changes {Aspect Figure : Type}
    (legal breadWine : Figure)
    (oblation communion : Aspect)
    (clearer : Aspect → Figure → Figure → Prop)
    (blood : clearer oblation legal breadWine)
    (sharing : clearer communion breadWine legal)
    (asymmetric : ∀ a x y, clearer a x y → ¬ clearer a y x) :
    oblation ≠ communion ∧ ¬ (∀ a, clearer a legal breadWine) ∧ ¬ (∀ a, clearer a breadWine legal) := by
  have no1 := asymmetric communion breadWine legal sharing
  have no2 := asymmetric oblation legal breadWine blood
  exact ⟨fun same => no1 (same ▸ blood), fun all => no1 (all communion), fun all => no2 (all oblation)⟩

/-- III.22.6 arg. 3 and ad 3. Scriptural silence about a figure does not transfer actual eternity to him. Likeness and personal identity remain distinct. -/
theorem silence_about_parentage_does_not_identify_the_historical_priest_with_the_eternal_son {Person : Type}
    (historical son : Person)
    (recorded hasBeginning : Person → Prop)
    (resembles : Person → Person → Prop)
    (silence : ¬ recorded historical)
    (created : hasBeginning historical)
    (eternity : ¬ hasBeginning son)
    (figure : resembles historical son) :
    (¬ recorded historical ∧ resembles historical son) ∧ historical ≠ son ∧ ¬ (∀ p, ¬ recorded p → ¬ hasBeginning p) := by
  exact ⟨⟨silence, figure⟩, fun same => eternity (same ▸ created), fun all => all historical silence created⟩

/-- III.22.5 arg. 3 and ad 3. Even granting the objection its interval, an inference about enduring efficacy requires an additional simultaneity premise. -/
theorem an_interval_without_a_new_exercise_of_the_human_office_does_not_interrupt_the_oblations_effect {Time : Type}
    (offeringTime interval : Time)
    (offered attained : Time → Prop)
    (efficaciousAt : Time → Time → Prop)
    (made : offered offeringTime)
    (distinct : offeringTime ≠ interval)
    (onlyOnce : ∀ t, offered t → t = offeringTime)
    (remains : efficaciousAt offeringTime interval)
    (participation : ∀ s t, offered s → efficaciousAt s t → attained t) :
    (attained interval ∧ ¬ offered interval) ∧ ¬ (∀ t, attained t → offered t) := by
  have benefit := participation offeringTime interval made remains
  have no : ¬ offered interval := fun h => distinct (onlyOnce interval h).symm
  exact ⟨⟨benefit, no⟩, fun all => no (all interval benefit)⟩

/-- III.22.6 ad 3. Aquinas takes the Son to be without a father in earthly birth and without a mother in divine generation. These descriptions leave both positive relations in their respective orders. -/
theorem the_two_nativities_supply_different_grounds_for_the_parental_descriptions_of_the_son {Order : Type}
    (earth heaven : Order)
    (hasFather hasMother : Order → Prop)
    (earthly : hasMother earth ∧ ¬ hasFather earth)
    (eternal : hasFather heaven ∧ ¬ hasMother heaven) :
    earth ≠ heaven ∧ ¬ (∀ k, ¬ hasFather k) ∧ ¬ (∀ k, ¬ hasMother k) := by
  exact ⟨fun eq => earthly.2 (eq ▸ eternal.1), fun none => none heaven eternal.1,
    fun none => none earth earthly.1⟩

end Aquinas.ConsummationAndTheOrderOfMelchizedek
