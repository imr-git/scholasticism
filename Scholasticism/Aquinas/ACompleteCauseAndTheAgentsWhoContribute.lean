import Scholasticism.Aquinas.OneFieldOfActionAndItsManyParts

namespace Aquinas.Prima

/-- ST I. 52.3, arg. 1 The inference from the absence of filling. -/
theorem the_failure_to_fill_space_removes_one_obstacle_to_colocation_but_does_not_by_itself_dispose_of_every_obstacle
    (Kind : Type)
    (pair : Kind)
    (fills blocks canShare : Kind → Prop)
    (incorporeal : ¬ fills pair)
    (onlyObstacle : ∀ c, blocks c → fills c)
    (possibility : ∀ c, ¬ blocks c → canShare c)
    : ¬ blocks pair ∧ canShare pair := by
  have no := fun h => incorporeal (onlyObstacle _ h)
  exact ⟨no,possibility _ no⟩

/-- ST I. 52.3, arg. 2 Is shared presence easier for more similar natures. -/
theorem the_argument_from_the_more_dissimilar_pair_requires_monotonicity_of_colocation_in_respect_of_similarity
    (Kind : Type)
    (mixed pair : Kind)
    (likeness : Kind → Nat)
    (share : Kind → Prop)
    (mixedCase : share mixed)
    (ranking : likeness mixed < likeness pair)
    (parity : ∀ x y, share x → likeness x < likeness y → share y)
    : share pair ∧ mixed ≠ pair := by
  exact ⟨parity _ _ mixedCase ranking,fun e => by subst pair; exact Nat.lt_irrefl _ ranking⟩

/-- ST I. 52.3, arg. 3 Two spiritual relations to the afflicted body. -/
theorem bodily_affliction_and_the_souls_informing_the_body_would_imply_two_complete_spiritual_occupants_only_by_equating_their_causal_roles
    (Person Kind : Type)
    (demon : Person)
    (patient : Kind)
    (reported affects indwells : Person → Kind → Prop)
    (creator : Person → Prop)
    (report : reported demon patient)
    (influence : affects demon patient)
    (created : ¬ creator demon)
    (unique : ∀ x y, indwells x y → creator x)
    : (reported demon patient ∧ affects demon patient ∧ ¬ indwells demon patient) ∧ ¬ (∀ x y, affects x y → indwells x y) := by
  have h := Lombard.the_gospels_report_of_entry_into_a_person_does_not_itself_identify_substantial_entry_into_the_mind demon patient reported affects indwells creator report influence created unique
  exact ⟨h.1,fun all => h.1.2.2 (all _ _ influence)⟩

/-- ST I. 52.3, s. c. The comparison with a living body. -/
theorem the_single_animating_soul_of_one_body_furnishes_an_analogy_only_if_definite_angelic_location_has_the_same_unifying_condition
    (Person Kind : Type)
    (soul helper : Person)
    (body : Kind)
    (informs operates : Person → Kind → Prop)
    (life : informs soul body)
    (unicity : ∀ x, informs x body → x = soul)
    (agents : operates soul body ∧ operates helper body)
    (distinct : soul ≠ helper)
    : (informs soul body ∧ ((∀ x y, informs x body → informs y body → x = y) ∧ (∃ x y, operates x body ∧ operates y body ∧ x ≠ y))) ∧ ¬ informs helper body := by
  exact ⟨⟨life,fun x y hx hy => (unicity _ hx).trans (unicity _ hy).symm,⟨soul,helper,agents.1,agents.2,distinct⟩⟩,fun h => distinct (unicity _ h).symm⟩

/-- ST I. 52.3, co. The causal principle doing the work. -/
theorem two_complete_immediate_occupants_of_one_field_coincide_under_the_unity_of_its_proximate_cause
    (Person Kind : Type)
    (assigned : Person)
    (place : Kind)
    (located complete : Person → Kind → Prop)
    (effect : Kind → Kind)
    (actual : located assigned place)
    (contact : ∀ x p, located x p → complete x (effect p))
    (uniqueness : ∀ x y e, complete x e → complete y e → x = y)
    : (∀ x, located x place → x = assigned) ∧ (∃ x, located x place ∧ (∀ y, located y place → y = x)) := by
  have uni := uniqueness_of_a_complete_immediate_cause Person Kind located complete effect contact uniqueness
  have one := fun x (h : located x place) => uni x assigned place h actual
  exact ⟨one,⟨assigned,actual,one⟩⟩

/-- ST I. 52.3, co. Logical sufficiency and one proximate cause. -/
theorem two_distinct_sufficient_conditions_in_a_disjunction_show_why_uniqueness_is_a_metaphysical_premise

    : (∀ p q : Prop, (p → p ∨ q) ∧ (q → p ∨ q)) ∧ ¬ (∀ p q : Prop, (p → p ∨ q) → (q → p ∨ q) → (p ↔ q)) := by
  refine ⟨fun _ _ => ⟨Or.inl,Or.inr⟩,?_⟩
  intro collapse
  exact (collapse True False Or.inl Or.inr).1 True.intro

/-- ST I. 52.3, co. The ship drawn by several agents. -/
theorem the_pullers_collective_sufficiency_is_compatible_with_the_insufficiency_of_every_puller_taken_separately
    (left right needed : Nat)
    (limits : left < needed ∧ right < needed)
    (collective : needed ≤ left + right)
    : (needed ≤ left + right ∧ ¬ needed ≤ left ∧ ¬ needed ≤ right) ∧ ¬ (∀ x y : Nat, needed ≤ x + y → needed ≤ x ∨ needed ≤ y) := by
  refine ⟨⟨collective,Nat.not_le_of_lt limits.1,Nat.not_le_of_lt limits.2⟩,?_⟩
  intro rule
  exact (rule left right collective).elim (Nat.not_le_of_lt limits.1) (Nat.not_le_of_lt limits.2)

/-- ST I. 52.3, ad 1 Why the first obstacle is dispensable. -/
theorem the_distinct_complete_spirits_cannot_share_the_field_on_a_causal_account_even_though_neither_fills_it_as_a_body
    (Person Kind : Type)
    (a b : Person)
    (place : Kind)
    (located fills : Person → Kind → Prop)
    (distinct : a ≠ b)
    (immaterial : ¬ fills a place ∧ ¬ fills b place)
    (unified : ∀ x y, located x place → located y place → x = y)
    : (¬ (located a place ∧ located b place) ∧ (¬ fills a place ∧ ¬ fills b place)) ∧ ¬ (¬ (located a place ∧ located b place) → fills a place ∨ fills b place) := by
  have no := fun h : located a place ∧ located b place => distinct (unified _ _ h.1 h.2)
  exact ⟨⟨no,immaterial⟩,fun rule => (rule no).elim immaterial.1 immaterial.2⟩

/-- ST I. 52.3, ad 2 Why the mixed case does not yield a second angel. -/
theorem one_bodily_occupant_and_one_agent_present_by_power_are_compatible_with_uniqueness_in_each_mode
    (Kind : Type)
    (body angel : Kind)
    (physical operative : Kind → Prop)
    (mixed : physical body ∧ operative angel)
    (distinct : body ≠ angel)
    (uniqueness : ∀ x, operative x → x = angel)
    : (∃ x y, physical x ∧ operative y ∧ x ≠ y) ∧ ¬ (∃ x y, operative x ∧ operative y ∧ x ≠ y) := by
  exact ⟨⟨body,angel,mixed.1,mixed.2,distinct⟩,fun ⟨x,y,h,k,no⟩ => no ((uniqueness _ h).trans (uniqueness _ k).symm)⟩

/-- ST I. 52.3, ad 3 Formal constitution and external influence. -/
theorem the_form_of_a_body_and_an_external_agent_affecting_it_are_distinct_in_the_very_respect_needed_for_the_comparison
    (Person Kind : Type)
    (soul demon : Person)
    (body : Kind)
    (informs affects related : Person → Kind → Prop)
    (life : informs soul body)
    (affliction : affects demon body ∧ ¬ informs demon body)
    (formRelation : ∀ x y, informs x y → related x y)
    (effort : ∀ x y, affects x y → related x y)
    : (related soul body ∧ related demon body) ∧ (soul ≠ demon ∧ ¬ (∀ x, related x body → informs x body)) := by
  have h := effort _ _ affliction.1
  exact ⟨⟨formRelation _ _ life,h⟩,fun e => affliction.2 (e ▸ life),fun all => affliction.2 (all _ h)⟩

end Aquinas.Prima
