import Scholasticism.Aquinas.ExhortationTheObjectOfDesireAndTheSourceOfWilling

namespace Aquinas.Prima

/-- ST I. 106.3, arg. 1 Prophecy in the assembly. -/
theorem pauls_permission_for_prophets_to_speak_in_turn_can_allow_a_superior_in_office_to_learn_from_another
    (Person : Type)
    (speaker hearer : Person)
    (office : Person → Nat)
    (learnsFrom : Person → Person → Prop)
    (instruction : learnsFrom hearer speaker)
    (rank : office speaker < office hearer)
    : (∃ a b, learnsFrom a b ∧ office b < office a) ∧ ¬ (∀ a b, learnsFrom a b → office a ≤ office b) := by
  exact ⟨⟨hearer,speaker,instruction,rank⟩,fun all => Nat.not_le_of_lt rank (all _ _ instruction)⟩

/-- ST I. 106.3, arg. 2 The leap from visible to spiritual works. -/
theorem a_divine_exception_in_one_order_does_not_automatically_supply_an_exception_in_the_other_order_it_established
    (Domain : Type)
    (bodies spirits : Domain)
    (instituted hasException : Domain → Prop)
    (origins : instituted bodies ∧ instituted spirits)
    (contrast : hasException bodies ∧ ¬ hasException spirits)
    : bodies ≠ spirits ∧ ¬ (∀ a b, instituted a → instituted b → hasException a → hasException b) := by
  exact ⟨fun e => contrast.2 (e ▸ contrast.1),fun all => contrast.2 (all _ _ origins.1 origins.2 contrast.1)⟩

/-- ST I. 106.3, arg. 3 The information that bypassing would supply. -/
theorem a_lower_angel_receiving_a_truth_without_an_intermediary_can_teach_that_intermediary_only_if_it_lacks_that_truth
    (Angel Truth : Type)
    (highest middle lowest : Angel)
    (message : Truth)
    (tells : Angel → Angel → Truth → Prop)
    (already : Angel → Truth → Prop)
    (enlightens : Angel → Angel → Truth → Prop)
    (route : tells highest lowest message ∧ ¬ tells highest middle message)
    (prior : already middle message)
    (novelty : ∀ a b t, enlightens a b t → ¬ already b t)
    : (tells highest lowest message ∧ ¬ tells highest middle message) ∧ ¬ enlightens lowest middle message := by
  exact ⟨route,fun h => novelty _ _ _ h prior⟩

/-- ST I. 106.3, s. c. The law of hierarchical mediation. -/
theorem the_dionysian_rule_excluding_reverse_illumination_presupposes_a_strict_relation_between_orders
    (Angel : Type)
    (higher lower : Angel)
    (above enlightens : Angel → Angel → Prop)
    (standing : above higher lower)
    (strict : ∀ a b, above a b → ¬ above b a)
    (office : ∀ a b, enlightens a b → above a b)
    : above higher lower ∧ ¬ enlightens lower higher := by
  have n := angelic_illumination_obeys_the_order_of_intellectual_rank Angel higher lower above enlightens standing strict office
  exact ⟨standing,n⟩

/-- ST I. 106.3, co. The prince’s command. -/
theorem obeying_the_prince_can_require_bypassing_a_governor_without_leaving_the_higher_order_of_authority
    (Act : Type)
    (deed : Act)
    (localScope court sovereign : Act → Prop)
    (localOrder : ∀ a, localScope a → court a)
    (crown : ∀ a, court a → sovereign a)
    (instruction : court deed ∧ ¬ localScope deed)
    : (∀ a, localScope a → sovereign a) ∧ sovereign deed ∧ ¬ (∀ a, sovereign a → localScope a) := by
  exact a_deed_outside_a_householders_order_can_belong_to_the_city_and_kingdom_without_overturning_either_inclusion Act deed localScope court sovereign localOrder crown instruction

/-- ST I. 106.3, co. What purpose would the reversal serve?. -/
theorem a_visible_exception_can_serve_as_a_sign_to_human_beings_while_a_hidden_reversal_cannot_serve_them_in_that_way
    (Event : Type)
    (bodily hidden : Event)
    (visible sign higherPurpose dispensed : Event → Prop)
    (signWorks : visible bodily ∧ sign bodily)
    (unseen : ¬ visible hidden)
    (needsManifestation : ∀ e, sign e → visible e)
    (noOther : higherPurpose hidden → sign hidden)
    (purposeful : ∀ e, dispensed e → higherPurpose e)
    : (sign bodily ∧ ¬ sign hidden) ∧ ¬ dispensed hidden := by
  have n := fun h => unseen (needsManifestation _ h)
  exact ⟨⟨signWorks.2,n⟩,fun x => n (noOther (purposeful _ x))⟩

/-- ST I. 106.3, ad 1 The missing negative in two online English texts. -/
theorem unequal_knowledge_across_subjects_can_reverse_a_church_rank_without_the_earthly_hierarchy_perfectly_reproducing_the_heavenly_one
    (Person Subject : Type)
    (higher lower : Person)
    (field another : Subject)
    (office : Person → Nat)
    (understanding : Person → Subject → Nat)
    (grade : office lower < office higher)
    (latter : understanding higher field < understanding lower field)
    (former : understanding lower another < understanding higher another)
    : (office lower < office higher ∧ understanding higher field < understanding lower field) ∧ field ≠ another ∧ ¬ (∀ a b t, office a < office b → understanding a t ≤ understanding b t) := by
  refine ⟨⟨grade,latter⟩,?_,fun all => Nat.not_le_of_lt latter (all _ _ _ grade)⟩
  intro eq
  subst another
  exact Nat.lt_asymm latter former

/-- ST I. 106.3, ad 2 Why the analogy fails. -/
theorem two_divinely_established_orders_can_differ_in_whether_a_visible_departure_would_instruct_human_beings
    (Domain : Type)
    (bodily spiritual : Domain)
    (divine visibleSign : Domain → Prop)
    (origin : divine bodily ∧ divine spiritual)
    (instruction : visibleSign bodily ∧ ¬ visibleSign spiritual)
    : (divine spiritual ∧ ¬ visibleSign spiritual) ∧ ¬ (∀ d, divine d → visibleSign d) ∧ bodily ≠ spiritual := by
  exact ⟨⟨origin.2,instruction.2⟩,fun all => instruction.2 (all _ origin.2),fun eq => instruction.2 (eq ▸ instruction.1)⟩

/-- ST I. 106.3, ad 3 A will regulated by law. -/
theorem a_voluntary_turn_of_attention_can_obey_a_binding_order_without_becoming_an_indiscriminate_choice_of_any_route
    (Route : Type)
    (taught reversal : Route)
    (chooses lawful : Route → Prop)
    (actual : chooses taught)
    (rule : ∀ r, chooses r → lawful r)
    (forbidden : ¬ lawful reversal)
    : (chooses taught ∧ lawful taught) ∧ ¬ chooses reversal ∧ ¬ (∀ r, chooses r) := by
  have n := fun c => forbidden (rule _ c)
  exact ⟨⟨actual,rule _ actual⟩,n,fun all => n (all _)⟩

end Aquinas.Prima
