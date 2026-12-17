import Scholasticism.Aquinas.TheBeginningOfAnIntellectualLifeAndItsEndurance

namespace Aquinas.Prima

/-- ST I. 61.3, arg. 1 The ages in Jerome’s commentary on Titus. -/
theorem the_ages_of_service_in_jeromes_commentary_cannot_be_counted_by_the_terrestrial_cycles_they_are_supposed_to_precede
    (Kind : Type)
    (service firstCycle : Kind)
    (prior : Kind → Kind → Prop)
    (inCycles serves : Kind → Prop)
    (earlier : prior service firstCycle)
    (atService : serves service)
    (first : ∀ t, inCycles t → ¬ prior t firstCycle)
    (begins : inCycles firstCycle)
    : (serves service ∧ ¬ inCycles service) ∧ service ≠ firstCycle ∧ ¬ (∀ s, serves s → inCycles s) := by
  exact Lombard.the_ages_proposed_by_readers_of_jerome_would_have_to_extend_beyond_the_cycles_of_the_world service firstCycle prior inCycles serves earlier atService first begins

/-- ST I. 61.3, arg. 1 Gregory’s sequence in the Nativity oration. -/
theorem gregorys_two_creations_are_ordered_once_the_divine_conception_is_taken_as_its_accomplished_work
    (Kind : Type)
    (heavenly visible : Kind)
    (conception work : Kind → Nat)
    (first : conception heavenly < conception visible)
    (made : work heavenly = conception heavenly ∧ work visible = conception visible)
    : work heavenly < work visible ∧ heavenly ≠ visible := by
  exact ⟨by simpa [made.1,made.2] using first,fun e => Nat.ne_of_lt first (congrArg conception e)⟩

/-- ST I. 61.3, arg. 2 What counts as intermediate. -/
theorem intermediate_rank_implies_an_intermediate_time_only_if_the_order_of_natures_is_preserved_by_the_proposed_temporal_scale
    (Person : Type)
    (angel matter : Person)
    (rank : Person → Person → Prop)
    (starts : Person → Nat)
    (dignity : rank angel matter)
    (sameBeginning : starts angel = starts matter)
    : (rank angel matter ∧ ¬ starts angel < starts matter) ∧ ¬ (∀ x y, rank x y → starts x < starts y) := by
  have o := Lombard.priority_in_dignity_need_not_be_priority_in_time angel matter starts rank dignity sameBeginning
  exact ⟨o,fun f => o.2 (f _ _ o.1)⟩

/-- ST I. 61.3, arg. 3 The days of Genesis. -/
theorem an_increase_in_ontological_distance_does_not_by_itself_give_a_direction_to_the_interval_between_creations
    (Kind : Type)
    (angel matter formed : Kind)
    (starts : Kind → Nat)
    (moreDistant : Kind → Kind → Prop)
    (days : starts matter < starts formed)
    (same : starts angel = starts matter)
    (difference : moreDistant angel formed)
    : (starts angel < starts formed ∧ ¬ starts angel < starts matter) ∧ ¬ (∀ k, moreDistant k formed → starts k < starts matter) := by
  have n : ¬ starts angel < starts matter := by simp [same]
  exact ⟨⟨by simpa [same] using days,n⟩,fun all => n (all _ difference)⟩

/-- ST I. 61.3, s. c. Before everything made. -/
theorem the_creation_in_genesis_is_prior_to_every_created_thing_only_on_the_unrestricted_reading_of_the_beginning
    (Person : Type)
    (angel matter : Person)
    (created : Person → Prop)
    (prior : Person → Person → Prop)
    (made : created angel)
    (unrestricted : ∀ x, created x → ¬ prior x matter)
    : ¬ prior angel matter ∧ ¬ (∃ x, created x ∧ prior x matter) := by
  exact ⟨unrestricted _ made,fun ⟨x,h,p⟩ => unrestricted _ h p⟩

/-- ST I. 61.3, co. The perfection of the universe considered as a whole. -/
theorem a_complete_first_order_with_bodily_and_spiritual_parts_gives_them_a_common_origin_on_the_stated_hypothesis_of_perfection
    (Person : Type)
    (angel body : Person)
    (part : Person → Prop)
    (begins : Person → Nat)
    (first : Nat)
    (parts : part angel ∧ part body)
    (completeFirst : ∀ x, part x → begins x = first)
    : begins angel = begins body ∧ (¬ begins angel < begins body ∧ ¬ begins body < begins angel) := by
  have h := co_creation_on_the_hypothesis_of_an_integral_whole Person Nat angel body begins part first parts completeFirst
  exact ⟨h,by simp [h]⟩

/-- ST I. 61.3, co. The weight of Gregory’s testimony. -/
theorem a_preference_for_simultaneous_creation_while_gregorys_alternative_is_permissible_does_not_make_every_unchosen_account_a_doctrinal_error
    (Kind : Type)
    (commonOrigin earlierAngels : Kind)
    (weight : Kind → Nat)
    (withinFaith : Kind → Prop)
    (rank : weight earlierAngels < weight commonOrigin)
    (permissible : withinFaith earlierAngels)
    : commonOrigin ≠ earlierAngels ∧ ¬ (∀ proposal, weight proposal < weight commonOrigin → ¬ withinFaith proposal) := by
  exact ⟨fun e => Nat.ne_of_lt rank (congrArg weight e.symm),fun f => f _ rank permissible⟩

/-- ST I. 61.3, co. What counts as disagreement in faith. -/
theorem agreement_with_gregory_on_the_confession_about_the_creator_leaves_open_disagreement_on_the_relative_date_of_two_creations
    (Person Kind : Type)
    (gregory thomas : Person)
    (firstCreation : Kind)
    (confesses : Person → Prop)
    (chronology : Person → Kind)
    (faith : confesses gregory ∧ confesses thomas)
    (gregorian : chronology gregory = firstCreation)
    (differentOrder : chronology thomas ≠ firstCreation)
    : (confesses gregory ∧ confesses thomas ∧ chronology gregory ≠ chronology thomas) ∧ ¬ (∀ x y, confesses x → confesses y → chronology x = chronology y) := by
  have d : chronology gregory ≠ chronology thomas := fun h => differentOrder (h.symm.trans gregorian)
  exact ⟨⟨faith.1,faith.2,d⟩,fun all => d (all _ _ faith.1 faith.2)⟩

/-- ST I. 61.3, ad 1 What the Damascene reports as common. -/
theorem agreement_on_angels_preceding_human_beings_leaves_room_for_disagreement_over_the_first_heaven
    (Kind : Type)
    (gregory others : Kind)
    (angel heaven human : Kind → Nat)
    (first : angel gregory < heaven gregory)
    (other : heaven others < angel others)
    (shared : angel gregory < human gregory ∧ angel others < human others)
    : (angel gregory < human gregory ∧ angel others < human others) ∧ gregory ≠ others ∧ ¬ (∀ reading, angel reading < human reading → angel reading < heaven reading) := by
  refine ⟨shared,?_,fun f => Nat.lt_asymm other (f _ shared.2)⟩
  intro e
  subst others
  exact Nat.lt_asymm first other

/-- ST I. 61.3, ad 2 Outside the whole and within it. -/
theorem gods_priority_as_the_source_of_an_order_cannot_be_transferred_to_a_member_merely_because_the_member_is_nobler_than_others
    (Person : Type)
    (god angel body : Person)
    (part aboveWhole : Person → Prop)
    (nobler : Person → Person → Prop)
    (source : aboveWhole god)
    (membership : part angel)
    (rank : nobler angel body)
    (outside : ∀ x, aboveWhole x → ¬ part x)
    : god ≠ angel ∧ ¬ aboveWhole angel ∧ ¬ (∀ x y, nobler x y → aboveWhole x) := by
  have n : ¬ aboveWhole angel := fun h => outside _ h membership
  exact ⟨fun e => n (e ▸ source),n,fun all => n (all _ _ rank)⟩

/-- ST I. 61.3, ad 3 Shared matter and partial completion. -/
theorem the_common_matter_of_bodies_gives_a_sense_in_which_their_origin_is_together_that_the_creation_of_an_angel_alone_cannot_supply
    (Kind : Type)
    (spiritOnly materialBeginning : Kind)
    (matterExists exampleInMatter complete : Kind → Prop)
    (isolation : ¬ matterExists spiritOnly)
    (beginning : matterExists materialBeginning)
    (condition : ∀ s, complete s → matterExists s)
    (material : ∀ s, matterExists s → exampleInMatter s)
    : (exampleInMatter materialBeginning ∧ ¬ complete spiritOnly) ∧ materialBeginning ≠ spiritOnly := by
  exact ⟨⟨material _ beginning,fun h => isolation (condition _ h)⟩,fun e => isolation (e ▸ beginning)⟩

/-- ST I. 61.3, ad 3 Three readings under the rival chronology. -/
theorem if_an_angel_precedes_the_first_body_genesis_can_still_state_the_first_bodily_beginning_but_no_longer_the_first_creature_without_qualification
    (Person : Type)
    (angel body : Person)
    (creature bodily : Person → Prop)
    (prior : Person → Person → Prop)
    (earlier : prior angel body)
    (made : creature angel)
    (firstBody : ∀ x, bodily x → ¬ prior x body)
    : (∀ x, bodily x → ¬ prior x body) ∧ ¬ bodily angel ∧ ¬ (∀ x, creature x → ¬ prior x body) := by
  exact ⟨firstBody,fun b => firstBody _ b earlier,fun f => f _ made earlier⟩

end Aquinas.Prima
