import Scholasticism.Aquinas.ComparingTwoRankingsAndTheirReasons

namespace Aquinas.Prima

/-- ST I. 108.7, arg. 1 The quantifier over principalities and powers. -/
theorem ending_every_act_of_bringing_a_subject_to_an_end_only_abolishes_all_authority_if_no_other_work_belongs_to_it
    (Office : Type)
    (escort celebration : Office)
    (leadsToEnd continues : Office → Prop)
    (finish : ∀ w, leadsToEnd w → ¬ continues w)
    (journey : leadsToEnd escort)
    (triumph : continues celebration)
    : (¬ continues escort ∧ ¬ leadsToEnd celebration) ∧ escort ≠ celebration := by
  have e := finish _ journey
  exact ⟨⟨e,fun h => finish _ h triumph⟩,fun h => e (h ▸ triumph)⟩

/-- ST I. 108.7, arg. 2 What does it mean to illuminate after judgment?. -/
theorem cessation_of_new_learning_only_excludes_all_illumination_if_illumination_is_exhausted_by_acquisition
    (Truth : Type)
    (conclusion : Truth)
    (newLearning retained illuminated : Truth → Prop)
    (past : retained conclusion ∧ ¬ newLearning conclusion)
    (supportOfKnowledge : ∀ t, retained t → illuminated t)
    : (illuminated conclusion ∧ ¬ newLearning conclusion) ∧ ¬ (∀ t, illuminated t → newLearning t) := by
  have h := supportOfKnowledge _ past.1
  exact ⟨⟨h,past.2⟩,fun all => past.2 (all _ h)⟩

/-- ST I. 108.7, arg. 3 Hebrews on the purpose of ministering spirits. -/
theorem if_all_the_heirs_have_attained_salvation_an_office_specified_as_bringing_an_unfinished_heir_to_it_has_no_remaining_recipient
    (Person : Type)
    (heir saved escorted : Person → Prop)
    (attainment : ∀ p, heir p → saved p)
    (journey : ∀ p, escorted p → heir p ∧ ¬ saved p)
    : ¬ (∃ p, escorted p) := by
  rintro ⟨p,h⟩
  exact (journey _ h).2 (attainment _ (journey _ h).1)

/-- ST I. 108.7, s. c. Stars in their courses in Judges. -/
theorem reading_the_stars_of_deborahs_song_as_angels_identifies_the_combatants_without_itself_extending_their_action_to_all_times
    (Time : Type)
    (battle afterJudgment : Time)
    (ordered fight : Time → Prop)
    (deborah : ordered battle ∧ fight battle)
    (passes : ¬ fight afterJudgment)
    (permanence : ∀ t, ordered battle → ordered t)
    : (ordered afterJudgment ∧ ¬ fight afterJudgment) ∧ ¬ (∀ t, ordered t → fight t) := by
  have h := permanence afterJudgment deborah.1
  exact ⟨⟨h,passes⟩,fun f => passes (f _ h)⟩

/-- ST I. 108.7, co. A soldier in battle and in triumph. -/
theorem the_loss_of_a_journey_to_an_unattained_end_preserves_rank_and_can_leave_an_act_belonging_to_the_triumph
    (Agent : Type)
    (minister : Agent)
    (reached guides glory rank celebrates : Agent → Prop)
    (goal : reached minister)
    (endOfJourney : ∀ x, reached x → ¬ guides x)
    (degree : glory minister)
    (permanence : ∀ x, glory x → rank x)
    (triumph : ∀ x, rank x → reached x → celebrates x)
    : (rank minister ∧ ¬ guides minister) ∧ celebrates minister ∧ ¬ (∀ x, celebrates x → guides x) := by
  have h := attainment_of_the_end_completes_some_offices_without_removing_rank Agent minister reached guides glory rank goal endOfJourney degree permanence
  have t := triumph _ h.1 goal
  exact ⟨h,t,fun f => h.2 (f _ t)⟩

/-- ST I. 108.7, co. Two enduring grounds of rank. -/
theorem continuity_of_natural_difference_and_retained_glory_preserve_two_grounds_for_the_distinction_of_ranks
    (Spirit : Type)
    (higher lower : Spirit)
    (nature glory rank : Spirit → Nat)
    (persists : Spirit → Prop)
    (survival : persists higher ∧ persists lower)
    (natural : ∀ a b, persists a → persists b → a = higher → b = lower → nature b < nature a)
    (merits : glory lower < glory higher)
    (finalRank : ∀ a b, nature b < nature a → glory b < glory a → rank b < rank a)
    : (nature lower < nature higher ∧ glory lower < glory higher) ∧ rank lower < rank higher ∧ higher ≠ lower := by
  have n := natural _ _ survival.1 survival.2 rfl rfl
  exact ⟨⟨n,merits⟩,finalRank _ _ n merits,fun h => Nat.ne_of_lt n (congrArg nature h.symm)⟩

/-- ST I. 108.7, ad 1 The kingdom delivered. -/
theorem delivering_the_kingdom_to_the_father_removes_the_need_to_conduct_the_faithful_towards_a_still_unpossessed_fruition
    (Believer : Type)
    (delivered enjoys conducted : Believer → Prop)
    (kingdom : ∀ p, delivered p → enjoys p)
    (purpose : ∀ p, conducted p → ¬ enjoys p)
    : (∀ p, delivered p → ¬ conducted p) ∧ ¬ (∃ p, delivered p ∧ conducted p) := by
  have h : ∀ p, delivered p → ¬ conducted p := fun p d c => purpose _ c (kingdom p d)
  exact ⟨h,fun ⟨p,d,c⟩ => h p d c⟩

/-- ST I. 108.7, ad 2 The remembered demonstration. -/
theorem forgetting_a_necessary_middle_term_can_leave_assent_to_a_conclusion_while_removing_demonstrative_knowledge_of_it
    (Step : Type)
    (forgotten : Step)
    (necessary retained : Step → Prop)
    (assent demonstrate : Prop)
    (middle : necessary forgotten ∧ ¬ retained forgotten)
    (conviction : assent)
    (chain : demonstrate → (∀ t, necessary t → retained t))
    : (assent ∧ ¬ demonstrate) ∧ ¬ (assent → demonstrate) := by
  have h : ¬ demonstrate := fun d => middle.2 (chain d _ middle.1)
  exact ⟨⟨conviction,h⟩,fun f => h (f conviction)⟩

/-- ST I. 108.7, ad 2 Continuing illumination. -/
theorem continuous_dependence_of_the_pupils_existing_knowledge_on_light_from_the_superior_does_not_require_any_addition_to_what_is_known
    (Truth : Type)
    (knownTruth : Truth)
    (retained sustainedByLight learnedAnew : Truth → Prop)
    (standing : retained knownTruth)
    (dependence : ∀ t, retained t → sustainedByLight t)
    (completion : ∀ t, ¬ learnedAnew t)
    : (sustainedByLight knownTruth ∧ ¬ learnedAnew knownTruth) ∧ ¬ (∀ t, sustainedByLight t → learnedAnew t) := by
  have h := dependence _ standing
  exact ⟨⟨h,completion _⟩,fun f => completion _ (f _ h)⟩

/-- ST I. 108.7, ad 3 Ministry to one already saved. -/
theorem the_saved_person_who_can_receive_further_illumination_need_no_longer_be_led_to_salvation
    (Person : Type)
    (saint : Person)
    (saved guided illumined : Person → Prop)
    (attained : saved saint)
    (guidance : ∀ p, guided p → ¬ saved p)
    (light : illumined saint)
    : (illumined saint ∧ ¬ guided saint) ∧ ¬ (∀ p, illumined p → guided p) := by
  have n : ¬ guided saint := fun h => guidance _ h attained
  exact ⟨⟨light,n⟩,fun f => n (f _ light)⟩

end Aquinas.Prima
