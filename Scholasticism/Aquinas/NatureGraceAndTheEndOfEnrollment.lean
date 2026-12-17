import Scholasticism.Aquinas.TheTwoAdventsAndThePriorGift

namespace Aquinas.Prima

/-- ST I. 24.2, arg. 1 Knowing life through divine life. -/
theorem identifying_the_book_with_every_life_known_would_include_divine_life_itself
    (Kind : Type)
    (divineLife : Kind)
    (knownLife inBook createdGlory : Kind → Prop)
    (selfKnowledge : knownLife divineLife)
    (expansive : ∀ x, knownLife x → inBook x)
    (uncreated : ¬ createdGlory divineLife)
    : inBook divineLife ∧ ¬ (∀ x, inBook x → createdGlory x) := by
  have h := expansive _ selfKnowledge
  exact ⟨h,fun r => uncreated (r _ h)⟩

/-- ST I. 24.2, arg. 2 The same giver of nature and glory. -/
theorem a_common_divine_source_extends_the_name_to_created_nature_only_if_the_source_sets_the_scope_of_enrollment
    (Kind : Type)
    (glory nature : Kind)
    (fromGod inBook : Kind → Prop)
    (source : fromGod glory ∧ fromGod nature)
    (title : inBook glory)
    (uniform : ∀ a b, fromGod a → fromGod b → inBook a → inBook b)
    : inBook nature := uniform _ _ source.1 source.2 title

/-- ST I. 24.2, arg. 3 What Judas was chosen for. -/
theorem choice_of_judas_for_the_twelve_is_insufficient_for_unqualified_enrollment_to_glory
    (Kind : Type)
    (judas : Kind)
    (calledToOffice selectedForGlory : Kind → Prop)
    (chosenAmongTwelve : calledToOffice judas)
    (excluded : ¬ selectedForGlory judas)
    : (∃ x, calledToOffice x) ∧ ¬ (∀ x, calledToOffice x → selectedForGlory x) := ⟨⟨judas,chosenAmongTwelve⟩,fun all => excluded (all _ chosenAmongTwelve)⟩

/-- ST I. 24.2, s. c. Someone presently just who later falls. -/
theorem present_grace_without_eventual_glory_excludes_identifying_the_strict_register_with_current_grace
    (Kind : Type)
    (disciple : Kind)
    (justNow charity perseveres finallyGood glory strict : Kind → Prop)
    (currentJustice : justNow disciple)
    (possession : ∀ x, justNow x → charity x)
    (lapse : ¬ finallyGood disciple)
    (perseverance : ∀ x, perseveres x → finallyGood x)
    (endOfCharity : ∀ x, glory x → finallyGood x)
    (efficacy : ∀ x, strict x → glory x)
    : (charity disciple ∧ ¬ strict disciple) ∧ ¬ (∀ x, charity x → strict x) := by
  have h := Lombard.once_possessed_charity_can_be_real_without_bringing_its_possessor_to_beatitude disciple justNow charity perseveres finallyGood glory currentJustice possession lapse perseverance endOfCharity
  have n : ¬ strict disciple := fun e => h.1.2 (efficacy _ e)
  exact ⟨⟨h.1.1,n⟩,fun r => n (r _ h.1.1)⟩

/-- ST I. 24.2, co. The end proper to the office. -/
theorem the_enrollment_analogy_selects_the_final_supernatural_end_and_excludes_a_distinct_preparatory_means
    (Person Kind : Type)
    (person : Person)
    (glory means : Kind)
    (inscribed : Person → Prop)
    (goal : Person → Kind)
    (aboveNature final : Kind → Prop)
    (entry : inscribed person)
    (office : ∀ x, inscribed x → aboveNature (goal x) ∧ final (goal x))
    (specification : ∀ f, aboveNature f → final f → f = glory)
    (subordinate : means ≠ glory)
    : goal person = glory ∧ means ≠ goal person := by
  have h := the_office_of_the_enrolled_is_glory Person Kind glory inscribed goal aboveNature final office specification person entry
  exact ⟨h,fun same => subordinate (same.trans h)⟩

/-- ST I. 24.2, ad 1 God’s life and a human power of sense. -/
theorem a_naturally_possessed_perfection_is_outside_election_as_an_additional_end
    (Person Kind : Type)
    (god human : Person)
    (life sense : Kind)
    (natural selected : Person → Kind → Prop)
    (divine : natural god life)
    (creature : natural human sense)
    (election : ∀ p g, selected p g → ¬ natural p g)
    : ¬ selected god life ∧ ¬ selected human sense := ⟨fun h => election _ _ h divine,fun h => election _ _ h creature⟩

/-- ST I. 24.2, ad 2 Why the common source leaves natural life outside. -/
theorem natural_life_can_be_a_known_gift_while_falling_outside_the_proper_register
    (Person Kind : Type)
    (person : Person)
    (life : Kind)
    (natural elected registered gift : Person → Kind → Prop)
    (nature : natural person life)
    (fromGod : gift person life)
    (restriction : ∀ p g, elected p g → ¬ natural p g)
    (roll : ∀ p g, registered p g → elected p g)
    : gift person life ∧ ¬ registered person life := ⟨fromGod,fun h => restriction _ _ (roll _ _ h) nature⟩

/-- ST I. 24.2, ad 3 Grace as an ordering toward glory. -/
theorem present_direction_through_grace_can_be_recorded_under_a_qualification_that_falls_short_of_final_election
    (Kind : Type)
    (person : Kind)
    (grace directed qualifiedEntry strict glory : Kind → Prop)
    (gift : grace person)
    (orientation : ∀ x, grace x → directed x)
    (partialEntry : ∀ x, directed x → qualifiedEntry x)
    (finality : ∀ x, strict x → glory x)
    (loss : ¬ glory person)
    : (directed person ∧ qualifiedEntry person) ∧ ¬ strict person ∧ ¬ (∀ x, qualifiedEntry x → strict x) := by
  have d := orientation _ gift
  have q := partialEntry _ d
  have n : ¬ strict person := fun h => loss (finality _ h)
  exact ⟨⟨d,q⟩,n,fun r => n (r _ q)⟩

end Aquinas.Prima
