namespace Lombard

/-- I.2.4 §§2–4. On Lombard's reading, a solitary speaker could not
    truthfully use the inclusive plural of Genesis 1:26. The singular
    image picks out the one nature of the speakers. -/
theorem genesis_plural_and_one_image {Person Nature : Type}
    (speaker : Person) (speaks : Person → Prop) (nature : Person → Nature)
    (imageModel : Nature) (we : ∃ companion, speaks companion ∧ companion ≠ speaker)
    (oneImage : ∀ p, speaks p → nature p = imageModel) (first : speaks speaker) :
    ∃ companion, speaks companion ∧ companion ≠ speaker ∧
      nature companion = nature speaker := by
  obtain ⟨p, hp, distinct⟩ := we
  exact ⟨p, hp, distinct, (oneImage p hp).trans (oneImage speaker first).symm⟩

/-- I.2.2–3, 5 §2. Matthew 28:19 supplies three personal referents.
    Ambrose reads its singular 'name' as denoting one nature. -/
theorem baptismal_name_identifies_one_nature {Person Name Nature : Type}
    (father son spirit : Person) (nameOf : Person → Name) (natureNamed : Name → Nature)
    (invoked : Name) (f : nameOf father = invoked) (s : nameOf son = invoked)
    (h : nameOf spirit = invoked) (fs : father ≠ son) (fh : father ≠ spirit)
    (sh : son ≠ spirit) :
    (father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit) ∧
    ∃ n, natureNamed (nameOf father) = n ∧ natureNamed (nameOf son) = n ∧
      natureNamed (nameOf spirit) = n := by
  exact ⟨⟨fs, fh, sh⟩, natureNamed invoked, congrArg natureNamed f,
    congrArg natureNamed s, congrArg natureNamed h⟩

/-- I.3.1 §§2–5. The visible product points beyond human art. The
    changeability of the product excludes it from being its own origin. -/
theorem mutable_work_points_beyond_human_art {Being : Type}
    (work : Being) (makes : Being → Being → Prop) (human mutable : Being → Prop)
    (produced : ∃ agent, makes agent work)
    (beyondArt : ∀ agent, human agent → ¬ makes agent work)
    (changes : mutable work) (ground : ∀ x, mutable x → ¬ makes x x) :
    ∃ agent, makes agent work ∧ ¬ human agent ∧ agent ≠ work := by
  obtain ⟨agent, h⟩ := produced
  refine ⟨agent, h, fun hh => beyondArt agent hh h, ?_⟩
  intro same
  subst agent
  exact ground work changes h

/-- I.3.2 §§2–8, 3 §§1–7. Mutual inclusion of the three powers in
    recollection, understanding, and love gives equal scope; it does
    not identify the powers as distinct subsisting subjects. -/
theorem powers_of_mind_have_equal_scope {Object : Type}
    (memory intellect will : Object → Prop)
    (rememberUnderstood : ∀ x, intellect x → memory x)
    (understandWilled : ∀ x, will x → intellect x)
    (willRemembered : ∀ x, memory x → will x) :
    ∀ x, (memory x ↔ intellect x) ∧ (intellect x ↔ will x) := by
  intro x
  exact ⟨⟨fun h => understandWilled x (willRemembered x h), rememberUnderstood x⟩,
    ⟨fun h => willRemembered x (rememberUnderstood x h), understandWilled x⟩⟩

/-- I.3.3 §8, 4. If each of two supposed first principles has every
    perfection, the other adds nothing; if one lacks a perfection, it is
    insufficient. Essential nonredundancy therefore excludes two. -/
theorem first_principles_cannot_be_two {Being Perfection : Type}
    (first : Being → Prop) (has : Being → Perfection → Prop)
    (sufficient : ∀ x, first x → ∀ a, has x a)
    (addsSomething : ∀ x y, first x → first y → x ≠ y →
      ∃ a, has y a ∧ ¬ has x a) :
    ∀ x y, first x → first y → x = y := by
  intro x y hx hy
  apply Classical.byContradiction
  intro distinct
  obtain ⟨a, _, missing⟩ := addsSomething x y hx hy distinct
  exact missing (sufficient x hx a)

/-- I.4.1–2. Neither of the objector's alternatives follows. Being
    another person does not make the Son a second divine nature. -/
theorem begotten_is_another_person_of_the_same_nature {Person Nature : Type}
    (father son : Person) (begets : Person → Person → Prop) (nature : Person → Nature)
    (generation : begets father son) (irreflexive : ∀ p, ¬ begets p p)
    (naturalBirth : ∀ x y, begets x y → nature x = nature y) :
    father ≠ son ∧ ¬ (nature father ≠ nature son) := by
  constructor
  · intro same
    subst son
    exact irreflexive father generation
  · exact fun different => different (naturalBirth father son generation)

/-- I.4.2 §§1–4. The collective converse refers to the entire Trinity.
    The extent of 'person of this one God' is exactly the three, given
    common nature and the exhaustion of the personal names. -/
theorem one_god_collectively_names_the_three {Person Nature : Type}
    (father son spirit : Person) (nature : Person → Nature) (one : Nature)
    (names : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (f : nature father = one) (s : nature son = one) (h : nature spirit = one) :
    ∀ p, nature p = one ↔ p = father ∨ p = son ∨ p = spirit := by
  intro p
  constructor
  · exact fun _ => names p
  · rintro (rfl | rfl | rfl)
    · exact f
    · exact s
    · exact h

end Lombard
