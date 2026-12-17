import Scholasticism.Aquinas.PersonalPredication

namespace Aquinas.Prima

/-- ST I.42.1. Equality from unity of essence. -/
theorem identity_of_nature_excludes_inequality
    (E F : Type)
    (father son : E)
    (nature : E → F)
    (unequal : E → E → Prop)
    (essence : nature father = nature son)
    (inequality : ∀ a b, unequal a b → nature a ≠ nature b)
    : ¬ unequal father son := fun h => inequality father son h essence

/-- ST I.42.2. Coeternity and the absence of delay. -/
theorem no_delay_in_eternal_generation
    (T : Type)
    (fatherPresent sonPresent unready successive : T → Prop)
    (delay : ∀ t, fatherPresent t → ¬ sonPresent t → unready t ∨ successive t)
    (perfect : ∀ t, ¬ unready t)
    (immaterial : ∀ t, ¬ successive t)
    : ∀ t, fatherPresent t → sonPresent t := by
  intro t father
  apply Classical.byContradiction
  intro absent
  rcases delay t father absent with agent | action
  · exact perfect t agent
  · exact immaterial t action

/-- ST I.42.3. Order of nature without priority in time. -/
theorem an_order_of_origin_without_temporal_priority
    (E T : Type)
    (son father : E)
    (comesFrom : E → E → Prop)
    (orderOfNature : E → E → Prop)
    (beganBefore : E → E → Prop)
    (present : E → T → Prop)
    (origin : comesFrom son father)
    (orientation : ∀ x y, comesFrom x y → orderOfNature y x)
    (simultaneous : ∀ t, present father t → present son t)
    (precedence : ∀ x y, beganBefore x y → ∃ t, present x t ∧ ¬ present y t)
    : orderOfNature father son ∧ ¬ beganBefore father son := by
  refine ⟨orientation son father origin, ?_⟩
  intro earlier
  obtain ⟨t, f, absent⟩ := precedence father son earlier
  exact absent (simultaneous t f)

/-- ST I.42.4. Greatness as perfection of nature. -/
theorem equal_greatness_of_the_father_and_son
    (E F G : Type)
    (father son : E)
    (nature : E → F)
    (measure : F → G)
    (greatness : E → G)
    (wholeNature : nature father = nature son)
    (standard : ∀ p, greatness p = measure (nature p))
    : greatness father = greatness son := (standard father).trans ((congrArg measure wholeNature).trans (standard son).symm)

/-- ST I.42.5. Mutual indwelling considered by origin. -/
theorem the_word_in_the_speaker_and_the_speaker_in_the_word
    (E : Type)
    (father son : E)
    (conceivedBy expressedBy presentIn : E → E → Prop)
    (word : conceivedBy son father)
    (selfUtterance : expressedBy father son)
    (immanence : ∀ w s, conceivedBy w s → presentIn w s)
    (content : ∀ x w, expressedBy x w → presentIn x w)
    : presentIn son father ∧ presentIn father son := ⟨immanence son father word, content father son selfUtterance⟩

/-- ST I.42.6. Equality of active power. -/
theorem equal_power_follows_equal_natural_perfection
    (E F G : Type)
    (father son : E)
    (perfection : E → F)
    (efficacy : F → G)
    (power : E → G)
    (equality : perfection father = perfection son)
    (principle : ∀ p, power p = efficacy (perfection p))
    : power father = power son := (principle father).trans ((congrArg efficacy equality).trans (principle son).symm)

/-- ST I.43.1. Mission and a new mode of presence. -/
theorem a_mission_with_prior_presence
    (E G : Type)
    (son father : E)
    (world : G)
    (fromPerson : E → E → Prop)
    (newMode alreadyIn : E → G → Prop)
    (sentTo : E → G → Prop)
    (origin : fromPerson son father)
    (incarnation : newMode son world)
    (creation : alreadyIn son world)
    (mission : ∀ p s w, fromPerson p s → newMode p w → sentTo p w)
    : sentTo son world ∧ alreadyIn son world := ⟨mission son father world origin incarnation, creation⟩

/-- ST I.43.2. Mission as a temporal term of eternal origin. -/
theorem temporal_mission_and_eternal_origin
    (E T : Type)
    (son : E)
    (origin : E → Prop)
    (newMode sent : E → T → Prop)
    (early late : T)
    (eternal : origin son)
    (earlier : ¬ newMode son early)
    (later : newMode son late)
    (mission : ∀ x t, sent x t ↔ origin x ∧ newMode x t)
    : origin son ∧ ¬ sent son early ∧ sent son late := ⟨eternal, fun h => earlier ((mission son early).mp h).2, (mission son late).mpr ⟨eternal, later⟩⟩

/-- ST I.43.3. Sanctifying grace and possession of a divine person. -/
theorem the_invisible_mission_requires_sanctifying_grace
    (E F : Type)
    (p : E)
    (sent : E → F → Prop)
    (freeEnjoyment graced : F → Prop)
    (newPresence : ∀ x, sent p x → freeEnjoyment x)
    (elevation : ∀ x, freeEnjoyment x → graced x)
    : ∀ x, sent p x → graced x := fun x h => elevation x (newPresence x h)

/-- ST I.43.4. The unoriginated Father and mission. -/
theorem the_father_cannot_be_sent
    (E F : Type)
    (father : E)
    (fromPerson : E → E → Prop)
    (sent : E → F → Prop)
    (origin : ∀ p g, sent p g → ∃ s, fromPerson p s)
    (unoriginated : ∀ s, ¬ fromPerson father s)
    : ∀ g, ¬ sent father g := by
  intro g mission
  obtain ⟨s, fromSource⟩ := origin father g mission
  exact unoriginated s fromSource

/-- ST I.43.5. Invisible missions within common indwelling. -/
theorem both_son_and_spirit_are_invisibly_sent
    (E : Type)
    (father son spirit : E)
    (indwells fromAnother sent : E → Prop)
    (common : indwells father ∧ indwells son ∧ indwells spirit)
    (origins : ¬ fromAnother father ∧ fromAnother son ∧ fromAnother spirit)
    (mission : ∀ p, sent p ↔ indwells p ∧ fromAnother p)
    : ¬ sent father ∧ sent son ∧ sent spirit := ⟨fun s => origins.1 ((mission father).mp s).2, (mission son).mpr ⟨common.2.1, origins.2.1⟩, (mission spirit).mpr ⟨common.2.2, origins.2.2⟩⟩

/-- ST I.43.6. A recipient of invisible mission. -/
theorem new_grace_and_new_indwelling
    (E T : Type)
    (early late : T)
    (enjoys : E → T → Prop)
    (receivesMission : E → T → Prop)
    (criterion : ∀ x t u, ¬ enjoys x t → enjoys x u → receivesMission x u)
    : ∀ x, (¬ enjoys x early ∧ enjoys x late) → enjoys x late ∧ receivesMission x late := fun x h => ⟨h.2, criterion x early late h.1 h.2⟩

/-- ST I.43.7. Why the Spirit has a visible mission. -/
theorem visible_signs_make_invisible_sanctification_manifest
    (E F : Type)
    (human : E)
    (grace : F)
    (invisible visibleSign : F → Prop)
    (shownBy : F → F → Prop)
    (fittedTo : F → E → Prop)
    (hiddenGift : invisible grace)
    (pedagogy : ∀ x, invisible x → ∃ s, shownBy x s ∧ visibleSign s)
    (embodied : ∀ s, visibleSign s → fittedTo s human)
    : ∃ s, shownBy grace s ∧ fittedTo s human := by
  obtain ⟨s, manifests, seen⟩ := pedagogy grace hiddenGift
  exact ⟨s, manifests, embodied s seen⟩

/-- ST I.43.8. Principle of a person and principle of a temporal effect. -/
theorem two_accounts_of_the_sender
    (E F : Type)
    (father son spirit : E)
    (grace : F)
    (originates senderAsSource : E → E → Prop)
    (causes senderAsEffect : E → F → Prop)
    (generation : originates father son)
    (procession : ∀ x y, originates x y → senderAsSource x y)
    (shared : causes father grace ∧ causes son grace ∧ causes spirit grace)
    (action : ∀ p e, causes p e → senderAsEffect p e)
    : senderAsSource father son ∧ senderAsEffect father grace ∧ senderAsEffect son grace ∧ senderAsEffect spirit grace := ⟨procession father son generation, action father grace shared.1, action son grace shared.2.1, action spirit grace shared.2.2⟩

end Aquinas.Prima
