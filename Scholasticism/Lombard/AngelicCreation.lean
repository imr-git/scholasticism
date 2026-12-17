import Scholasticism.Lombard.Providence
namespace Lombard

/-- II.2.1–5. Under the simultaneous-creation reading, neither beginning can have a prior time. -/
theorem angel_and_matter_have_no_precreation_interval {Time : Type}
    (first angelBeginning materialBeginning : Time)
    (earlier : Time → Time → Prop)
    (beginning : ∀ t, ¬ earlier t first)
    (spiritual : angelBeginning = first)
    (corporeal : materialBeginning = first) :
    angelBeginning = materialBeginning ∧ (∀ t, ¬ earlier t angelBeginning ∧ ¬ earlier t materialBeginning) := by
  refine ⟨spiritual.trans corporeal.symm, ?_⟩
  intro t
  rw [spiritual, corporeal]
  exact ⟨beginning t, beginning t⟩

/-- II.2.4–6. Interpret the promised ascent in Isaiah by the difference between the inhabited place and the divine status sought. -/
theorem lucifers_aspiration_is_not_return_to_his_place {End : Type}
    (place equality : End)
    (alreadyHas : End → Prop)
    (dwelling : alreadyHas place)
    (creature : ¬ alreadyHas equality) :
    equality ≠ place := by
  exact fun h => creature (h ▸ dwelling)

/-- II.3.1–6. Check the reported distinction of senses on a naturally endowed but unexercised angel. -/
theorem angelic_innocence_precedes_exercised_virtue {Angel : Type}
    (a : Angel)
    (vicious innocent exercises activelyJust lovesNaturally : Angel → Prop)
    (withoutVice : ¬ vicious a)
    (innocence : ∀ p, ¬ vicious p → innocent p)
    (exercise : ∀ p, activelyJust p → exercises p)
    (unexercised : ¬ exercises a)
    (naturalLove : lovesNaturally a) :
    innocent a ∧ ¬ activelyJust a ∧ lovesNaturally a := by
  exact ⟨innocence a withoutVice, fun h => unexercised (exercise a h), naturalLove⟩

/-- II.4 §§1–3. The two horns concern a frustrated good will or a culpable acquiescence. -/
theorem innocence_excludes_the_fallen_angels_foreseeing_their_fall
    (foresees frustrated acquiesces miserable guilty : Prop)
    (alternatives : foresees → frustrated ∨ acquiesces)
    (unhappy : frustrated → miserable)
    (fault : acquiesces → guilty)
    (prePunishment : ¬ miserable)
    (innocent : ¬ guilty) :
    ¬ foresees := by
  intro h
  rcases alternatives h with avoid | consent
  · exact prePunishment (unhappy avoid)
  · exact innocent (fault consent)

/-- II.5.1–6. Failure to advance without grace does not remove the initial capacity to avoid voluntary defection. -/
theorem standing_and_meritorious_advance_have_different_conditions {Stage : Type}
    (initial : Stage)
    (canStand canAdvance hasGrace deservesGrace : Stage → Prop)
    (creation : canStand initial)
    (beforeGrace : ¬ hasGrace initial)
    (aid : ∀ s, canAdvance s → hasGrace s)
    (merit : ∀ s, deservesGrace s → canAdvance s) :
    canStand initial ∧ ¬ canAdvance initial ∧ ¬ deservesGrace initial := by
  have noAdvance := fun h => beforeGrace (aid initial h)
  exact ⟨creation, noAdvance, fun h => noAdvance (merit initial h)⟩

/-- II.6.1–4. A grade containing a standing angel and a fallen one cannot determine their common outcome. -/
theorem grade_does_not_decide_angelic_perseverance {Angel Grade : Type}
    (standing fallen : Angel)
    (grade : Angel → Grade)
    (perseveres : Angel → Prop)
    (sameRank : grade standing = grade fallen)
    (remained : perseveres standing)
    (fell : ¬ perseveres fallen) :
    ¬ (∀ p q, grade p = grade q → perseveres p → perseveres q) := by
  exact fun fixed => fell (fixed standing fallen sameRank remained)

/-- II.6.5–7. Origen’s stated supposition enters as an explicit premise. -/
theorem defeated_tempter_lacks_a_further_attempt_conditionally {Angel : Type}
    (defeated permission temptsAgain : Angel → Prop)
    (loss : ∀ a, defeated a → ¬ permission a)
    (authority : ∀ a, temptsAgain a → permission a) :
    ∀ a, defeated a → ¬ temptsAgain a := by
  exact fun a h later => loss a h (authority a later)

/-- II.7.1–4. A confirmed agent is a counterexample to identifying free choice with the ability to sin. -/
theorem confirmed_liberty_outlasts_the_possibility_of_sin {Angel : Type}
    (a : Angel)
    (confirmed willing free canSin : Angel → Prop)
    (grace : confirmed a)
    (voluntary : willing a)
    (liberty : ∀ p, willing p → free p)
    (stability : ∀ p, confirmed p → ¬ canSin p) :
    free a ∧ ¬ (∀ p, free p → canSin p) := by
  have libertyOfAngel := liberty a voluntary
  exact ⟨libertyOfAngel, fun h => stability a grace (h a libertyOfAngel)⟩

/-- II.7.5–10. Augustine’s seed argument for the externally ministered signs. -/
theorem seed_mediation_is_not_creation_from_nothing {Act Seed : Type}
    (sign : Act)
    (uses : Act → Seed → Prop)
    (createsFromNothing : Act → Prop)
    (seed : ∃ s, uses sign s)
    (creation : ∀ a, createsFromNothing a → ∀ s, ¬ uses a s) :
    ¬ createsFromNothing sign := by
  obtain ⟨s, used⟩ := seed
  exact fun h => creation sign h s used

/-- II.8.1–4. Visibility and divine immutability distinguish the manifested God from the sensible medium. -/
theorem visible_form_is_distinct_from_divine_essence {Reality : Type}
    (form god : Reality)
    (visible mutable : Reality → Prop)
    (appearance : visible form)
    (sensible : ∀ x, visible x → mutable x)
    (immutable : ¬ mutable god) :
    form ≠ god ∧ ¬ visible god := by
  exact ⟨fun h => immutable (h ▸ sensible form appearance), fun h => immutable (sensible god h)⟩

/-- II.9.1–7. Shared gifts of grace are required by the account of orders in chapters 2 and 4. -/
theorem natural_fitness_precedes_the_gracious_order {Stage : Type}
    (initial : Stage)
    (suited commonGift orderEstablished : Stage → Prop)
    (nature : suited initial)
    (beforeGrace : ¬ commonGift initial)
    (constitution : ∀ s, orderEstablished s → commonGift s) :
    suited initial ∧ ¬ orderEstablished initial := by
  exact ⟨nature, fun h => beforeGrace (constitution initial h)⟩

end Lombard
