universe u

namespace Lombard

/-- I, d. 1, c. 1. Every sign is something, but some things are never
    employed as signs. The classification concerns their use. -/
theorem things_extend_beyond_signs {Item : Type u} (thing sign : Item → Prop)
    (signIsThing : ∀ x, sign x → thing x) (unused : ∃ x, thing x ∧ ¬ sign x) :
    (∀ x, sign x → thing x) ∧ ¬ (∀ x, thing x → sign x) := by
  obtain ⟨x, hx, absent⟩ := unused
  exact ⟨signIsThing, fun h => absent (h x hx)⟩

/-- I, d. 1, cc. 2–3. Enjoyment in the strict sense terminates love.
    Something can delight the agent for its own goodness while that very
    love is directed to a further end. Virtue provides the case. -/
theorem virtue_can_be_loved_for_itself_without_final_enjoyment
    {Good : Type u} (virtue beatitude : Good)
    (lovedForItself enjoyed : Good → Prop) (referred : Good → Good → Prop)
    (virtueLoved : lovedForItself virtue) (order : referred virtue beatitude)
    (distinct : beatitude ≠ virtue)
    (rest : ∀ x y, enjoyed x → referred x y → y = x) :
    lovedForItself virtue ∧ ¬ enjoyed virtue :=
  ⟨virtueLoved, fun h => distinct (rest virtue beatitude h order)⟩

/-- I, d. 1, c. 3 §§4–5. The qualification "in the Lord" in Philemon 20
    places the final hope in God. A human neighbor can be loved while the
    end of the love is distinct from that neighbor. -/
theorem loving_a_neighbor_in_god {Good : Type u} (neighbor god : Good)
    (loved : Good → Prop) (endOfLove : Good → Good)
    (affection : loved neighbor) (inTheLord : endOfLove neighbor = god)
    (distinction : god ≠ neighbor) :
    loved neighbor ∧ endOfLove neighbor ≠ neighbor :=
  ⟨affection, fun same => distinction (inTheLord.symm.trans same)⟩

/-- I, d. 1, c. 3 §6. Divine love is given. The proposed exhaustive
    alternatives are use and enjoyment. God's independence excludes the
    need that would follow if creatures completed his happiness. -/
theorem divine_use_from_independence {loves uses enjoys needs : Prop}
    (love : loves) (division : loves → uses ∨ enjoys)
    (lack : enjoys → needs) (independence : ¬ needs) : uses ∧ ¬ enjoys := by
  have noEnjoyment : ¬ enjoys := fun h => independence (lack h)
  cases division love with
  | inl use => exact ⟨use, noEnjoyment⟩
  | inr joy => exact (noEnjoyment joy).elim

/-- II, d. 1, c. 2. Making includes work upon pre-existing matter and
    production from nothing. A particular work of a creature exhibits
    the strictly greater extension of making under the two senses fixed here. -/
theorem making_has_wider_scope_than_creation {Act : Type u}
    (fromNothing fromMatter : Act → Prop)
    (work : Act) (materialWork : fromMatter work) (preexisting : ¬ fromNothing work) :
    (∀ a, fromNothing a → (fromNothing a ∨ fromMatter a)) ∧
      ∃ a, (fromNothing a ∨ fromMatter a) ∧ ¬ fromNothing a :=
  ⟨fun _ h => Or.inl h, work, Or.inr materialWork, preexisting⟩

/-- III, d. 1, c. 3. All three persons effect the same assumption for the
    Son. Model the terminus of that work separately from agency. -/
inductive Person where | father | son | spirit

theorem common_work_personal_assumption :
    ∃ (effectsFor : Person → Person → Prop),
      (∀ agent, effectsFor agent .son) ∧
      (∀ recipient, (∃ agent, effectsFor agent recipient) ↔ recipient = .son) := by
  refine ⟨fun _ recipient => recipient = .son, fun _ => rfl, ?_⟩
  intro recipient
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨.father, h⟩⟩

end Lombard
