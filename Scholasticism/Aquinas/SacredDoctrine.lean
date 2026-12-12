universe u v

namespace Aquinas.SacredDoctrine

/-- I.1.1, first argument. A person must know the end in order to direct
    action to it. If unaided reason cannot disclose that end, an account of
    adequate instruction must include some disclosure beyond reason. -/
theorem end_requires_revelation {adequate known byReason byRevelation : Prop}
    (direction : adequate → known) (sources : known → byReason ∨ byRevelation)
    (transcendence : ¬ byReason) : adequate → byRevelation := by
  intro h
  cases sources (direction h) with
  | inl reason => exact (transcendence reason).elim
  | inr revelation => exact revelation

/-- I.1.2. What the higher science knows can ground the principles used in
    a subordinate discipline. The criterion applies to every principle. -/
theorem science_from_received_principles {Claim : Type u}
    (principle revealed knownAbove : Claim → Prop) (science : Prop)
    (receives : ∀ p, principle p → revealed p)
    (divineKnowledge : ∀ p, revealed p → knownAbove p)
    (subalternation : (∀ p, principle p → knownAbove p) → science) : science :=
  subalternation (fun p hp => divineKnowledge p (receives p hp))

/-- I.1.3. Numerically different material objects can be studied under a
    single formal aspect, as different colored bodies come under sight. -/
theorem unity_by_formal_object {Topic : Type u} {Aspect : Type v}
    (studied revealable : Topic → Prop) (aspectOf : Topic → Aspect) (divineLight : Aspect)
    (scope : ∀ t, studied t → revealable t)
    (formalObject : ∀ t, revealable t → aspectOf t = divineLight) :
    ∀ x y, studied x → studied y → aspectOf x = aspectOf y :=
  fun x y hx hy => (formalObject x (scope x hx)).trans (formalObject y (scope y hy)).symm

/-- I.1.4. One discipline admits truths about God and the acts by which
    humans are ordered to God. The order of practical acts to contemplation
    explains the primacy of the speculative end. -/
theorem speculation_and_practice {Topic : Type u}
    (divineTruth salvificAction revealable studied : Topic → Prop)
    (towardVision : Topic → Prop)
    (truths : ∀ t, divineTruth t → revealable t)
    (acts : ∀ t, salvificAction t → revealable t ∧ towardVision t)
    (scope : ∀ t, revealable t → studied t) :
    (∀ t, divineTruth t → studied t) ∧
    (∀ t, salvificAction t → studied t ∧ towardVision t) :=
  ⟨fun t h => scope t (truths t h), fun t h => ⟨scope t (acts t h).1, (acts t h).2⟩⟩

/-- I.1.5. Speculative disciplines are ranked by certainty and subject,
    practical ones by the subordination of their ends. -/
theorem rank_by_certainty_subject_and_end {Science : Type u}
    (other speculative practical moreCertain higherSubject orderedEnd outranks : Science → Prop)
    (division : ∀ s, other s → speculative s ∨ practical s)
    (truth : ∀ s, speculative s → moreCertain s ∧ higherSubject s)
    (endOrder : ∀ s, practical s → orderedEnd s)
    (specRank : ∀ s, moreCertain s → higherSubject s → outranks s)
    (practRank : ∀ s, orderedEnd s → outranks s) :
    ∀ s, other s → outranks s := by
  intro s hs
  cases division s hs with
  | inl spec => exact specRank s (truth s spec).1 (truth s spec).2
  | inr prac => exact practRank s (endOrder s prac)

/-- I.1.6. Wisdom judges by the highest cause accessible to its inquiry.
    God's self-knowledge communicated by revelation supplies a knowledge of
    the highest cause that goes beyond our inference from creatures. -/
theorem wisdom_from_the_highest_cause {Cause : Type u} (god : Cause)
    (above : Cause → Cause → Prop) (studiedAsCause revealed : Cause → Prop)
    (highest : ∀ c, above god c) (disclosure : revealed god)
    (studies : ∀ c, revealed c → studiedAsCause c) :
    ∃ c, studiedAsCause c ∧ ∀ other, above c other :=
  ⟨god, studies god disclosure, highest⟩

/-- I.1.7. Creatures enter doctrine by their order to God as principle and
    end. The subject criterion asks under whose aspect every topic enters. -/
theorem god_is_subject {Topic : Type u} (god : Topic)
    (studied relatedToGod : Topic → Prop) (underAspect : Topic → Topic → Prop)
    (subject : Topic → Prop)
    (scope : ∀ t, studied t → t = god ∨ relatedToGod t)
    (selfAspect : underAspect god god)
    (relation : ∀ t, relatedToGod t → underAspect t god)
    (criterion : ∀ a, (∀ t, studied t → underAspect t a) → subject a) :
    subject god := by
  apply criterion
  intro t h
  cases scope t h with
  | inl same => exact same ▸ selfAspect
  | inr rel => exact relation t rel

/-- I.1.8. An accepted article yields further conclusions. Even an
    interlocutor who withholds it cannot demonstrate its contradictory,
    provided faith is true and demonstrations preserve truth. -/
theorem argument_from_articles {Claim : Type u}
    (article accepted trueClaim demonstrated : Claim → Prop)
    (contrary : Claim → Claim) (follows : Claim → Claim → Prop)
    (faithTrue : ∀ p, article p → trueClaim p)
    (sound : ∀ p, demonstrated p → trueClaim p)
    (opposition : ∀ p, trueClaim p → ¬ trueClaim (contrary p))
    (consequence : ∀ p q, accepted p → follows p q → accepted q) :
    (∀ p q, article p → accepted p → follows p q → accepted q) ∧
    (∀ p, article p → ¬ demonstrated (contrary p)) :=
  ⟨fun p q _ hp h => consequence p q hp h,
    fun p hp hd => opposition p (faithTrue p hp) (sound _ hd)⟩

/-- I.1.9. Spiritual teaching can reach a hearer through a sensible likeness.
    A metaphor is apt insofar as it supplies such an intelligible route. -/
theorem teaching_by_sensible_likeness {Truth : Type u} {Image : Type v}
    (spiritual : Truth → Prop) (sensible : Image → Prop)
    (represents : Image → Truth → Prop) (apt : Image → Truth → Prop)
    (images : ∀ t, spiritual t → ∃ i, sensible i ∧ represents i t)
    (humanLearning : ∀ i t, sensible i → represents i t → apt i t) :
    ∀ t, spiritual t → ∃ i, represents i t ∧ apt i t := by
  intro t h
  obtain ⟨i, hs, hr⟩ := images t h
  exact ⟨i, hr, humanLearning i t hs hr⟩

/-- I.1.10. Words signify things literally. Things so signified may in turn
    signify others. A spiritual reading therefore presupposes a literal
    referent even when the two have different objects. -/
def spiritualSense {Word : Type u} {Thing : Type v}
    (literal : Word → Thing → Prop) (figures : Thing → Thing → Prop)
    (w : Word) (endPoint : Thing) : Prop :=
  ∃ middle, literal w middle ∧ figures middle endPoint

theorem spiritual_sense_requires_literal {Word : Type u} {Thing : Type v}
    {literal : Word → Thing → Prop} {figures : Thing → Thing → Prop}
    {w : Word} {t : Thing} (reading : spiritualSense literal figures w t) :
    ∃ r, literal w r := by
  obtain ⟨r, first, _⟩ := reading
  exact ⟨r, first⟩

end Aquinas.SacredDoctrine
