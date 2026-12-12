import Scholasticism.Lombard.FaithAndCharity
namespace Lombard

/-- III.31.1–3, pl-l3d31c1-d1e221. Lombard tests uninterrupted possession against conversion away from charity. -/
theorem loss_of_charity_in_a_person_does_not_contradict_its_abiding_kind {Time : Type}
    (earlier later : Time)
    (charity rulingCupidity : Time → Prop)
    (earlierLove : charity earlier)
    (turned : rulingCupidity later)
    (opposites : ∀ t, rulingCupidity t → ¬ charity t) :
    charity earlier ∧ ¬ (∀ t, charity t) := by
  exact ⟨earlierLove, fun unbroken => opposites later turned (unbroken later)⟩

/-- III.32.1–5, pl-l3d32c3-d1e112. Measure the effects while holding their intrinsic divine source fixed. -/
theorem unequal_gifts_do_not_require_distinct_intrinsic_loves {Recipient Gift Love : Type}
    (first second : Recipient)
    (gift : Recipient → Gift)
    (source : Recipient → Love)
    (divineLove : Love)
    (different : gift first ≠ gift second)
    (simple : ∀ p, source p = divineLove) :
    source first = source second ∧ ¬ (∀ x y, source x = source y → gift x = gift y) := by
  have same := (simple first).trans (simple second).symm
  exact ⟨same, fun uniform => different (uniform first second same)⟩

/-- III.33.1–3, pl-l3d33c3-d1e133. The circumstance required for a present use is absent in glory. -/
theorem virtue_can_abide_when_the_present_exercise_has_no_occasion {State : Type}
    (glory : State)
    (courage distress enduresDistress : State → Prop)
    (abiding : courage glory)
    (rest : ¬ distress glory)
    (object : ∀ s, enduresDistress s → distress s) :
    courage glory ∧ ¬ enduresDistress glory := by
  exact ⟨abiding, fun h => rest (object glory h)⟩

/-- III.34.4–9, pl-l3d34c8-d1e121. Christ’s reverence is distinguished from an expectation of separation from God. -/
theorem abiding_reverence_does_not_require_a_threat_of_separation {Subject : Type}
    (christ : Subject)
    (reverent fearsSeparation : Subject → Prop)
    (chaste : reverent christ)
    (secure : ¬ fearsSeparation christ) :
    ¬ (∀ p, reverent p → fearsSeparation p) := by
  exact fun all => secure (all christ chaste)

/-- III.35.1–3, pl-l3d35c2-d1e118. Understanding includes a temporal invisible being outside wisdom’s strict eternal scope. -/
theorem understanding_extends_to_a_created_spirit {Object : Type}
    (angel : Object)
    (invisibleSpirit eternal understood contemplatedByWisdom : Object → Prop)
    (spiritual : invisibleSpirit angel)
    (created : ¬ eternal angel)
    (intellect : ∀ x, invisibleSpirit x → understood x)
    (wisdom : ∀ x, contemplatedByWisdom x → eternal x) :
    ∃ x, understood x ∧ ¬ contemplatedByWisdom x := by
  exact ⟨angel, intellect angel spiritual, fun h => created (wisdom angel h)⟩

/-- III.36.1–3, pl-l3d36c2-d1e140. Distinguish comparison of habits from the works that make a saint exemplary. -/
theorem equal_habits_can_be_distinguished_in_their_outward_exercise {Virtue Degree Work : Type}
    (first second : Virtue)
    (habit : Virtue → Degree)
    (exercise : Virtue → Work)
    (equalHabit : habit first = habit second)
    (excellence : exercise first ≠ exercise second) :
    ¬ (∀ x y, habit x = habit y → exercise x = exercise y) := by
  exact fun transfer => excellence (transfer first second equalHabit)

/-- III.37.1–6, pl-l3d37c1-d1e118. The division exhausts the ten without claiming every precept has identical content. -/
theorem two_tables_refer_each_command_to_one_of_the_loves {Command : Type}
    (firstTable secondTable servedByGodLove servedByNeighborLove : Command → Prop)
    (tables : ∀ c, firstTable c ∨ secondTable c)
    (first : ∀ c, firstTable c → servedByGodLove c)
    (second : ∀ c, secondTable c → servedByNeighborLove c) :
    ∀ c, servedByGodLove c ∨ servedByNeighborLove c := by
  intro c
  rcases tables c with one | two
  · exact Or.inl (first c one)
  · exact Or.inr (second c two)

/-- III.38.3–6, pl-l3d38c4-d1e134. The two speakers make converse mistakes about the truth of their utterances. -/
theorem truth_value_alone_does_not_classify_a_speakers_veracity {Utterance : Type}
    (attempt mistake : Utterance)
    (trueContent deceptive : Utterance → Prop)
    (accidentalTruth : trueContent attempt)
    (intention : deceptive attempt)
    (falseContent : ¬ trueContent mistake)
    (sincere : ¬ deceptive mistake) :
    ¬ (∀ u, trueContent u → ¬ deceptive u) ∧ ¬ (∀ u, ¬ trueContent u → deceptive u) := by
  exact ⟨fun h => h attempt accidentalTruth intention, fun h => sincere (h mistake falseContent)⟩

/-- III.39.1–12, pl-l3d39c9-d1e161. The act of swearing and the promised act have separate moral evaluations. -/
theorem an_oath_does_not_obligate_its_forbidden_performance {Work : Type}
    (wrong : Work)
    (sworn violatesCharity mustPerform : Work → Prop)
    (oath : sworn wrong)
    (breach : violatesCharity wrong)
    (higherLaw : ∀ w, violatesCharity w → ¬ mustPerform w) :
    ¬ (∀ w, sworn w → mustPerform w) := by
  exact fun all => higherLaw wrong breach (all wrong oath)

/-- III.40.1–3, pl-l3d40c1-d1e121. The last commandments test the universal reading of the hand-only contrast. -/
theorem prohibition_of_coveting_reaches_the_interior {Command : Type}
    (coveting : Command)
    (oldLaw targetsInterior : Command → Prop)
    (decalogue : oldLaw coveting)
    (desire : targetsInterior coveting) :
    ¬ (∀ c, oldLaw c → ¬ targetsInterior c) := by
  exact fun externalOnly => externalOnly coveting decalogue desire

end Lombard
