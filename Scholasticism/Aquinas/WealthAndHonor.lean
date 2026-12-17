import Scholasticism.Aquinas.MoralCandidates
import Scholasticism.Aquinas.AttainmentOfTheEnd

namespace Aquinas.WealthAndHonor

/-- I-II.2.1 arg. 1 and ad 1. Let the crowd rank only purchasable goods.
    A judge with a sound disposition can prefer a good outside that range. -/
theorem the_scope_of_a_market_leaves_open_the_judgment_of_the_wise {P G : Type}
    (judge : P) (money higher : G) (chosen : P → G) (wise : P → Prop)
    (better : G → G → Prop) (market desiredByCrowd : G → Prop)
    (marketScope : ∀ g, desiredByCrowd g → market g) (outside : ¬ market higher)
    (beats : better higher money) (sound : ∀ p, wise p → ∀ g, ¬ better g (chosen p))
    (qualified : wise judge) : ¬ desiredByCrowd higher ∧ chosen judge ≠ money := by
  have calibrated := Aquinas.AttainmentOfTheEnd.a_well_disposed_appetite_selects_the_best_under_the_calibration_premise
    judge chosen wise better sound qualified
  exact ⟨fun h => outside (marketScope _ h), fun eq => calibrated ⟨higher, eq ▸ beats⟩⟩

/-- I-II.2.1 arg. 2 and ad 2. The ability to buy anything for sale leaves
    wisdom outside the range of exchange, on the premise from Proverbs. -/
theorem universal_exchangeability_among_saleable_goods_leaves_wisdom_unpurchased {G : Type}
    (money wisdom : G) (saleable needed : G → Prop) (buys : G → G → Prop)
    (market : ∀ x, buys money x ↔ saleable x) (spiritual : ¬ saleable wisdom)
    (want : needed wisdom) :
    (∀ x, saleable x → buys money x) ∧ ¬ Aquinas.MoralCandidates.Adequate needed buys money :=
  ⟨fun x => (market x).mpr, Aquinas.MoralCandidates.unmet_desire_excludes want
    (fun h => spiritual ((market _).mp h))⟩

/-- I-II.2.1 s.c. Compare the good of retaining and dispensing wealth
    in the same respect. Opposite strict comparisons rule out identity. -/
theorem the_superiority_of_generous_distribution_distinguishes_wealth_from_happiness {G : Type}
    (wealth happiness : G) (retain give : G → Nat)
    (goodRetained : give happiness < retain happiness) (generosity : retain wealth < give wealth) :
    wealth ≠ happiness := by
  rintro rfl
  exact Nat.lt_irrefl _ (Nat.lt_trans generosity goodRetained)

/-- I-II.2.1 co. A unit of currency can procure some natural provision.
    The provision sustains life. Strict subordination is transitive here. -/
theorem money_and_what_it_buys_both_point_beyond_themselves {G : Type}
    (money life : G) (natural artificial : G → Prop) (serves : G → G → Prop)
    (isMoney : artificial money) (support : ∀ x, natural x → serves x life)
    (exchange : ∀ x, artificial x → ∃ n, natural n ∧ serves x n)
    (trans : ∀ x y z, serves x y → serves y z → serves x z) :
    (∃ n, natural n ∧ serves money n ∧ serves n life) ∧ serves money life ∧
    ¬ Aquinas.MoralCandidates.Final serves money := by
  obtain ⟨n, hn, hm⟩ := exchange _ isMoney
  have sustains := support _ hn
  exact ⟨⟨n, hn, hm, sustains⟩, trans _ _ _ hm sustains,
    Aquinas.MoralCandidates.wealth_instrumental serves natural artificial life support exchange (Or.inr isMoney)⟩

/-- I-II.2.1 arg. 3 and ad 3. A natural provision can be sufficient at
    a finite quantity even when the will to add another coin has no bound. -/
theorem a_measure_of_natural_sufficiency_can_coexist_with_unbounded_acquisition (enough : Nat) :
    (∃ n : Nat, ∀ m, n ≤ m → enough ≤ m) ∧
    (∀ n : Nat, ∃ m, n < m) ∧ ¬ (∀ n : Nat, n < enough) :=
  ⟨⟨enough, fun _ h => h⟩, fun n => ⟨n+1, Nat.lt_succ_self n⟩, fun h => Nat.lt_irrefl enough (h enough)⟩

/-- I-II.2.1 ad 3. Repetition can arise by coming to love the same good
    more, or by rejecting a possession in favor of the next one. -/
theorem persistent_desire_does_not_identify_its_object_or_its_motive :
    ∃ (lasting successive : Nat → Nat) (attachment : Nat → Nat),
      (∀ n, lasting (n+1) = lasting n ∧ attachment n < attachment (n+1)) ∧
      (∀ n, successive (n+1) ≠ successive n) :=
  ⟨fun _ => 0, id, id, fun n => ⟨rfl, Nat.lt_succ_self n⟩, fun n => Nat.succ_ne_self n⟩

/-- I-II.2.2 arg. 1 and ad 1. A public reward can be received as a
    substitute without becoming the end for which the virtuous act is done. -/
theorem receiving_an_honor_does_not_change_what_makes_the_act_virtuous {P G : Type}
    (p : P) (honor happiness : G) (receives aims : P → G → Prop) (virtuous ambitious : P → Prop)
    (virtue : virtuous p) (award : receives p honor) (endOfVirtue : ∀ x, virtuous x → aims x happiness)
    (ambition : ∀ x, aims x honor → ambitious x) (exclusive : ∀ x, virtuous x → ¬ ambitious x) :
    receives p honor ∧ aims p happiness ∧ ¬ aims p honor ∧ honor ≠ happiness := by
  have aim := endOfVirtue p virtue
  have noHonor := fun h => exclusive p virtue (ambition p h)
  exact ⟨award, aim, noHonor, fun eq => noHonor (eq ▸ aim)⟩

/-- I-II.2.2 arg. 2, co. and ad 2. The honor given to God or to someone
    excellent can be due precisely because the excellence precedes the sign. -/
theorem honor_due_to_excellence_can_follow_without_constituting_its_ground {G : Type}
    (honor excellence : G) (attests prior dueFor : G → G → Prop)
    (due : dueFor honor excellence) (asSign : ∀ s e, dueFor s e → attests s e)
    (order : ∀ s e, attests s e → prior e s) (strict : ∀ g, ¬ prior g g) :
    attests honor excellence ∧ prior excellence honor ∧ honor ≠ excellence := by
  have sign := asSign _ _ due
  exact ⟨sign, order _ _ sign,
    Aquinas.MoralCandidates.honor_presupposes_excellence attests prior honor excellence sign order strict⟩

/-- I-II.2.2 s.c. The act of paying honor inheres in the one showing
    reverence. Happiness inheres in its possessor. Compare distinct people. -/
theorem the_bearer_of_reverence_can_differ_from_the_bearer_of_happiness {P G : Type}
    (giver recipient : P) (honor happiness : G) (bearer : G → P)
    (fromGiver : bearer honor = giver) (inRecipient : bearer happiness = recipient)
    (two : giver ≠ recipient) : honor ≠ happiness :=
  fun eq => two (fromGiver.symm.trans ((congrArg bearer eq).trans inRecipient))

/-- I-II.2.2 arg. 3 and ad 3. Costly pursuit can be pursuit of credible
    evidence of excellence. Two goods can induce the same costly choice. -/
theorem costly_pursuit_of_a_sign_can_be_explained_by_desire_for_what_it_signifies {P G : Type}
    (p : P) (honor excellence : G) (craves paysCost : P → G → Prop) (trusts : P → G → G → Prop)
    (want : craves p excellence) (wiseWitness : trusts p honor excellence)
    (pursuit : ∀ x s g, craves x g → trusts x s g → paysCost x s)
    (distinct : honor ≠ excellence) :
    ∃ g, g ≠ honor ∧ craves p g ∧ trusts p honor g ∧ paysCost p honor :=
  ⟨excellence, Ne.symm distinct, want, wiseWitness, pursuit p honor excellence want wiseWitness⟩

/-- I-II.2.1 ad 3. Sirach and John 4 concern different responses to
    possession. The identity of the good wanted at the next stage is
    forced apart by love of the first and abandonment of the second. -/
theorem learning_from_possession_distinguishes_hunger_for_wisdom_from_temporal_thirst {G : Type}
    (wisdom water : G) (wantsNext betterKnown insufficient : G → Prop)
    (knows : betterKnown wisdom) (revealedLimit : insufficient water)
    (love : ∀ x, betterKnown x → wantsNext x)
    (relinquish : ∀ x, insufficient x → ¬ wantsNext x) (seeksAnother : ∃ y, wantsNext y ∧ y ≠ water) :
    wantsNext wisdom ∧ ¬ wantsNext water ∧ wisdom ≠ water ∧ ∃ y, wantsNext y ∧ y ≠ water := by
  have continues := love wisdom knows
  have leaves := relinquish water revealedLimit
  exact ⟨continues, leaves, fun eq => leaves (eq ▸ continues), seeksAnother⟩

end Aquinas.WealthAndHonor
