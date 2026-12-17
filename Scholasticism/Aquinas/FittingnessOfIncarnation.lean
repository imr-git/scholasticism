import Scholasticism.Aquinas.Power

namespace Aquinas.Incarnation

universe u v

/-- III.1.1, co. The scale is one of communication of goodness to a creature.
    The fittingness criterion concerns the giver, and gives permission, not a
    claim that every fitting mode must be actualized. -/
theorem personal_union_as_highest_communication {Mode : Type u}
    (achievable fitting : Mode → Prop) (atLeast : Mode → Mode → Prop) (union : Mode)
    (personalUnion : achievable union)
    (supremeMode : ∀ m, achievable m → atLeast union m)
    (supremeGood : ∀ m, achievable m → (∀ n, achievable n → atLeast m n) → fitting m) :
    ∃ m, m = union ∧ achievable m ∧ fitting m :=
  ⟨union, rfl, personalUnion, supremeGood union personalUnion supremeMode⟩

/-- III.1.1, sed contra. Romans 1 supplies the purpose of making invisible
    realities knowable through visible works. Damascene supplies the four
    perfections manifested by this work. -/
inductive DivinePerfection where | goodness | wisdom | justice | power

theorem visible_work_discloses_the_four {Work : Type u} (incarnation : Work)
    (manifests : Work → DivinePerfection → Prop) (fitting : Work → Prop)
    (good : manifests incarnation .goodness) (wise : manifests incarnation .wisdom)
    (just : manifests incarnation .justice) (power : manifests incarnation .power)
    (purpose : ∀ w, (∀ p, manifests w p) → fitting w) : fitting incarnation := by
  apply purpose
  intro p
  cases p <;> assumption

/-- III.1.1, ad 1, ad 2, ad 4. A consistency model distinguishes intrinsic
    divine state, new creaturely union, the giver's fittingness, and presence
    by power. All three of the disputed transfers fail together. -/
theorem union_without_divine_change_or_local_confinement :
    ∃ (divineState : Bool → Unit) (united : Bool → Prop)
      (fittingForGiver owedToFlesh : Prop) (presentByPower : Bool → Bool → Prop),
      divineState false = divineState true ∧ ¬ united false ∧ united true ∧
      fittingForGiver ∧ ¬ owedToFlesh ∧ (∀ place, presentByPower true place) ∧
      presentByPower true false ∧ presentByPower true true :=
  ⟨fun _ => (), fun t => t = true, True, False, fun _ _ => True,
    rfl, Bool.noConfusion, rfl, True.intro, id, fun _ => True.intro, True.intro, True.intro⟩

/-- III.1.1, ad 3. A creature's bodily condition comes within the instituted
    order. Fault is a departure from that order. Distance from the creator
    is therefore insufficient to transfer the exclusion of fault to flesh. -/
theorem bodily_difference_is_not_fault {Condition : Type u}
    (body fault : Condition) (ordered : Condition → Prop) (assumable : Condition → Prop)
    (instituted : ordered body) (departure : ¬ ordered fault)
    (compatibility : ∀ c, ordered c → assumable c)
    (integrity : ∀ c, assumable c → ordered c) :
    body ≠ fault ∧ assumable body ∧ ¬ assumable fault :=
  ⟨fun same => departure (same ▸ instituted), compatibility body instituted,
    fun h => departure (integrity fault h)⟩

/-- III.1.2, co. and ad 1. Compare two senses of necessity for an end: a
    means without which no successful route exists, and a most fitting route.
    The alternative is an actual witness to the denial of strict necessity
    in the space of divinely possible means. -/
theorem best_remedy_can_have_an_alternative {Way : Type u} (inc other : Way)
    (restores : Way → Prop) (atLeast : Way → Way → Prop)
    (efficacious : restores inc) (otherPossible : restores other) (different : other ≠ inc)
    (comparison : ∀ w, restores w → atLeast inc w) :
    (restores inc ∧ ∀ w, restores w → atLeast inc w) ∧
    ¬ (∀ w, restores w → w = inc) :=
  ⟨⟨efficacious, comparison⟩, fun unique => different (unique other otherPossible)⟩

/-- III.1.2, fourth benefit and final argument on deliverance. A single
    visible exemplar can combine what is lacking in a merely visible model
    and in an unseen rule. The same subject can make condign satisfaction
    only if it meets the capacity and the standing required for that act. -/
theorem visible_exemplar_and_adequate_mediator {Person : Type u} (christ : Person)
    (human divine visible worthy owes able : Person → Prop)
    (assumption : human christ ∧ divine christ)
    (seen : ∀ x, human x → visible x) (norm : ∀ x, divine x → worthy x)
    (standing : ∀ x, owes x → human x) (measure : ∀ x, able x → divine x) :
    (visible christ ∧ worthy christ) ∧ (∀ x, owes x → able x → human x ∧ divine x) :=
  ⟨⟨seen christ assumption.1, norm christ assumption.2⟩,
    fun x hd ha => ⟨standing x hd, measure x ha⟩⟩

/-- III.1.2, ad 2. Acceptance can make a finite offering sufficient by the
    creditor's acceptance. Equality with the full debt is a separate test. -/
theorem accepted_satisfaction_can_fall_short_of_equivalence :
    ∃ (value : Bool → Nat) (accepted : Bool → Prop) (fullDebt : Nat),
      (∀ offering, value offering = fullDebt → accepted offering) ∧
      accepted false ∧ value false < fullDebt ∧ value true = fullDebt := by
  exact ⟨fun offer => if offer then 2 else 1, fun _ => True, 2,
    fun _ _ => True.intro, True.intro, by decide, rfl⟩

/-- III.1.2, ad 3. Reverence has a ground in majesty and can be intensified
    by improved knowledge. Preserving the ground while drawing the knower
    nearer is compatible with an increase in reverence. -/
theorem unchanged_majesty_and_greater_reverence {Stage : Type u} {before after : Stage}
    (majesty knowledge reverence : Stage → Nat)
    (same : majesty before = majesty after) (nearer : knowledge before < knowledge after)
    (response : ∀ x y, majesty x = majesty y → knowledge x < knowledge y → reverence x < reverence y) :
    majesty after = majesty before ∧ reverence before < reverence after :=
  ⟨same.symm, response before after same nearer⟩

/-- III.1.2, the first three benefits in good. The source of a saying and
    the cost a lover freely accepts are different grounds of confidence.
    The same disclosure of love can support hope and give reason for love
    in return without compelling an act of either virtue. -/
theorem grounds_for_faith_hope_and_charity {Speaker Word Deed : Type}
    (son : Speaker) (saying : Word) (union : Deed)
    (speaks : Speaker → Word → Prop) (isTruth : Speaker → Prop)
    (credible : Word → Prop) (sharesOurNature showsLove : Deed → Prop)
    (reasonForHope reasonToReturnLove : Deed → Prop)
    (said : speaks son saying) (truth : isTruth son)
    (witness : ∀ p w, isTruth p → speaks p w → credible w)
    (solidarity : sharesOurNature union)
    (sign : ∀ d, sharesOurNature d → showsLove d)
    (trust : ∀ d, showsLove d → reasonForHope d)
    (reciprocity : ∀ d, showsLove d → reasonToReturnLove d) :
    credible saying ∧ reasonForHope union ∧ reasonToReturnLove union := by
  have manifested := sign union solidarity
  exact ⟨witness son saying truth said, trust union manifested, reciprocity union manifested⟩

/-- III.1.2, fifth benefit. What is offered through the assumed humanity
    is participation in divinity. Participation is the end of human life
    in this argument. The bridge is the identity of the goods, not the
    bare presence of a visible teacher. -/
theorem participation_supplies_the_end {Good Medium : Type}
    (participation beatitude : Good) (humanity : Medium) (conferredThrough : Good → Medium → Prop)
    (endOfLife : Good → Prop) (participates : conferredThrough participation humanity)
    (identity : participation = beatitude) (lastEnd : endOfLife beatitude) :
    ∃ g, conferredThrough g humanity ∧ endOfLife g :=
  ⟨participation, participates, identity ▸ lastEnd⟩

/-- III.1.2, first and second benefits in removing evil. If personal union
    elevates a human being above a malign spirit, fleshlessness alone cannot
    order all spirits above all humans. The dignity disclosed also gives
    the practical reason Aquinas takes from Leo's sermon. -/
theorem fleshlessness_is_insufficient_for_superiority {Being : Type}
    (christ spirit : Being) (embodied : Being → Prop) (above : Being → Being → Prop)
    (dignified toBeHonored : Being → Prop) (flesh : embodied christ)
    (withoutFlesh : ¬ embodied spirit) (union : above christ spirit ∧ dignified christ)
    (asym : ∀ x y, above x y → ¬ above y x)
    (conduct : ∀ x, dignified x → toBeHonored x) :
    ¬ (∀ x y, ¬ embodied x → embodied y → above x y) ∧ toBeHonored christ :=
  ⟨fun ranking => asym christ spirit union.1 (ranking spirit christ withoutFlesh flesh),
    conduct christ union.2⟩

/-- III.1.2, third and fourth benefits in removing evil. The grace of union
    with no antecedent merit refutes a general title to grace by merit.
    Voluntary humility in the supreme exemplar supplies a second, practical
    reason against the pride that impedes attachment to God. -/
theorem gratuitous_union_and_humility_undercut_pride {Gift Act : Type}
    (union : Gift) (assumption : Act) (given priorMerit : Gift → Prop)
    (humble exemplary opposesPride : Act → Prop)
    (gratuity : given union ∧ ¬ priorMerit union)
    (exampleGiven : humble assumption ∧ exemplary assumption)
    (instructs : ∀ a, humble a → exemplary a → opposesPride a) :
    ¬ (∀ g, given g → priorMerit g) ∧ opposesPride assumption :=
  ⟨fun entitlement => gratuity.2 (entitlement union gratuity.1),
    instructs assumption exampleGiven.1 exampleGiven.2⟩

/-- III.1.2, ad 2. Measure the adequacy of an act by what it can repay.
    The phrase 'a certain infinity' in the answer is represented by an
    unbounded requirement arising from the dignity of the offended one.
    The proof uses an arbitrary finite upper bound for the offered act. -/
theorem finite_recompense_cannot_meet_unbounded_measure {Offer : Type}
    (adequate : Offer → Prop) (covers : Offer → Nat → Prop)
    (required : ∀ w, adequate w → ∀ n, covers w n)
    (finite : Offer → Prop) (bound : ∀ w, finite w → ∃ b, ∀ n, covers w n → n ≤ b) :
    ∀ w, finite w → ¬ adequate w := by
  intro w limited adequateOffer
  obtain ⟨b, last⟩ := bound w limited
  exact (Nat.not_succ_le_self b) (last (b+1) (required w adequateOffer (b+1)))

/-- III.1.3, co., s.c. Holding fixed the particular remedial order attributed
    to God's will in Scripture is stronger than quantifying over all exercises
    of divine power. In the model the remedy is conditional in one order and
    a sinless incarnation is possible in a different one. -/
theorem the_decreed_remedy_and_absolute_power :
    ∃ (incarnate : Bool → Bool → Prop),
      (∀ fallen, incarnate false fallen ↔ fallen = true) ∧
      incarnate false true ∧ ¬ incarnate false false ∧
      (∃ order, incarnate order false) := by
  refine ⟨fun alternative fallen => alternative = true ∨ fallen = true, ?_, ?_, ?_, ?_⟩
  · intro fallen
    simp
  · exact Or.inr rfl
  · simp
  · exact ⟨true, Or.inl rfl⟩

/-- III.1.3, ad 1. A benefit meeting a need under the fall need not supply
    an independent motive in the unfallen case. In the countermodel both
    the need for bodily instruction and the fitness of this sensible remedy
    depend on the loss of the prior light. -/
theorem a_remedial_benefit_can_depend_on_the_fall :
    ∃ (hasLight needsInstruction bodilyRemedyFits : Bool → Prop),
      hasLight false ∧ ¬ hasLight true ∧ (∀ w, needsInstruction w ↔ ¬ hasLight w) ∧
      (∀ w, bodilyRemedyFits w ↔ needsInstruction w) ∧
      bodilyRemedyFits true ∧ ¬ bodilyRemedyFits false := by
  exact ⟨fun fallen => fallen = false, fun fallen => fallen ≠ false,
    fun fallen => fallen ≠ false, rfl, Bool.noConfusion, fun _ => Iff.rfl,
    fun _ => Iff.rfl, Bool.noConfusion, fun h => h rfl⟩

/-- III.1.3, ad 2–3. A gratuitous elevation may exceed a creature's natural
    fulfillment. If God has any unrealized possible work, the rule that
    every capacity under divine power is filled leads to contradiction. -/
theorem natural_fulfillment_leaves_room_for_elevation {Gift : Type u}
    (naturallyDue possible bestowed : Gift → Prop)
    (fulfills : ∀ g, naturallyDue g → bestowed g)
    (alternative : ∃ g, possible g ∧ ¬ bestowed g) :
    ∃ g, possible g ∧ ¬ naturallyDue g ∧ ¬ bestowed g := by
  obtain ⟨g, possibleGift, absent⟩ := alternative
  exact ⟨g, possibleGift, fun due => absent (fulfills g due), absent⟩

/-- Apply I.25.5 to the premise about unexercised power in III.1.3 ad 3. -/
theorem created_capacity_from_alternative_fitting_orders {Work : Type}
    (chosen other : Work) (fitting possible made naturallyDue : Work → Prop)
    (different : other ≠ chosen) (good : fitting other)
    (scope : ∀ x, fitting x → possible x) (actualOrder : ∀ x, made x → x = chosen)
    (dueIsGiven : ∀ x, naturallyDue x → made x) :
    ∃ x, possible x ∧ ¬ naturallyDue x ∧ ¬ made x :=
  natural_fulfillment_leaves_room_for_elevation naturallyDue possible made dueIsGiven
    (Aquinas.Prima.other_fitting_orders_are_within_divine_power Work chosen other fitting
      possible made different good scope actualOrder)

/-- III.1.3, ad 5. Knowledge of a disclosed effect need not include
    knowledge of its cause. Foreknowledge on the part of the one who decrees
    does not imply foreknowledge on the part of the first human. -/
theorem revelation_of_effect_can_leave_its_cause_unknown :
    ∃ (knows : Bool → Bool → Prop), knows true true ∧ knows true false ∧
      knows false true ∧ ¬ knows false false := by
  exact ⟨fun divine effect => divine = true ∨ effect = true,
    Or.inl rfl, Or.inl rfl, Or.inr rfl, by decide⟩

/-- III.1.3, ad 4. Eternal appointment of an end through a specified means
    does not license deleting the means from the content of the decree.
    Prayer for another is Aquinas's parallel case. -/
theorem a_decreed_end_can_include_its_means {Order : Type u}
    (appointed reached means : Order → Prop)
    (specified : ∀ w, appointed w → reached w → means w) :
    ∀ w, appointed w → ¬ means w → ¬ reached w :=
  fun w decree absent endReached => absent (specified w decree endReached)

/-- III.1.4, co. and ad 1. Each actual fault has one personal bearer.
    At least one other bearer is in the extension of inherited fault.
    This comparison does not reverse the ordering by voluntary intensity. -/
theorem priority_by_extent_with_greater_personal_intensity {Person : Type u}
    (inherited actual : Person → Prop) (agent another : Person)
    (pervasive : ∀ p, inherited p) (particular : ∀ p, actual p → p = agent)
    (distinct : another ≠ agent) (intensityInherited intensityActual : Nat)
    (voluntary : intensityInherited < intensityActual) :
    (∀ p, actual p → inherited p) ∧ (∃ p, inherited p ∧ ¬ actual p) ∧
      intensityInherited < intensityActual :=
  ⟨fun p _ => pervasive p, ⟨another, pervasive another, fun h => distinct (particular another h)⟩,
    voluntary⟩

/-- III.1.4, co. and ad 3. A benefit can be sufficient for all, be fully
    offered to each, and actually be received only by some. Personal
    appropriation implies neither exclusivity nor universal reception. -/
theorem universal_sufficiency_and_particular_reception :
    ∃ (offered adheres receives : Bool → Prop),
      (∀ p, offered p) ∧ (∀ p, receives p ↔ offered p ∧ adheres p) ∧
      receives true ∧ ¬ receives false ∧ offered false := by
  exact ⟨fun _ => True, fun p => p = true, fun p => p = true,
    fun _ => True.intro, fun _ => ⟨fun h => ⟨True.intro, h⟩, And.right⟩,
    rfl, Bool.noConfusion, True.intro⟩

/-- III.1.4, ad 2. Present consequences of inherited fault and the penalty
    due in final retribution are time-indexed. These premises still permit
    suffering in the flesh to address a present consequence of the fault. -/
theorem temporal_pain_and_final_loss_are_compatible :
    ∃ (pain loss : Bool → Prop), pain false ∧ ¬ pain true ∧ loss true := by
  exact ⟨fun final => final = false, fun final => final = true, rfl, Bool.noConfusion, rfl⟩

/-- III.1.5–6. In the order of cure, prior need and preparation impose a
    lower bound; efficacious direction toward the final glory imposes an
    upper bound. The proof determines an interval, not a calendar date. -/
theorem preparation_and_completion_bound_the_advent
    (fall preparation coming glory : Nat)
    (learnsNeed : fall < preparation) (readiness : preparation ≤ coming)
    (causalPriority : coming < glory) :
    fall < coming ∧ coming < glory ∧ coming ≠ fall ∧ coming ≠ glory := by
  have afterFall := Nat.lt_of_lt_of_le learnsNeed readiness
  exact ⟨afterFall, causalPriority, (Nat.ne_of_lt afterFall).symm, Nat.ne_of_lt causalPriority⟩

/-- III.1.5, first medical argument and ad 1. Giving an agent a remedy
    before the agent can receive it well need not be the favorable time.
    Urgency and ability to give can hold at such a time. -/
theorem charity_and_the_time_of_treatment
    {Time : Type u} (now prepared : Time) (canGive inNeed receivesWell : Time → Prop)
    (appropriate : Time → Prop) (offeredNow : canGive now ∧ inNeed now)
    (premature : ¬ receivesWell now) (beneficial : receivesWell prepared)
    (test : ∀ t, appropriate t ↔ canGive t ∧ inNeed t ∧ receivesWell t)
    (laterMeans : canGive prepared ∧ inNeed prepared) :
    (canGive now ∧ inNeed now ∧ ¬ appropriate now) ∧ appropriate prepared :=
  ⟨⟨offeredNow.1, offeredNow.2, fun h => premature ((test now).mp h).2.2⟩,
    (test prepared).mpr ⟨laterMeans.1, laterMeans.2, beneficial⟩⟩

/-- III.1.5, ad 2. The Lord's counterfactual about Tyre and Sidon supplies
    a counterexample to the earlier universal explanation of the delay
    which Augustine subsequently rejects. -/
theorem a_responsive_city_blocks_the_explanation {City : Type u}
    (wouldRepent sawSigns : City → Prop) (tyre : City)
    (witness : wouldRepent tyre) (notGiven : ¬ sawSigns tyre) :
    ¬ (∀ c, ¬ sawSigns c → ¬ wouldRepent c) :=
  fun universal => universal tyre notGiven witness

/-- III.1.5, the heralds and the long duration of faith. A herald preceding
    the advent rules out an advent at the first instant. If a prolonged
    interval would cool the fervor needed at the end, preserving it also
    puts a bound on how early the advent may occur. Neither argument fixes
    the duration of the series or an exact year. -/
theorem heralds_and_enduring_fervor_constrain_timing
    (herald coming endTime endurance : Nat) (ferventAtEnd : Prop)
    (announcement : herald < coming)
    (cooling : coming + endurance < endTime → ¬ ferventAtEnd)
    (preserves : ferventAtEnd) :
    0 < coming ∧ endTime ≤ coming + endurance :=
  ⟨Nat.lt_of_le_of_lt (Nat.zero_le herald) announcement,
    Nat.le_of_not_lt (fun tooEarly => cooling tooEarly preserves)⟩

/-- III.1.6, second historical reason. The selected times and the conditional
    prediction about the final loss of reverence are the historical and
    theological inputs to the argument from the effects of the remedy. -/
theorem delaying_beyond_the_loss_of_reverence {People : Type}
    (receivedLaw keptLaw preserves : People → Prop) (earlierRemedy : Prop)
    (wordAlone : ∀ p, preserves p → earlierRemedy ∨ (receivedLaw p ∧ keptLaw p))
    (failure : ∀ p, receivedLaw p → ¬ keptLaw p) :
    (¬ earlierRemedy → ∀ p, ¬ preserves p) ∧ ((∃ p, preserves p) → earlierRemedy) := by
  have needsRemedy : ∀ p, preserves p → earlierRemedy := by
    intro p hp
    exact (wordAlone p hp).elim id (fun h => (failure p h.1 h.2).elim)
  constructor
  · exact fun delayed p hp => delayed (needsRemedy p hp)
  · rintro ⟨p, hp⟩
    exact needsRemedy p hp

/-- III.1.6. Faith in a future, present and past event requires a time on
    each side of it. A last-time event cannot supply the third relation
    during the course of human history. -/
theorem faith_after_the_event_requires_time_to_remain (last event : Nat)
    (later : ∃ t, event < t ∧ t ≤ last) : event < last := by
  obtain ⟨t, afterEvent, inHistory⟩ := later
  exact Nat.lt_of_lt_of_le afterEvent inHistory

/-- III.1.6, ad 1. The sixth age can be called old by chronological
    reckoning and youthful in the vigor of a faith working in charity. -/
theorem age_by_chronology_and_vigor :
    ∃ (age vigor : Bool → Nat), age true = 6 ∧ vigor false < vigor true ∧
      ¬ (∀ x y, age x < age y → vigor y ≤ vigor x) := by
  refine ⟨fun era => if era then 6 else 5, fun era => if era then 2 else 1, rfl, by decide, ?_⟩
  intro declines
  have impossible : 2 ≤ 1 := declines false true (by decide)
  exact (by decide : ¬ 2 ≤ 1) impossible

/-- III.1.6, ad 3. If all face judgment with guilt absent an earlier work of
    mercy, and no guilty person is acquitted there on that hypothesis, the
    proposed sole advent of judgment leaves nobody delivered. -/
theorem judgment_without_prior_remission {Person : Type u}
    (guilty remitted saved : Person → Prop)
    (commonFault : ∀ p, guilty p) (judgment : ∀ p, guilty p → saved p → remitted p)
    (noEarlierMercy : ∀ p, ¬ remitted p) : ∀ p, ¬ saved p :=
  fun p hs => noEarlierMercy p (judgment p (commonFault p) hs)

end Aquinas.Incarnation
