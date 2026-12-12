import Scholasticism.Lombard.PresenceAndForesightArguments
namespace Lombard

/-- I.39.2–3. An extra possible work can enlarge the range compared with actuality without being learned at a time. -/
theorem a_wider_possible_range_does_not_require_learning_in_that_history {Object Time : Type}
    (extra : Object)
    (actualRange possibleRange : Object → Prop)
    (knownThere : Time → Object → Prop)
    (additional : possibleRange extra)
    (absent : ¬ actualRange extra)
    (timeless : ∀ t x, possibleRange x → knownThere t x) :
    (∃ x, possibleRange x ∧ ¬ actualRange x) ∧ ¬ (∃ t, ¬ knownThere t extra) := by
  exact ⟨⟨extra, additional, absent⟩, fun ⟨t, ignorance⟩ => ignorance (timeless t extra additional)⟩

/-- I.39.4 §§1–2. Universal providence and the special care of moral precept have different scopes. -/
theorem universal_care_can_include_oxen_without_giving_them_the_rational_law {Being : Type}
    (ox : Being)
    (creature governed lawReceiver rational : Being → Prop)
    (beast : creature ox)
    (care : ∀ x, creature x → governed x)
    (irrational : ¬ rational ox)
    (precepts : ∀ x, lawReceiver x → rational x) :
    governed ox ∧ ¬ lawReceiver ox := by
  exact ⟨care ox beast, fun h => irrational (precepts ox h)⟩

/-- Brady I.39 c.4 §4, SCTA I.40 c.1, pll1d40c1-d1e3504. The passage returns to I.35.1–6. Preparations presuppose knowledge. A future evil rules out the converse. -/
theorem foreknowledge_has_a_wider_range_than_the_preparation_of_grace {Event : Type}
    (fault : Event)
    (future foreknown prepared good : Event → Prop)
    (occurrence : future fault)
    (evil : ¬ good fault)
    (foresight : ∀ x, future x → foreknown x)
    (preparation : ∀ x, prepared x → good x)
    (presupposes : ∀ x, prepared x → foreknown x) :
    (∀ x, prepared x → foreknown x) ∧ ¬ (∀ x, foreknown x → prepared x) := by
  have witness := foreknown_evil_exceeds_the_scope_of_predestined_goods fault future foreknown prepared good occurrence evil foresight preparation
  exact ⟨presupposes, fun converse => witness.2 (converse fault witness.1)⟩

/-- I.40.1 §§3–5 explicitly reapply I.38.2 to election. A distinct order of loss cannot be an order of the same election. -/
theorem the_foreknowledge_distinction_separates_alternative_loss_from_loss_while_elect {Order : Type}
    (actual : Order)
    (elect saved lost : Order → Prop)
    (chosen : elect actual)
    (secures : ∀ w, elect w → saved w)
    (alternative : ∃ w, ¬ saved w)
    (incompatible : ∀ w, saved w → ¬ lost w) :
    (∃ w, ¬ saved w ∧ ¬ elect w) ∧ ¬ lost actual := by
  have divided := foreknowledge_is_infallible_in_each_circumstance actual elect saved secures chosen alternative
  exact ⟨divided.2, incompatible actual divided.1⟩

/-- I.40.2 §§2–3. Augustine distinguishes hardening by privation from imparting fault or compelling sin. -/
theorem withheld_grace_need_not_be_a_positive_impulse_to_fault {Person : Type}
    (person : Person)
    (withheld hardened impelled : Person → Prop)
    (omission : withheld person)
    (reading : ∀ p, withheld p → hardened p)
    (noCoercion : ¬ impelled person) :
    hardened person ∧ ¬ (∀ p, hardened p → impelled p) := by
  have hardness := reading person omission
  exact ⟨hardness, fun force => noCoercion (force person hardness)⟩

/-- I.41.1 §3 and 2 §6. Paul’s exclusion of prior deeds precludes a personal merit already earned in such deeds. -/
theorem absence_of_prior_deeds_excludes_a_prenatal_merit_of_choice {Person Act : Type}
    (jacob esau : Person)
    (didBefore meritsBy : Person → Act → Prop)
    (beforeJacob : ∀ a, ¬ didBefore jacob a)
    (beforeEsau : ∀ a, ¬ didBefore esau a)
    (desert : ∀ p a, meritsBy p a → didBefore p a) :
    (∀ a, ¬ meritsBy jacob a) ∧ (∀ a, ¬ meritsBy esau a) := by
  exact ⟨fun a h => beforeJacob a (desert jacob a h), fun a h => beforeEsau a (desert esau a h)⟩

/-- I.41.2 §8 returns to I.40.2 §3. The causal account of mercy cannot be inverted into a universal claim of compulsion to sin. -/
theorem foreseen_evil_and_uncompelled_hardening_limit_the_analogy_with_mercy {Person : Type}
    (person : Person)
    (withheld hardened impelled culpable : Person → Prop)
    (omission : withheld person)
    (reading : ∀ p, withheld p → hardened p)
    (noCoercion : ¬ impelled person)
    (fault : culpable person) :
    (hardened person ∧ culpable person) ∧ ¬ (∀ p, hardened p → impelled p) := by
  have earlier := withheld_grace_need_not_be_a_positive_impulse_to_fault person withheld hardened impelled omission reading noCoercion
  exact ⟨⟨earlier.1, fault⟩, earlier.2⟩

/-- I.41.3 §4. The change of expressions about creation, birth, and death preserves the referent. -/
theorem earlier_and_later_tense_descriptions_can_designate_the_same_known_event {Expression Event : Type}
    (futureWords pastWords : Expression)
    (event : Event)
    (designates : Expression → Event)
    (first : designates futureWords = event)
    (later : designates pastWords = event)
    (words : futureWords ≠ pastWords) :
    futureWords ≠ pastWords ∧ designates futureWords = designates pastWords := by
  exact ⟨words, first.trans later.symm⟩

/-- I.41 c.1. A candidate prior merit which is wholly dependent upon justifying grace cannot make that grace antecedently deserved. SCTA pll1d41c1-d1e3525. -/
theorem gratuitous_justifying_grace_cannot_make_a_prior_claim_to_predestination_out_of_its_own_effect {Act : Type}
    (believes : Act)
    (dependsOnGrace priorMerit : Act → Prop)
    (received : dependsOnGrace believes)
    (precedes : ∀ a, priorMerit a → ¬ dependsOnGrace a) :
    ¬ priorMerit believes := by
  intro claim
  exact precedes believes claim received

/-- I.39 c.1 §2. The Father would not express himself perfectly in a Word that said either less or more. SCTA pll1d39c1-d1e3530. -/
theorem the_words_perfect_expression_excludes_both_omission_and_excess_in_knowledge {Truth : Type}
    (fatherKnows wordKnows : Truth → Prop)
    (perfect : Prop)
    (expression : perfect)
    (omission : ∀ x, fatherKnows x → ¬ wordKnows x → ¬ perfect)
    (excess : ∀ x, wordKnows x → ¬ fatherKnows x → ¬ perfect) :
    ∀ x, fatherKnows x ↔ wordKnows x := by
  intro x
  constructor
  · intro known
    apply Classical.byContradiction
    intro absent
    exact omission x known absent expression
  · intro known
    apply Classical.byContradiction
    intro absent
    exact excess x known absent expression

/-- I.39 c.1 §2, Vetera Novis and Magister Sententiarum, final Augustinian comparison. Human understanding can be lost or gained without the human subject ceasing to be. -/
theorem the_human_word_born_of_knowledge_can_differ_from_the_divine_word_because_their_sources_have_different_modal_profiles {Time Knower Word : Type}
    (before after : Time)
    (human god : Knower)
    (humanWord divineWord : Word)
    (knows : Knower → Time → Prop)
    (source : Word → Knower)
    (first : knows human before)
    (loss : ¬ knows human after)
    (immutable : ∀ a b, knows god a → knows god b)
    (humanOrigin : source humanWord = human)
    (divineOrigin : source divineWord = god) :
    human ≠ god ∧ humanWord ≠ divineWord ∧ ¬ (∀ x a b, knows x a → knows x b) := by
  have difference : human ≠ god := by
    intro same
    have divineBefore : knows god before := same ▸ first
    have divineAfter := immutable before after divineBefore
    exact loss (same.symm ▸ divineAfter)
  have words : humanWord ≠ divineWord := fun same => difference (humanOrigin.symm.trans ((congrArg source same).trans divineOrigin))
  exact ⟨difference, words, fun universal => loss (universal human before after first)⟩

/-- I.41. Augustine retracts the claim that believing on our side excludes its being a gift. SCTA pll1d41c2-d1e3533. -/
theorem faith_and_works_can_be_attributed_to_a_willing_recipient_and_to_the_giver_who_prepares_the_will {Act : Type}
    (faith goodWork : Act)
    (humanActs voluntary preparedByGrace : Act → Prop)
    (believing : humanActs faith)
    (working : humanActs goodWork)
    (consent : ∀ a, humanActs a → voluntary a)
    (preparation : ∀ a, humanActs a → preparedByGrace a) :
    (voluntary faith ∧ preparedByGrace faith) ∧ (voluntary goodWork ∧ preparedByGrace goodWork) ∧ ¬ (∀ a, voluntary a → ¬ preparedByGrace a) := by
  have faithsWill := consent faith believing
  have gift := preparation faith believing
  exact ⟨⟨faithsWill, gift⟩, ⟨consent goodWork working, preparation goodWork working⟩, fun rival => rival faith faithsWill gift⟩

/-- I.39. Lombard distinguishes the succession of particular creatures from the non-successive knowledge of each dated condition. SCTA pll1d39c4-d1e3526. -/
theorem a_changing_series_of_created_events_can_be_known_without_a_change_in_the_knowledge_of_any_dated_event {Stage Moment : Type}
    (earlier later : Moment)
    (occurs : Moment → Prop)
    (represented : Stage → Moment → Prop)
    (first : occurs earlier)
    (last : ¬ occurs later)
    (accuracy : ∀ s t, represented s t ↔ occurs t) :
    (∀ s, represented s earlier ∧ ¬ represented s later) ∧ (∀ s u t, represented s t ↔ represented u t) := by
  constructor
  · intro s
    exact ⟨(accuracy s earlier).2 first, fun yes => last ((accuracy s later).1 yes)⟩
  · intro s u t
    exact (accuracy s t).trans (accuracy u t).symm

/-- I.40 c.1 §1. For Augustine's comparison of crowns, match holders by a
fixed, fully occupied set of crowns, with no holder occupying two at once.
The theorem proves a bijective relation on the ranges of the assignments.
SCTA pll1d40c1-d1e3533. -/
theorem preserving_every_crown_establishes_a_one_to_one_correspondence_of_its_holders_despite_a_substitution {Crown Person : Type}
    (former later : Crown → Person) (transferred : Crown)
    (beforeUnique : ∀ x y, former x = former y → x = y)
    (afterUnique : ∀ x y, later x = later y → x = y)
    (transfer : former transferred ≠ later transferred) :
    ∃ paired : Person → Person → Prop,
      (∀ x y, paired x y ↔ ∃ c, former c = x ∧ later c = y) ∧
      (∀ c, ∃ p, paired (former c) p ∧ ∀ q, paired (former c) q → q = p) ∧
      (∀ c, ∃ p, paired p (later c) ∧ ∀ q, paired q (later c) → q = p) ∧
      (paired (former transferred) (later transferred) ∧ former transferred ≠ later transferred) := by
  refine ⟨fun x y => ∃ c, former c = x ∧ later c = y, fun _ _ => Iff.rfl, ?_, ?_, ⟨⟨transferred, rfl, rfl⟩, transfer⟩⟩
  · intro c
    refine ⟨later c, ⟨c, rfl, rfl⟩, ?_⟩
    rintro p ⟨other, oldHolder, newHolder⟩
    exact newHolder.symm.trans (congrArg later (beforeUnique other c oldHolder))
  · intro c
    refine ⟨former c, ⟨c, rfl, rfl⟩, ?_⟩
    rintro p ⟨other, oldHolder, newHolder⟩
    exact oldHolder.symm.trans (congrArg former (afterUnique other c newHolder))

/-- I.40 c.1 §1. Test the bare necessary condition before adding the
interpretation that all crowns remain assigned. SCTA pll1d40c1-d1e3533. -/
theorem a_condition_on_receiving_anothers_crown_alone_does_not_require_all_vacancies_to_be_filled :
    ∃ before after : Bool → Prop,
      (∀ receiver, after receiver → ¬ before receiver →
        ∃ former, before former ∧ ¬ after former) ∧
      (∃ former, before former) ∧ ¬ (∃ receiver, after receiver) := by
  refine ⟨fun p => p = true, fun _ => False, ?_, ⟨true, rfl⟩, ?_⟩
  · intro _ newHolder
    exact False.elim newHolder
  · rintro ⟨_, impossible⟩
    exact impossible

/-- I.40 c.1 §5. Two possible orders are distinguished from temporal stages
within either order. Irreversibility is expressed by persistence of having
already completed a deed, not by continued performance of it.
SCTA pll1d40c1-d1e3576. -/
theorem a_fixed_eternal_decree_in_each_order_is_compatible_with_an_alternative_decree_and_an_irreversible_completed_deed :
    ∃ (elected completed : Bool → Nat → Prop),
      (∀ w t u, elected w t ↔ elected w u) ∧
      (∀ t, elected true t ∧ ¬ elected false t) ∧
      (∀ w, ¬ completed w 0 ∧ completed w 1) ∧
      (∀ w t u, t ≤ u → completed w t → completed w u) := by
  refine ⟨fun w _ => w = true, fun _ t => 1 ≤ t, fun _ _ _ => Iff.rfl,
    fun _ => ⟨rfl, (by decide : false ≠ true)⟩,
    fun _ => ⟨(by decide : ¬ 1 ≤ 0), Nat.le_refl 1⟩, ?_⟩
  intro _ _ _ order already
  exact Nat.le_trans already order

/-- I.41. The early exposition invokes concealed merits amid one mass of sinners. Lombard presents the interpretation by a prior claim against the common doctrine of gratuitous justification. Whether the alleged merit is observable does not alter the inference from strict desert to debt. SCTA pll1d41c2-d1e3609. -/
theorem concealment_of_a_supposed_merit_cannot_preserve_gratuity_if_that_merit_would_make_justification_a_debt {Act : Type}
    (claimed : Act)
    (hidden earnsFirstGrace dependsOnFirstGrace : Act → Prop)
    (gift debt : Prop)
    (concealed : hidden claimed)
    (gratuity : gift)
    (incompatible : gift → ¬ debt)
    (desert : ∀ a, earnsFirstGrace a → debt)
    (received : dependsOnFirstGrace claimed)
    (independent : ∀ a, earnsFirstGrace a → ¬ dependsOnFirstGrace a) :
    (hidden claimed ∧ ¬ earnsFirstGrace claimed) ∧ ¬ (∃ a, hidden a ∧ earnsFirstGrace a) ∧ ¬ debt := by
  have earlier := gratuitous_justifying_grace_cannot_make_a_prior_claim_to_predestination_out_of_its_own_effect claimed dependsOnFirstGrace earnsFirstGrace received independent
  have free := incompatible gratuity
  exact ⟨⟨concealed, earlier⟩, fun ⟨a, _, earns⟩ => free (desert a earns), free⟩

/-- I.41. Augustine explicitly reapplies the statement about the willing penitent to subsequent mercy. The preceding call supplies a contrary instance to the unrestricted claim that every mercy waits for a will already present. SCTA pll1d41c2-d1e3658. -/
theorem mercy_responding_to_a_penitents_will_is_compatible_with_a_prior_call_preparing_that_very_will {Occasion : Type}
    (call response : Occasion)
    (mercy willAlreadyPresent : Occasion → Prop)
    (prevenient : mercy call ∧ ¬ willAlreadyPresent call)
    (subsequent : mercy response ∧ willAlreadyPresent response) :
    (∃ t, mercy t ∧ ¬ willAlreadyPresent t) ∧ (∃ t, mercy t ∧ willAlreadyPresent t) ∧ call ≠ response ∧ ¬ (∀ t, mercy t → willAlreadyPresent t) := by
  exact ⟨⟨call, prevenient⟩, ⟨response, subsequent⟩, fun same => prevenient.2 (same.symm ▸ subsequent.2), fun all => prevenient.2 (all call prevenient.1)⟩

/-- I.41. Lombard calls it probable that Augustine also retracted the earlier hidden-merits sentence because he explicitly corrects words immediately following. A correction of an adjacent sentence does not itself constitute an explicit correction of the first. SCTA pll1d41c2-d1e3658. -/
theorem an_explicit_correction_of_the_following_statement_does_not_by_itself_document_a_retraction_of_every_preceding_statement {Statement : Type}
    (merits peace : Statement)
    (comesBefore : Statement → Statement → Prop)
    (adjacent : comesBefore merits peace)
    (irreflexive : ∀ t, ¬ comesBefore t t) :
    merits ≠ peace ∧ (∃ corrected : Statement → Prop, corrected peace ∧ ¬ corrected merits) ∧ (∃ corrected : Statement → Prop, corrected peace ∧ corrected merits) := by
  have distinct : merits ≠ peace := fun same => irreflexive peace (same ▸ adjacent)
  exact ⟨distinct, ⟨fun t => t = peace, rfl, distinct⟩, ⟨fun t => t = peace ∨ t = merits, Or.inl rfl, Or.inr rfl⟩⟩

/-- I.41. The other solution denies that anyone earns first grace and distinguishes two grounds of judgment about rejecting sinners. The failure to deserve total rejection is not a positive title to justification. Lombard dismisses the solution as frivolous. SCTA pll1d41c2-d1e3674. -/
theorem not_deserving_total_rejection_and_deserving_justification_can_diverge_in_the_reconciliation_lombard_reports_and_rejects {Person : Type}
    (one another : Person)
    (earnsGrace deservesRejection : Person → Prop)
    (free : ∀ p, ¬ earnsGrace p)
    (lesser : ¬ deservesRejection one)
    (extreme : deservesRejection another) :
    (¬ deservesRejection one ∧ ¬ earnsGrace one) ∧ (deservesRejection another ∧ ¬ earnsGrace another) ∧ ¬ (∀ p, ¬ deservesRejection p → earnsGrace p) ∧ one ≠ another := by
  exact ⟨⟨lesser, free one⟩, ⟨extreme, free another⟩, fun promotion => free one (promotion one lesser), fun same => lesser (same.symm ▸ extreme)⟩

/-- I.41. Futurity ceases already when the event is present. The word for advance knowledge drops out then and after the event, although knowledge continues in all three phases. SCTA pll1d41c3-d1e3506. -/
theorem the_loss_of_the_name_foreknown_begins_at_the_event_without_any_interruption_in_knowledge {Time : Type}
    (before present after : Time)
    (known future foreknown : Time → Prop)
    (immutable : ∀ t, known t)
    (tense : ∀ t, foreknown t ↔ known t ∧ future t)
    (first : future before)
    (occurs : ¬ future present)
    (completed : ¬ future after) :
    (foreknown before ∧ known before) ∧ (known present ∧ ¬ foreknown present) ∧ (known after ∧ ¬ foreknown after) ∧ ¬ (∀ t, known t → foreknown t) := by
  have restriction : ∀ t, foreknown t → future t := fun t h => ((tense t).1 h).2
  have occursNow := past_event_remains_known_without_future_tense present known future foreknown immutable occurs restriction
  have past := past_event_remains_known_without_future_tense after known future foreknown immutable completed restriction
  exact ⟨⟨(tense before).2 ⟨immutable before,first⟩,immutable before⟩,occursNow,past,fun all => occursNow.2 (all present occursNow.1)⟩

/-- I.41. The objector presents the birth of a determinate man and the creation of the world as separate cases. The loss common to those cases concerns a once-true relation to the future. SCTA pll1d41c3-d1e3513. -/
theorem the_two_objections_from_a_completed_birth_and_a_created_world_exchange_the_future_description_for_the_known_event {Event : Type}
    (birth creation : Event)
    (knownEarlier knownNow futureEarlier futureNow : Event → Prop)
    (first : futureEarlier birth ∧ futureEarlier creation)
    (occurred : ¬ futureNow birth ∧ ¬ futureNow creation)
    (recognized : knownEarlier birth ∧ knownEarlier creation)
    (unchanged : ∀ v, knownEarlier v → knownNow v) :
    ((knownNow birth ∧ ¬ futureNow birth) ∧ (knownNow creation ∧ ¬ futureNow creation)) ∧ ¬ (∀ v, futureEarlier v → ¬ futureNow v → ¬ knownNow v) ∧ ¬ (∃ v, knownEarlier v ∧ ¬ knownNow v) := by
  have person := unchanged birth recognized.1
  have world := unchanged creation recognized.2
  exact ⟨⟨⟨person,occurred.1⟩,world,occurred.2⟩,(fun loss => loss birth first.1 occurred.1 person),fun ⟨v,h,lost⟩ => lost (unchanged v h)⟩

/-- I.41. Cras, hodie and heri are demonstratives of one day from adjacent speaking positions. Keeping cras unchanged at the next position instead shifts the referent forward. SCTA pll1d41c3-d1e3516. -/
theorem tomorrow_today_and_yesterday_name_one_day_from_three_different_speaking_positions
    (earlier middle later : Nat)
    (tomorrow today yesterday : Nat → Nat)
    (adjacent : middle = earlier + 1 ∧ later = middle + 1)
    (next : ∀ d, tomorrow d = d + 1)
    (present : ∀ d, today d = d)
    (previous : ∀ d, yesterday (d + 1) = d) :
    (tomorrow earlier = today middle ∧ today middle = yesterday later) ∧ tomorrow middle ≠ today middle ∧ ¬ (∀ t, tomorrow t = middle) := by
  have t := next earlier
  have m := present middle
  have p : yesterday later = middle := adjacent.2 ▸ previous middle
  have n := next middle
  constructor
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,fun all => by have eqMiddle := all middle; omega⟩

/-- I.41. Augustine compares two communities affirming the same Christ before and after his coming. Lombard selects birth and death. The two confessions name the same occurrences in both pairs. SCTA pll1d41c3-d1e3516. -/
theorem the_fathers_prospective_confession_and_the_churches_retrospective_confession_can_agree_on_both_birth_and_death {Words Event : Type}
    (birthToCome birthPast deathToCome deathPast : Words)
    (birth death : Event)
    (designates : Words → Event)
    (fathers church : Words → Prop)
    (events : birth ≠ death)
    (first : designates birthToCome = birth ∧ designates deathToCome = death)
    (later : designates birthPast = birth ∧ designates deathPast = death)
    (changed : birthToCome ≠ birthPast ∧ deathToCome ≠ deathPast)
    (professed : fathers birthToCome ∧ fathers deathToCome)
    (confessed : church birthPast ∧ church deathPast) :
    (designates birthToCome = designates birthPast ∧ designates deathToCome = designates deathPast) ∧ (∃ x y, fathers x ∧ church y ∧ x ≠ y ∧ designates x = birth ∧ designates y = birth) ∧ (∃ x y, fathers x ∧ church y ∧ x ≠ y ∧ designates x = death ∧ designates y = death) ∧ designates birthToCome ≠ designates deathPast := by
  have born := earlier_and_later_tense_descriptions_can_designate_the_same_known_event birthToCome birthPast birth designates first.1 later.1 changed.1
  have died := earlier_and_later_tense_descriptions_can_designate_the_same_known_event deathToCome deathPast death designates first.2 later.2 changed.2
  exact ⟨⟨born.2,died.2⟩,⟨birthToCome,birthPast,professed.1,confessed.1,born.1,first.1,later.1⟩,⟨deathToCome,deathPast,professed.2,confessed.2,died.1,first.2,later.2⟩,fun mix => events (first.1.symm.trans (mix.trans later.2))⟩

/-- I.39. The two proposed changes in today’s readers. SCTA pll1d39c1-d1e3504. -/
theorem the_two_possible_changes_in_todays_readers_imply_neither_an_acquisition_nor_a_loss_of_knowledge_in_time {Order Stage Person : Type}
    (actual other : Order)
    (first second : Person)
    (reads : Order → Person → Prop)
    (known : Order → Stage → Person → Prop)
    (here : ¬ reads actual first ∧ reads actual second)
    (there : reads other first ∧ ¬ reads other second)
    (truth : ∀ w t p, known w t p ↔ reads w p) :
    (∀ t, ¬ known actual t first ∧ known other t first) ∧ (∀ t, known actual t second ∧ ¬ known other t second) ∧ ¬ (∃ w s t p, known w s p ∧ ¬ known w t p) := by
  refine ⟨fun t => ⟨fun h => here.1 ((truth actual t first).1 h),(truth other t first).2 there.1⟩,fun t => ⟨(truth actual t second).2 here.2,fun h => there.2 ((truth other t second).1 h)⟩,?_⟩
  rintro ⟨w,s,t,p,old,no⟩
  exact no ((truth w t p).2 ((truth w s p).1 old))

/-- I.39. Equal knowledge and a distinct source of personal origin. SCTA pll1d39c1-d1e3530. -/
theorem an_asymmetry_of_generation_and_knowing_from_another_is_compatible_with_the_same_range_of_truth_in_father_and_word {Person Truth : Type}
    (father son : Person)
    (knows : Person → Truth → Prop)
    (fromPerson : Person → Person → Prop)
    (perfect : Prop)
    (expresses : perfect)
    (missing : ∀ x, knows father x → ¬ knows son x → ¬ perfect)
    (excess : ∀ x, knows son x → ¬ knows father x → ¬ perfect)
    (origin : fromPerson son father)
    (unbegotten : ¬ fromPerson father son) :
    (∀ x, knows father x ↔ knows son x) ∧ father ≠ son ∧ ¬ (∀ p q, (∀ x, knows p x ↔ knows q x) → (fromPerson q p → fromPerson p q)) := by
  have same := the_words_perfect_expression_excludes_both_omission_and_excess_in_knowledge (knows father) (knows son) perfect expresses missing excess
  have distinct : father ≠ son := by
    intro heq
    subst son
    exact unbegotten origin
  exact ⟨same,distinct,fun all => unbegotten (all father son same origin)⟩

/-- I.39. What makes immutability carry over to knowledge. SCTA pll1d39c1-d1e3544. -/
theorem identity_of_divine_knowledge_and_essence_carries_invariance_of_essence_over_to_knowledge_and_its_measure {Stage Reality : Type}
    (first second : Stage)
    (essence wisdom knowing : Stage → Reality)
    (measure : Reality → Nat)
    (art : ∀ t, knowing t = wisdom t)
    (simplicity : ∀ t, wisdom t = essence t)
    (stable : essence first = essence second) :
    knowing first = knowing second ∧ measure (knowing first) = measure (knowing second) ∧ ¬ (measure (knowing first) < measure (knowing second)) ∧ ¬ (measure (knowing second) < measure (knowing first)) := by
  have equal : knowing first = knowing second := (art first).trans ((simplicity first).trans (stable.trans ((simplicity second).symm.trans (art second).symm)))
  rw [equal]
  exact ⟨rfl,rfl,Nat.lt_irrefl _,Nat.lt_irrefl _⟩

/-- I.39. The possible work and the knowledge of vision. SCTA pll1d39c2-d1e3504. -/
theorem the_unmade_possibility_can_be_known_as_possible_without_belonging_to_the_actual_range_of_the_knowledge_of_vision {Order Stage Work : Type}
    (actual other : Order)
    (work : Work)
    (possible understood : Work → Prop)
    (realized : Order → Work → Prop)
    (vision : Order → Stage → Work → Prop)
    (power : possible work)
    (intelligence : ∀ x, possible x → understood x)
    (unmade : ¬ realized actual work)
    (alternative : realized other work)
    (accuracy : ∀ w t x, vision w t x ↔ realized w x) :
    (understood work ∧ (∀ t, ¬ vision actual t work)) ∧ (∀ t, vision other t work) ∧ actual ≠ other ∧ ¬ (∃ t, ¬ vision other t work) := by
  have timeless := counterfactual_knowledge_is_not_acquisition_in_time actual other (fun w => realized w work) (fun w t => vision w t work) unmade alternative (fun w h t => (accuracy w t work).2 h)
  exact ⟨⟨intelligence work power,fun t h => unmade ((accuracy actual t work).1 h)⟩,(fun t => (accuracy other t work).2 alternative),timeless⟩

/-- I.39. What it would mean to know more works. SCTA pll1d39c3-d1e3501. -/
theorem knowing_all_the_actual_works_and_one_additional_work_makes_the_alternative_range_properly_include_the_actual_range {Work Stage : Type}
    (extra : Work)
    (actual other : Work → Prop)
    (knownThere : Stage → Work → Prop)
    (retains : ∀ x, actual x → other x)
    (additional : other extra)
    (absent : ¬ actual extra)
    (eternal : ∀ t x, other x → knownThere t x) :
    (∀ x, actual x → other x) ∧ ¬ (∀ x, other x → actual x) ∧ (∃ x, other x ∧ ¬ actual x) ∧ ¬ (∃ t, ¬ knownThere t extra) := by
  have p := a_wider_possible_range_does_not_require_learning_in_that_history extra actual other knownThere additional absent eternal
  exact ⟨retains,fun covers => absent (covers extra additional),p⟩

/-- I.39. Jerome on the animals and an apocryphal guardian. SCTA pll1d39c4-d1e3501. -/
theorem a_general_order_for_each_kind_does_not_by_itself_assign_a_particular_guardian_to_every_animal {Being Kind : Type}
    (animal person : Being)
    (kind : Being → Kind)
    (order : Kind → Prop)
    (governed specialGuardian : Being → Prop)
    (care : ∀ k, order k)
    (ordinary : ∀ x, order (kind x) → governed x)
    (human : specialGuardian person)
    (apocryphal : ¬ specialGuardian animal) :
    (governed animal ∧ ¬ specialGuardian animal) ∧ (governed person ∧ specialGuardian person) ∧ ¬ (∀ x, order (kind x) → specialGuardian x) := by
  have all : ∀ x, governed x := fun x => ordinary x (care (kind x))
  exact ⟨⟨all animal,apocryphal⟩,⟨all person,human⟩,fun everyone => apocryphal (everyone animal (care (kind animal)))⟩

/-- I.39. Knowing how many there are and giving a law. SCTA pll1d39c4-d1e3526. -/
theorem the_knowledge_of_different_dated_numbers_requires_neither_recounting_nor_the_same_recipient_of_the_moral_law {Being Moment Stage : Type}
    (ox : Being)
    (early late : Moment)
    (creature governed lawReceiver rational : Being → Prop)
    (number : Moment → Nat)
    (knownNumber : Stage → Moment → Nat)
    (beast : creature ox)
    (care : ∀ x, creature x → governed x)
    (irrational : ¬ rational ox)
    (address : ∀ x, lawReceiver x → rational x)
    (count : ∀ s t, knownNumber s t = number t)
    (change : number early ≠ number late) :
    (governed ox ∧ ¬ lawReceiver ox) ∧ (∀ s t m, knownNumber s m = knownNumber t m) ∧ (∀ s, knownNumber s early ≠ knownNumber s late) := by
  have animal := universal_care_can_include_oxen_without_giving_them_the_rational_law ox creature governed lawReceiver rational beast care irrational address
  exact ⟨animal,(fun s t m => (count s m).trans (count t m).symm),fun s heq => change ((count s early).symm.trans (heq.trans (count s late)))⟩

/-- I.39. Which things in the closing summary are foreknown. SCTA pll1d39c4-d1e3581. -/
theorem knowing_all_temporal_goods_and_evils_does_not_make_every_known_evil_either_future_or_a_prepared_saving_good {Thing : Type}
    (pastWrong futureWrong : Thing)
    (known future forecast prepared good : Thing → Prop)
    (past : known pastWrong ∧ ¬ future pastWrong)
    (later : future futureWrong)
    (wrong : ¬ good futureWrong)
    (range : ∀ x, forecast x → future x)
    (complete : ∀ x, future x → forecast x)
    (objects : ∀ x, prepared x → good x)
    (priority : ∀ x, prepared x → forecast x) :
    (known pastWrong ∧ ¬ forecast pastWrong) ∧ (forecast futureWrong ∧ ¬ prepared futureWrong) ∧ (∀ x, prepared x → forecast x) ∧ ¬ (∀ x, forecast x → prepared x) := by
  have p := foreknowledge_has_a_wider_range_than_the_preparation_of_grace futureWrong future forecast prepared good later wrong complete objects priority
  exact ⟨⟨past.1,fun h => past.2 (range pastWrong h)⟩,⟨complete futureWrong later,fun h => wrong (objects futureWrong h)⟩,p⟩

/-- I.39. What the concluding gloss on reprobation predicates. SCTA pll1d40c1-d1e3524. -/
theorem foreseeing_another_persons_fault_unto_death_does_not_make_that_fault_a_saving_good_prepared_by_god {Person Act : Type}
    (chosen other : Person)
    (benefit fault : Act)
    (elect foreseenPerishing : Person → Prop)
    (foresees prepared saving authored evilAct : Act → Prop)
    (commits : Person → Act → Prop)
    (beneficiary : elect chosen)
    (gift : elect chosen → prepared benefit)
    (condemned : foreseenPerishing other)
    (event : foreseenPerishing other → commits other fault ∧ foresees fault)
    (good : ∀ a, prepared a → saving a)
    (evil : evilAct fault)
    (unsaving : ∀ a, evilAct a → ¬ saving a)
    (ownership : ∀ a, authored a → ¬ evilAct a) :
    (prepared benefit ∧ saving benefit) ∧ (commits other fault ∧ foresees fault ∧ ¬ prepared fault ∧ ¬ authored fault) ∧ ¬ (∀ a, foresees a → prepared a) := by
  have present := event condemned
  have saved := gift beneficiary
  have unprepared : ¬ prepared fault := fun h => unsaving fault evil (good fault h)
  have notAuthored : ¬ authored fault := fun h => ownership fault h evil
  exact ⟨⟨saved,good benefit saved⟩,⟨present.1,present.2,unprepared,notAuthored⟩,fun all => unprepared (all fault present.2)⟩

/-- I.40. The crown beside the children promised to Abraham. SCTA pll1d40c1-d1e3533. -/
theorem augustines_appeal_to_the_promise_to_abraham_needs_the_preservation_of_the_number_as_well_as_the_possibility_of_replacement {Person Place : Type}
    (former : Person)
    (place : Place)
    (occupies : Person → Place → Prop)
    (promised : Place → Prop)
    (allotted : promised place)
    (fulfilment : ∀ p, promised p → (∃ who, occupies who p))
    (excluded : ¬ occupies former place) :
    (∃ other, occupies other place ∧ other ≠ former) ∧ ¬ (∀ p, promised p → (∀ who, occupies who p → who = former)) := by
  obtain ⟨other,assigned⟩ := fulfilment place allotted
  have diff : other ≠ former := fun heq => excluded (heq ▸ assigned)
  exact ⟨⟨other,assigned,diff⟩,fun remains => diff (remains place allotted other assigned)⟩

/-- I.40. The numerical inference in the grace objection. SCTA pll1d40c1-d1e3565. -/
theorem the_increase_or_decrease_in_the_objection_from_grace_depends_on_what_happens_to_the_other_recipients
    (countOthers original removed increased replaced : Nat)
    (starting : original = countOthers + 1)
    (removal : removed = countOthers)
    (addition : increased = original + 1)
    (substitution : replaced = removed + 1) :
    (removed < original ∧ original < increased) ∧ (replaced = original ∧ removed ≠ replaced) := by
  have less : removed < original := by rw [removal,starting]; exact Nat.lt_succ_self _
  have more : original < increased := by rw [addition]; exact Nat.lt_succ_self _
  have same : replaced = original := by rw [substitution,removal,starting]
  exact ⟨⟨less,more⟩,⟨same,fun eq => (Nat.ne_of_lt less) (eq.trans same)⟩⟩

/-- I.40. The premise on which the renewed objection depends. SCTA pll1d40c1-d1e3573. -/
theorem the_renewed_objection_is_valid_on_its_necessity_premise_but_actual_eternal_election_does_not_supply_that_premise {Order : Type}
    (actual : Order)
    (elect saved lost : Order → Prop)
    (chosen : elect actual)
    (secures : ∀ w, elect w → saved w)
    (excludes : ∀ w, saved w → ¬ lost w)
    (alternative : ∃ w, ¬ saved w) :
    ((∀ w, elect w) → (∀ w, ¬ lost w)) ∧ ¬ lost actual ∧ (∃ w, ¬ elect w ∧ ¬ saved w) ∧ ¬ (∀ w, elect w) := by
  have prior := the_foreknowledge_distinction_separates_alternative_loss_from_loss_while_elect actual elect saved lost chosen secures alternative excludes
  obtain ⟨other,noSaved,noChoice⟩ := prior.1
  exact ⟨(fun all w => excludes w (secures w (all w))),prior.2,⟨other,noChoice,noSaved⟩,fun all => noChoice (all other)⟩

/-- I.40. A single election and its several effects. SCTA pll1d40c2-d1e3501. -/
theorem present_justification_help_toward_perseverance_and_future_beatitude_are_distinct_effects_of_the_prepared_grace {Person Good : Type}
    (recipient : Person)
    (justice aid glory : Good)
    (chosen : Person → Prop)
    (prepared givenNow later : Person → Good → Prop)
    (choice : chosen recipient)
    (plan : ∀ p, chosen p → prepared p justice ∧ prepared p aid ∧ prepared p glory)
    (actual : givenNow recipient justice ∧ givenNow recipient aid)
    (future : later recipient glory ∧ ¬ givenNow recipient glory) :
    (prepared recipient justice ∧ prepared recipient aid ∧ prepared recipient glory) ∧ (givenNow recipient justice ∧ givenNow recipient aid ∧ later recipient glory) ∧ justice ≠ glory ∧ aid ≠ glory := by
  have first : justice ≠ glory := fun eq => future.2 (eq ▸ actual.1)
  have second : aid ≠ glory := fun eq => future.2 (eq ▸ actual.2)
  exact ⟨plan recipient choice,⟨actual.1,actual.2,future.1⟩,first,second⟩

/-- I.40. The rule in the Hypomnesticon. SCTA pll1d40c2-d1e3518. -/
theorem the_pseudo_augustinian_rule_indexes_the_prepared_penalty_to_foreseen_fault_and_distinguishes_the_two_objects {Person Object : Type}
    (person : Person)
    (fault penalty : Object)
    (knows prepares : Object → Prop)
    (own : Person → Object → Prop)
    (awardedFor : Person → Object → Object → Prop)
    (known : knows fault)
    (notPrepared : ¬ prepares fault)
    (sentence : awardedFor person penalty fault)
    (justice : ∀ p y x, awardedFor p y x → own p x ∧ prepares y) :
    (own person fault ∧ knows fault ∧ ¬ prepares fault) ∧ (awardedFor person penalty fault ∧ prepares penalty ∧ penalty ≠ fault) ∧ ¬ (∀ x, knows x → prepares x) := by
  have award := justice person penalty fault sentence
  have difference := foreseen_fault_and_prepared_punishment_are_distinct fault penalty knows prepares known notPrepared award.2
  exact ⟨⟨award.1,known,notPrepared⟩,⟨sentence,award.2,Ne.symm difference.1⟩,fun all => notPrepared (all fault known)⟩

/-- I.40. The recipients and the gift of perseverance. SCTA pll1d40c2-d1e3538. -/
theorem the_gift_of_perseverance_can_be_prepared_before_a_recipient_can_have_earned_it_by_mature_obedience {Person : Type}
    (infant : Person)
    (receives mature earlierObedience foreseen prepared : Person → Prop)
    (grant : receives infant)
    (age : ¬ mature infant)
    (capacity : ∀ p, earlierObedience p → mature p)
    (foresight : ∀ p, receives p → foreseen p)
    (plan : ∀ p, receives p → prepared p) :
    (receives infant ∧ foreseen infant ∧ prepared infant ∧ ¬ earlierObedience infant) ∧ ¬ (∀ p, receives p → earlierObedience p) := by
  have without : ¬ earlierObedience infant := fun h => age (capacity infant h)
  exact ⟨⟨grant,foresight infant grant,plan infant grant,without⟩,fun all => without (all infant grant)⟩

/-- I.40. One person under punishment and under the act of sinning. SCTA pll1d40c2-d1e3559. -/
theorem preparing_the_guilty_person_for_punishment_does_not_prepare_that_person_to_commit_the_offence {Person Object : Type}
    (guilty saint : Person)
    (fault penalty justice loss : Object)
    (preparedFor : Person → Object → Prop)
    (equitable : Object → Prop)
    (sentence : preparedFor guilty penalty)
    (gift : preparedFor saint justice)
    (rule : ∀ p x, preparedFor p x → equitable x)
    (malice : ¬ equitable fault)
    (unjustLoss : ¬ equitable loss) :
    (preparedFor guilty penalty ∧ ¬ preparedFor guilty fault) ∧ (preparedFor saint justice ∧ ¬ preparedFor guilty loss) ∧ penalty ≠ fault := by
  have no : ¬ preparedFor guilty fault := fun h => malice (rule guilty fault h)
  exact ⟨⟨sentence,no⟩,⟨gift,fun h => unjustLoss (rule guilty loss h)⟩,fun eq => no (eq ▸ sentence)⟩

/-- I.40. The asymmetry of desert in the letter to Sixtus. SCTA pll1d40c2-d1e3577. -/
theorem the_desert_of_withholding_mercy_does_not_imply_a_parallel_antecedent_desert_in_the_recipient_of_mercy {Person : Type}
    (condemned released : Person)
    (withheld hardened impelled meritsWithholding meritsMercy owed receivesFreely : Person → Prop)
    (withholding : withheld condemned)
    (hardening : ∀ p, withheld p → hardened p)
    (noForce : ¬ impelled condemned)
    (debt : meritsWithholding condemned)
    (freedom : receivesFreely released)
    (gratuitous : ∀ p, receivesFreely p → ¬ owed p)
    (merit : ∀ p, meritsMercy p → owed p) :
    (hardened condemned ∧ meritsWithholding condemned ∧ ¬ impelled condemned) ∧ (receivesFreely released ∧ ¬ meritsMercy released) ∧ ¬ (∀ p, receivesFreely p → meritsMercy p) := by
  have p := withheld_grace_need_not_be_a_positive_impulse_to_fault condemned withheld hardened impelled withholding hardening noForce
  have unearned : ¬ meritsMercy released := fun claim => gratuitous released freedom (merit released claim)
  exact ⟨⟨p.1,debt,noForce⟩,⟨freedom,unearned⟩,fun common => unearned (common released freedom)⟩

/-- I.40. A hidden reason for withholding mercy. SCTA pll1d40c2-d1e3614. -/
theorem an_unknown_just_ground_for_withholding_mercy_need_not_be_a_positive_impulse_to_the_sinners_fault {Person Reason : Type}
    (sinner : Person)
    (withheld hardened impelled : Person → Prop)
    (justGround understood : Reason → Prop)
    (withholding : withheld sinner)
    (hardening : ∀ p, withheld p → hardened p)
    (noForce : ¬ impelled sinner)
    (equity : ∃ r, justGround r)
    (hidden : ∀ r, justGround r → ¬ understood r) :
    (hardened sinner ∧ ¬ impelled sinner) ∧ (∃ r, justGround r ∧ ¬ understood r) ∧ ¬ (∃ r, justGround r ∧ understood r) := by
  have how := withheld_grace_need_not_be_a_positive_impulse_to_fault sinner withheld hardened impelled withholding hardening noForce
  obtain ⟨r,grounds⟩ := equity
  refine ⟨⟨how.1,noForce⟩,⟨r,grounds,hidden r grounds⟩,?_⟩
  rintro ⟨other,reason,seen⟩
  exact hidden other reason seen

/-- I.41. The temporal desert and the eternal decision. SCTA pll1d41c1-d1e3516. -/
theorem the_temporal_desert_of_hardening_does_not_make_the_earlier_divine_decision_a_reward_for_that_desert {Person Act : Type}
    (jacob esau : Person)
    (offense : Act)
    (didBefore earnsThen didLater warrantsWithholding : Person → Act → Prop)
    (first : ∀ x, ¬ didBefore jacob x)
    (second : ∀ x, ¬ didBefore esau x)
    (ground : ∀ p x, earnsThen p x → didBefore p x)
    (later : didLater esau offense)
    (desert : ∀ p x, didLater p x → warrantsWithholding p x) :
    (∀ x, ¬ earnsThen jacob x) ∧ (∀ x, ¬ earnsThen esau x) ∧ (warrantsWithholding esau offense ∧ ¬ earnsThen esau offense) ∧ ¬ (∀ p x, warrantsWithholding p x → earnsThen p x) := by
  have twins := absence_of_prior_deeds_excludes_a_prenatal_merit_of_choice jacob esau didBefore earnsThen first second ground
  have warrant := desert esau offense later
  exact ⟨twins.1,twins.2,⟨warrant,twins.2 offense⟩,fun all => twins.2 offense (all esau offense warrant)⟩

/-- I.41. Augustine’s earlier order of faith and works. SCTA pll1d41c2-d1e3507. -/
theorem the_earlier_allocation_of_faith_and_works_makes_the_gift_of_the_spirit_an_intermediate_step {Ground : Type}
    (faith election spirit work life : Ground)
    (before : Ground → Ground → Prop)
    (faithFirst : before faith election)
    (bestows : before election spirit)
    (enables : before spirit work)
    (attains : before work life)
    (trans : ∀ x y z, before x y → before y z → before x z)
    (strict : ∀ x, ¬ before x x) :
    (before faith spirit ∧ before election work ∧ before faith life) ∧ ¬ before election faith := by
  have fs := trans faith election spirit faithFirst bestows
  have ew := trans election spirit work bestows enables
  have fl := trans faith work life (trans faith spirit work fs enables) attains
  exact ⟨⟨fs,ew,fl⟩,fun reverse => strict faith (trans faith election faith faithFirst reverse)⟩

/-- I.41. Who believes when Paul calls faith a gift?. SCTA pll1d41c2-d1e3533. -/
theorem the_spirit_can_give_the_faith_by_which_a_person_believes_without_becoming_the_believer_in_that_persons_place {Act Person : Type}
    (faith goodWork : Act)
    (recipient giver : Person)
    (acts willing prepared : Act → Prop)
    (performs : Person → Act → Prop)
    (believes : acts faith)
    (works : acts goodWork)
    (voluntary : ∀ x, acts x → willing x)
    (gift : ∀ x, acts x → prepared x)
    (subject : performs recipient faith)
    (personal : ∀ p, performs p faith → p = recipient)
    (distinct : giver ≠ recipient) :
    (performs recipient faith ∧ ¬ performs giver faith) ∧ (willing faith ∧ prepared faith) ∧ (willing goodWork ∧ prepared goodWork) ∧ ¬ (∀ x, prepared x → performs giver x) := by
  have shared := faith_and_works_can_be_attributed_to_a_willing_recipient_and_to_the_giver_who_prepares_the_will faith goodWork acts willing prepared believes works voluntary gift
  have notGiver : ¬ performs giver faith := fun hf => distinct (personal giver hf)
  exact ⟨⟨subject,notGiver⟩,shared.1,shared.2.1,fun all => notGiver (all faith shared.1.2)⟩

/-- I.41. Two appeals to God’s foreknowledge in Ephesians. SCTA pll1d41c2-d1e3578. -/
theorem foreseeing_the_faith_one_will_give_differs_from_choosing_on_account_of_faith_supplied_independently {Ground : Type}
    (faith choice holiness : Ground)
    (before : Ground → Ground → Prop)
    (foreseen : Ground → Prop)
    (given : before choice faith)
    (growth : before faith holiness)
    (foresight : foreseen faith ∧ foreseen holiness)
    (trans : ∀ x y z, before x y → before y z → before x z)
    (strict : ∀ x, ¬ before x x) :
    (foreseen faith ∧ ¬ before faith choice) ∧ (foreseen holiness ∧ before choice holiness ∧ ¬ before holiness choice) ∧ ¬ (∀ x, foreseen x → before x choice) := by
  have first := received_faith_cannot_be_anterior_merit_of_election faith choice before given trans strict
  have following := trans choice faith holiness given growth
  have second : ¬ before holiness choice := fun rev => strict choice (trans choice holiness choice following rev)
  exact ⟨⟨foresight.1,first⟩,⟨foresight.2,following,second⟩,fun all => first (all faith foresight.1)⟩

/-- I.41. Could different bodies repay earlier conduct in heaven?. SCTA pll1d41c2-d1e3679. -/
theorem the_twins_without_earlier_deeds_cannot_receive_their_bodies_as_prisons_deserved_through_personal_prenatal_faults {Person Act : Type}
    (jacob esau : Person)
    (did earns : Person → Act → Prop)
    (assignedAsPrison : Person → Prop)
    (elder : ∀ x, ¬ did esau x)
    (younger : ∀ x, ¬ did jacob x)
    (ground : ∀ p x, earns p x → did p x)
    (hypothesis : ∀ p, assignedAsPrison p → (∃ x, earns p x)) :
    ¬ assignedAsPrison jacob ∧ ¬ assignedAsPrison esau ∧ ¬ (∀ p, assignedAsPrison p) := by
  have no := absence_of_prior_deeds_excludes_a_prenatal_merit_of_choice jacob esau did earns younger elder ground
  have j : ¬ assignedAsPrison jacob := fun pr => (hypothesis jacob pr).elim (fun x hx => no.1 x hx)
  have s : ¬ assignedAsPrison esau := fun pr => (hypothesis esau pr).elim (fun x hx => no.2 x hx)
  exact ⟨j,s,fun all => j (all jacob)⟩

/-- I.41. Paul’s faith and his commission to give counsel. SCTA pll1d41c2-d1e3705. -/
theorem the_grant_that_makes_paul_a_believer_and_the_mercy_shown_to_him_as_an_apostle_are_distinguished_by_their_conditions {Occasion : Type}
    (initial ministry : Occasion)
    (mercy alreadyBelieves entrusted competent : Occasion → Prop)
    (first : mercy initial ∧ ¬ alreadyBelieves initial)
    (later : mercy ministry ∧ alreadyBelieves ministry)
    (office : entrusted ministry)
    (fidelity : ∀ t, alreadyBelieves t → entrusted t → competent t) :
    (mercy initial ∧ ¬ alreadyBelieves initial) ∧ (entrusted ministry ∧ competent ministry) ∧ initial ≠ ministry ∧ ¬ (∀ t, mercy t → alreadyBelieves t) := by
  have sequence := mercy_responding_to_a_penitents_will_is_compatible_with_a_prior_call_preparing_that_very_will initial ministry mercy alreadyBelieves first later
  exact ⟨first,⟨office,fidelity ministry later.2 office⟩,sequence.2.2.1,sequence.2.2.2⟩

/-- I.41. Why the answer about election cannot simply be reversed. SCTA pll1d41c2-d1e3732. -/
theorem the_preparation_of_the_good_act_and_the_absence_of_positive_compulsion_in_the_bad_act_defeat_the_proposed_causal_symmetry {Person : Type}
    (recipient sinner : Person)
    (chosen madeFaithful withheld hardened impelled culpable : Person → Prop)
    (election : chosen recipient)
    (efficacy : ∀ p, chosen p → madeFaithful p)
    (omission : withheld sinner)
    (reading : ∀ p, withheld p → hardened p)
    (free : ¬ impelled sinner)
    (fault : culpable sinner) :
    (chosen recipient ∧ madeFaithful recipient) ∧ (hardened sinner ∧ culpable sinner ∧ ¬ impelled sinner) ∧ ¬ ((∀ p, chosen p → madeFaithful p) ∧ (∀ p, hardened p → impelled p)) := by
  have other := foreseen_evil_and_uncompelled_hardening_limit_the_analogy_with_mercy sinner withheld hardened impelled culpable omission reading free fault
  exact ⟨⟨election,efficacy recipient election⟩,⟨other.1.1,other.1.2,free⟩,fun symm => other.2 symm.2⟩

/-- I.41. Holding the event fixed in the two questions about permanence. SCTA pll1d41c3-d1e3510. -/
theorem permanence_of_the_known_event_does_not_give_permanence_of_the_name_for_advance_knowledge_of_it {Stage : Type}
    (before now after : Stage)
    (known future ahead : Stage → Prop)
    (first : known before)
    (permanence : ∀ s t, known s → known t)
    (definitionRule : ∀ t, ahead t ↔ known t ∧ future t)
    (pending : future before)
    (here : ¬ future now)
    (past : ¬ future after) :
    (∀ s t, known s ↔ known t) ∧ (ahead before ∧ known now ∧ ¬ ahead now) ∧ ¬ (∀ s t, ahead s → ahead t) := by
  have stays : ∀ t, known t := fun t => permanence before t first
  have phases := the_loss_of_the_name_foreknown_begins_at_the_event_without_any_interruption_in_knowledge before now after known future ahead stays definitionRule pending here past
  exact ⟨(fun s t => ⟨permanence s t,permanence t s⟩),⟨phases.1.1,phases.2.1.1,phases.2.1.2⟩,fun all => phases.2.1.2 (all before now phases.1.1)⟩

/-- I.41. Two Augustinian witnesses at the opening of the distinction. SCTA pll1d41c1-d1e3501. -/
theorem the_common_mass_in_augustines_response_to_julian_does_not_assign_the_twins_an_equal_personal_title_to_mercy {Person : Type}
    (esau jacob : Person)
    (common withheld hardened impelled deservesJudgment deservesMercy owed freeGift : Person → Prop)
    (shared : common esau ∧ common jacob)
    (withholding : withheld esau)
    (privation : ∀ p, withheld p → hardened p)
    (unforced : ¬ impelled esau)
    (dues : deservesJudgment esau)
    (release : freeGift jacob)
    (gift : ∀ p, freeGift p → ¬ owed p)
    (claim : ∀ p, deservesMercy p → owed p)
    (relief : ∀ p, freeGift p → ¬ hardened p) :
    (common esau ∧ hardened esau ∧ deservesJudgment esau) ∧ (common jacob ∧ ¬ hardened jacob ∧ ¬ deservesMercy jacob) ∧ ¬ (∀ p, common p → hardened p) := by
  have cases := the_desert_of_withholding_mercy_does_not_imply_a_parallel_antecedent_desert_in_the_recipient_of_mercy esau jacob withheld hardened impelled deservesJudgment deservesMercy owed freeGift withholding privation unforced dues release gift claim
  have spared := relief jacob release
  exact ⟨⟨shared.1,cases.1.1,dues⟩,⟨shared.2,spared,cases.2.1.2⟩,fun general => spared (general jacob shared.2)⟩

end Lombard
