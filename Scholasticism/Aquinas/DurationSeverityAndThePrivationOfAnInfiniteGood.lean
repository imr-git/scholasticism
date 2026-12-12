import Scholasticism.Aquinas.DurationOfTheActAndThePrincipleOfRepair

namespace Aquinas.DurationSeverityAndThePrivationOfAnInfiniteGood

/-- I-II.87.4, arg. 1. Jeremiah 10:24 asks for correction in judgment and fears being brought to nothing. The objection treats the feared effect literally and analogizes its measure to creation from nothing. -/
theorem jeremiahs_petition_yields_the_annihilation_objection_only_under_a_literal_reading_of_reduction_to_nothing
    {E : Type}
    (feared : E)
    (calledNothing annihilates infinite : E → Prop)
    (phrase : calledNothing feared)
    (literal : ∀ e, calledNothing e → annihilates e)
    (measure : ∀ e, annihilates e → infinite e) :
    infinite feared := measure _ (literal _ phrase)

/-- I-II.87.4, ad 1. The reply reads privation of spiritual goods in light of 1 Corinthians 13:2. Annihilation would remove the recipient presupposed in a continuing judgment. -/
theorem pauls_claim_to_be_nothing_without_charity_is_compatible_with_a_subject_who_still_exists_and_can_receive_judgment
    {P : Type}
    (speaker : P)
    (existsNow charity nothingSpiritually annihilated : P → Prop)
    (speakerExists : existsNow speaker)
    (lacking : ¬ charity speaker)
    (paul : ∀ p, ¬ charity p → nothingSpiritually p)
    (destroyed : ∀ p, annihilated p → ¬ existsNow p) :
    (nothingSpiritually speaker ∧ ¬ annihilated speaker) ∧ ¬ (∀ p, nothingSpiritually p → annihilated p) := by
  have s := paul _ lacking
  have alive := fun (h : annihilated speaker) => destroyed _ h speakerExists
  exact ⟨⟨s,alive⟩,fun all => alive (all _ s)⟩

/-- I-II.87.4, arg. 2. Deuteronomy 25:2 speaks of a penalty measured to the offense. The objection grades the offense by the dignity of its object and then transfers that grade to the penalty. -/
theorem using_the_rank_of_the_one_offended_to_measure_the_whole_penalty_needs_a_rule_transferring_it_to_every_aspect
    {A : Type}
    (fault : A)
    (againstInfinite gradedInfinite unboundedPain : A → Prop)
    (object : againstInfinite fault)
    (dignity : ∀ a, againstInfinite a → gradedInfinite a)
    (transfer : ∀ a, gradedInfinite a → unboundedPain a) :
    unboundedPain fault := transfer _ (dignity _ object)

/-- I-II.87.4, ad 2. The reply limits the argument from the greatness of the offended one to aversion. The finite act of choosing a changeable good stands under a different description. -/
theorem the_dignity_of_the_good_from_which_one_turns_determines_the_loss_without_measuring_the_created_movement_by_the_same_standard
    {A : Type}
    (fault : A)
    (infiniteObject finiteChoice unboundedChoice : A → Prop)
    (object : infiniteObject fault)
    (creature : finiteChoice fault)
    (exclusion : ∀ a, finiteChoice a → ¬ unboundedChoice a) :
    (infiniteObject fault ∧ ¬ unboundedChoice fault) ∧ ¬ (∀ a, infiniteObject a → unboundedChoice a) := by
  have n := exclusion _ creature
  exact ⟨⟨object,n⟩,fun all => n (all _ object)⟩

/-- I-II.87.4, arg. 3. A constant value over an unbounded time domain supplies a counterexample to inferring infinite magnitude from unbounded duration. -/
theorem a_burden_of_constant_size_one_can_be_present_at_every_numbered_instant_without_increasing_in_size
    (t : Nat) :
    (∀ n : Nat, (fun _ : Nat => 1) n = 1) ∧ (∃ later : Nat, t < later ∧ (fun _ : Nat => 1) later = 1) := ⟨fun _ => rfl,⟨t+1,Nat.lt_succ_self t,rfl⟩⟩

/-- I-II.87.4, ad 3. The duration is measured from the abiding privation produced by the act. Apply the preceding demonstration of the journey that has stopped and then attach liability to the privation. -/
theorem an_act_can_cease_while_the_stain_and_its_corresponding_liability_persist_at_the_later_time
    {T : Type}
    (departure rest : T)
    (moved separated stain liable : T → Prop)
    (start : moved departure)
    (attained : ∀ t, moved t → separated rest)
    (stopped : ¬ moved rest)
    (loss : ∀ t, separated t → stain t)
    (debt : ∀ t, stain t → liable t) :
    (stain rest ∧ liable rest ∧ ¬ moved rest) ∧ ¬ (∀ t, liable t → moved t) := by
  have s := Aquinas.TheObstacleTheDepartureAndTheReturn.a_journey_that_has_ended_can_have_produced_the_distance_that_still_explains_the_absence_of_light departure rest moved separated stain start attained stopped loss
  have h := debt _ s.1.2.1
  exact ⟨⟨s.1.2.1,h,s.1.2.2⟩,fun all => stopped (all _ h)⟩

/-- I-II.87.4, s. c.. The counterauthority is a reductio. The proposed undifferentiated infinite measure would assign the same degree to two offenses already distinguished in gravity. -/
theorem giving_every_mortal_fault_an_identical_unbounded_degree_of_pain_conflicts_with_unequal_degrees_of_punishment
    {A D : Type}
    (first second : A)
    (degree : A → D)
    (maximum : D)
    (grave : A → Prop)
    (both : grave first ∧ grave second)
    (gradation : degree first ≠ degree second) :
    ¬ (∀ a, grave a → degree a = maximum) := fun all => gradation ((all _ both.1).trans (all _ both.2).symm)

/-- I-II.87.4, co.. The lost object is the infinite good. The inordinate motion and the changeable good sought are finite. The qualification belongs to the aspect by which the penalty is measured. -/
theorem a_loss_measured_by_the_good_forgone_and_a_positive_penalty_measured_by_the_finite_choice_can_coexist
    {A : Type}
    (act : A)
    (turnsFromGod seeksFinite losesInfinite finitePositive unboundedPositive : A → Prop)
    (aspects : turnsFromGod act ∧ seeksFinite act)
    (lossRule : ∀ a, turnsFromGod a → losesInfinite a)
    (measure : ∀ a, seeksFinite a → finitePositive a)
    (finiteRule : ∀ a, finitePositive a → ¬ unboundedPositive a) :
    (losesInfinite act ∧ finitePositive act) ∧ ¬ (∀ a, losesInfinite a → unboundedPositive a) := by
  have x := Aquinas.MoralPenalDebt.loss_and_positive_penalty_follow_different_aspects turnsFromGod seeksFinite losesInfinite finitePositive act aspects lossRule measure
  exact ⟨x,fun all => finiteRule _ x.2 (all _ x.1)⟩

end Aquinas.DurationSeverityAndThePrivationOfAnInfiniteGood
