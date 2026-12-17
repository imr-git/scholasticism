import Scholasticism.Aquinas.MoralVirtueComparisons
import Scholasticism.Aquinas.LiberalityAndUse

namespace Aquinas.TheJustGiftAndThePerfectWorkOfPatience

/-- I-II.66.4 s.c., co. Justice orders a rational subject's acts toward another.
Within virtues of passion, mortal danger concerns the life on which other goods
depend. Both grounds are needed for the full order claimed here. -/
theorem rational_subject_social_object_and_the_stakes_of_life_order_three_virtues
    {V : Type} (inWill another passions mortal : V → Prop) (higher : V → V → Prop)
    (justice courage temperance : V) (will : inWill justice) (due : another justice)
    (risk : mortal courage) (both : passions courage ∧ passions temperance)
    (lesser : ¬ mortal temperance)
    (social : ∀ v w, inWill v → another v → passions w → higher v w)
    (life : ∀ v w, mortal v → passions w → ¬ mortal w → higher v w) :
    (higher justice courage ∧ higher courage temperance) ∧ higher justice temperance := by
  have first := MoralVirtueComparisons.justice_precedes_temperance_in_the_comparison_of_moral_virtues
    inWill another passions higher justice courage will due both.1 social
  exact ⟨⟨first,life _ _ risk both.2 lesser⟩,social _ _ will due both.2⟩

/-- I-II.66.4 arg. 1 and ad 1. Repayment discharges another's claim; a
free gift presupposes title to what is transferred. Repayment without an
additional gift witnesses the difference in scope of the two acts. -/
theorem giving_freely_depends_on_title_and_justice_can_be_done_without_a_gift
    {A : Type} (freeGift holdsTitle respectsTitle discharges just : A → Prop)
    (payment : A) (paid : discharges payment) (noGift : ¬ freeGift payment)
    (own : ∀ a, freeGift a → holdsTitle a) (recognizes : ∀ a, holdsTitle a → respectsTitle a)
    (debt : ∀ a, discharges a → just a) :
    (∀ a, freeGift a → respectsTitle a) ∧ (∃ a, just a ∧ ¬ freeGift a) :=
  ⟨fun a h => recognizes a (own a h),⟨payment,debt payment paid,noGift⟩⟩

/-- I-II.66.4 arg. 2 and ad 2. The exclusion of a root of disorders
explains a specific perfection of patience when suffering wrong. The causal
premises concern those reactions insofar as they spring from this sorrow. -/
theorem removing_disordered_sorrow_excludes_the_three_reactions_that_depend_on_it
    {A : Type} (patient sorrow unjustRevenge hatred anger : A → Prop)
    (uproot : ∀ a, patient a → ¬ sorrow a)
    (revengeRoot : ∀ a, unjustRevenge a → sorrow a)
    (hatredRoot : ∀ a, hatred a → sorrow a)
    (angerRoot : ∀ a, anger a → sorrow a) (a : A) (endures : patient a) :
    ¬ sorrow a ∧ ¬ unjustRevenge a ∧ ¬ hatred a ∧ ¬ anger a := by
  have free := uproot a endures
  exact ⟨free,fun x => free (revengeRoot a x),fun x => free (hatredRoot a x),
    fun x => free (angerRoot a x)⟩

/-- I-II.66.4 ad 2. One can endure without disturbance while lacking the
further readiness to enter a danger when duty requires it. The two
capacities give a constructive counterexample to the converse. -/
theorem peaceful_endurance_is_necessary_for_courage_but_does_not_suffice :
    ∃ (endures facesDueDanger : Bool → Prop),
      (∀ p, (endures p ∧ facesDueDanger p) → endures p) ∧
      (∃ p, endures p ∧ ¬ facesDueDanger p) ∧ (∃ p, endures p ∧ facesDueDanger p) :=
  ⟨fun _ => True,fun p => p = true,fun _ h => h.1,
    ⟨false,True.intro,Bool.noConfusion⟩,⟨true,True.intro,rfl⟩⟩

/-- I-II.66.4 arg. 3, co., ad 3. Adding magnitude to the exercise of an
already present virtue is compatible with the priority of that virtue as a
prerequisite. A strict enhancement by itself cannot reverse dependence. -/
theorem magnanimity_can_heighten_justice_while_presupposing_its_presence
    {P : Type} (just great : P → Prop) (ordinary enhanced : P → Nat)
    (prior : ∀ p, great p → just p) (magnifies : ∀ p, great p → ordinary p < enhanced p)
    (bearer other : P) (hasGreatness : great bearer) (justAlone : just other)
    (without : ¬ great other) :
    (just bearer ∧ ordinary bearer < enhanced bearer) ∧ ¬ (∀ p, just p → great p) :=
  ⟨⟨prior bearer hasGreatness,magnifies bearer hasGreatness⟩,fun h => without (h other justAlone)⟩

/-- I-II.66.4 co. Aristotle's civic comparison takes account of the
contexts in which a virtue benefits others. It gives a broader range for
justice given the example of public service in war and in peace. -/
theorem public_benefit_in_peace_adds_a_context_to_the_comparison_in_war
    {C : Type} (justService braveService : C → Prop) (war peace : C)
    (military : braveService war) (warJustice : justService war) (civil : justService peace)
    (distinctUse : ¬ braveService peace) :
    (∃ c, justService c ∧ braveService c) ∧ (∃ c, justService c ∧ ¬ braveService c) :=
  ⟨⟨war,warJustice,military⟩,⟨peace,civil,distinctUse⟩⟩

/-- I-II.66.4 ad 1. The addition made by a gift goes beyond what is
already due. This fact is consistent with a creditor having a claim even
in a transaction that leaves no occasion for an additional gift. -/
theorem a_gift_can_add_to_the_just_payment_that_can_already_stand_on_its_own
    {A : Type} (owned owed repayment extraGift : A → Prop) (gift payment : A)
    (own : owned gift) (gratuitous : ¬ owed gift) (paid : repayment payment)
    (debt : ∀ a, repayment a → owed a) (free : ∀ a, extraGift a → ¬ owed a) :
    (∃ a, owned a ∧ ¬ repayment a) ∧ (∃ a, repayment a ∧ ¬ extraGift a) := by
  have beyond := LiberalityAndUse.a_free_gift_of_ones_own_differs_from_returning_the_recipients_due
    owned owed repayment gift own gratuitous debt
  exact ⟨beyond,⟨payment,paid,fun h => free payment h (debt payment paid)⟩⟩

end Aquinas.TheJustGiftAndThePerfectWorkOfPatience
