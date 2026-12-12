import Scholasticism.Aquinas.CharityAndBeneficence

namespace Aquinas.CharityAndAlms

/-- II-II.32.1, co.. A gift given to relieve need has mercy as its proximate motive, and charity can move that mercy. -/
theorem mercy_mediates_the_reference_of_almsgiving_to_charity
    {A V : Type}
    (movedBy : A → V → Prop)
    (springsFrom : V → V → Prop)
    (give : A)
    (mercy charity : V)
    (relief : movedBy give mercy)
    (source : springsFrom mercy charity)
    (mediation : ∀ a v w, movedBy a v → springsFrom v w → movedBy a w) :
    movedBy give charity := mediation give mercy charity relief source

/-- II-II.32.2, co.. Classifying works of mercy by relief supplied distinguishes feeding the hungry from teaching the ignorant. -/
theorem different_remedies_are_distinguished_by_the_needs_they_answer
    {W N : Type}
    (principalNeed : W → N)
    (food instruction : W)
    (hunger ignorance : N)
    (body : principalNeed food = hunger)
    (soul : principalNeed instruction = ignorance)
    (difference : hunger ≠ ignorance) :
    food ≠ instruction := fun h => difference (body.symm.trans ((congrArg principalNeed h).trans soul))

/-- II-II.32.3, co.. Offering food to someone dying of hunger can take priority over teaching, even under a general ranking of spiritual goods above bodily goods. -/
theorem immediate_need_can_reverse_the_order_of_two_gifts
    {G : Type}
    (higherInKind neededFirst : G → G → Prop)
    (instruction food : G)
    (rank : higherInKind instruction food)
    (emergency : neededFirst food instruction)
    (priority : ∀ x y, neededFirst x y → ¬ neededFirst y x) :
    ¬ (∀ x y, higherInKind x y → neededFirst x y) := fun h => priority food instruction emergency (h instruction food rank)

/-- II-II.32.4, co.. Aquinas gives the recipient’s prayer for a benefactor as a mediated spiritual fruit of bodily relief. -/
theorem a_bodily_gift_can_have_a_spiritual_effect_through_the_recipient
    {P A : Type}
    (receivesBodilyAid praysForBenefactor : P → A → Prop)
    (gift : A)
    (recipient : P)
    (relief : receivesBodilyAid recipient gift)
    (response : ∀ p, receivesBodilyAid p gift → praysForBenefactor p gift) :
    ∃ p, receivesBodilyAid p gift ∧ praysForBenefactor p gift := ⟨recipient, relief, response recipient relief⟩

/-- II-II.32.5, co.. The selected case combines available surplus, a neighbor’s extreme need, and the absence of another source of timely relief. -/
theorem an_unmet_extreme_need_can_make_assistance_obligatory
    {P G : Type}
    (urgent lacksOtherAid : P → Prop)
    (surplus : G → Prop)
    (dutyToGive : G → P → Prop)
    (person : P)
    (goods : G)
    (need : urgent person)
    (noOther : lacksOtherAid person)
    (means : surplus goods)
    (command : ∀ g p, surplus g → urgent p → lacksOtherAid p → dutyToGive g p) :
    ∃ g, surplus g ∧ dutyToGive g person := ⟨goods, means, command goods person means need noOther⟩

/-- II-II.32.6, co.. A thing necessary to sustain those entrusted to one cannot be treated as ordinary superfluity for discretionary giving. -/
theorem what_is_due_for_dependents_limits_discretionary_distribution
    {G : Type}
    (neededForDependents disposable ordinaryDiscretionaryAlms : G → Prop)
    (goods : G)
    (support : neededForDependents goods)
    (duty : ∀ g, neededForDependents g → ¬ disposable g)
    (discretion : ∀ g, ordinaryDiscretionaryAlms g → disposable g) :
    ¬ ordinaryDiscretionaryAlms goods := fun h => duty goods support (discretion goods h)

/-- II-II.32.7, co.. Where the thing belongs to another identifiable person, the possessor lacks the title to dispose of it as a gift. -/
theorem a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms
    {G : Type}
    (owedInRestitution disposableAsOwn ownAlms : G → Prop)
    (goods : G)
    (restitution : owedInRestitution goods)
    (title : ∀ g, owedInRestitution g → ¬ disposableAsOwn g)
    (giving : ∀ g, ownAlms g → disposableAsOwn g) :
    ¬ ownAlms goods := fun h => title goods restitution (giving goods h)

/-- II-II.32.8, co.. A person acting under another’s authority can still give from goods whose disposal belongs to that person. -/
theorem authority_over_some_goods_need_not_extend_to_every_good
    {G : Type}
    (entrusted freelyDisposable mayGive : G → Prop)
    (managed personal : G)
    (stewardship : entrusted managed)
    (personalGoods : freelyDisposable personal)
    (title : ∀ g, freelyDisposable g → mayGive g)
    (bounds : ∀ g, entrusted g → ¬ freelyDisposable g) :
    managed ≠ personal ∧ mayGive personal := ⟨fun h => bounds managed stewardship (h.symm ▸ personalGoods), title personal personalGoods⟩

/-- II-II.32.9, co.. The earlier beneficence result applies to the article’s comparison between proximity and a stranger’s greater need. -/
theorem priority_in_alms_is_not_exhausted_by_kinship
    {P : Type}
    (closer helpedFirst : P → P → Prop)
    (relative stranger : P)
    (kinship : closer relative stranger)
    (urgency : helpedFirst stranger relative)
    (asymmetric : ∀ x y, helpedFirst x y → ¬ helpedFirst y x) :
    ¬ (∀ x y, closer x y → helpedFirst x y) := CharityAndBeneficence.extreme_need_can_override_the_usual_priority_of_kinship closer helpedFirst relative stranger kinship urgency asymmetric


/-- Two households receiving portions of a fixed gift. -/
structure Distribution where
  first : Nat
  second : Nat

def Total (d : Distribution) : Nat := d.first + d.second

def MeetsBoth (needA needB : Nat) (d : Distribution) : Prop :=
  needA ≤ d.first ∧ needB ≤ d.second

/-- II-II.32.10, co. A two-recipient model exhibits how redistributing a superfluous portion can meet a second need while preserving the amount given and the first recipient’s sufficiency. -/
theorem sharing_after_sufficiency_can_relieve_a_second_need
    (needA needB : Nat) (secondNeed : 0 < needB) :
    let concentrated : Distribution := ⟨needA + needB, 0⟩
    let shared : Distribution := ⟨needA, needB⟩
    Total shared = Total concentrated ∧
      MeetsBoth needA needB shared ∧ ¬ MeetsBoth needA needB concentrated := by
  dsimp [Total, MeetsBoth]
  omega

end Aquinas.CharityAndAlms
