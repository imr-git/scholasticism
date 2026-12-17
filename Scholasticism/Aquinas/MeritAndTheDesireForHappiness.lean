import Scholasticism.Aquinas.NaturalPowerAndReceivedGlory
import Scholasticism.Aquinas.TertiaRedemption
import Scholasticism.Aquinas.MoralMerit

namespace Aquinas.MeritAndTheDesireForHappiness

/-- I-II.5.7 arg. 1, co., ad 1. The possibility of giving disposition
    and end together does not determine which order has been appointed. -/
theorem simultaneous_divine_action_can_be_possible_while_the_appointed_order_has_preparation :
    ∃ (possible appointed : Bool → Prop) (dispositionAt endAt : Bool → Nat),
      (∀ w, appointed w → possible w) ∧
      (∃ w, possible w ∧ dispositionAt w = endAt w) ∧
      (∃ w, appointed w) ∧ (∀ w, appointed w → dispositionAt w < endAt w) := by
  refine ⟨fun _ => True, fun w => w = true, fun _ => 0, fun w => if w then 1 else 0, ?_⟩
  exact ⟨fun _ _ => trivial, ⟨false, trivial, rfl⟩, ⟨true, rfl⟩,
    fun w h => by cases h; decide⟩

/-- I-II.5.7 co. In the order Aquinas ascribes to divine wisdom,
    immediate natural possession, a single meritorious act and a series
    of such acts distinguish God, angel and the ordinary human case. -/
theorem the_assigned_counts_of_preceding_acts_distinguish_three_modes_of_attainment
    {P : Type} (god angel human : P) (natural attains : P → Prop) (count : P → Nat)
    (zero : count god = 0) (one : count angel = 1) (many : 1 < count human)
    (reaches : attains human) (created : ¬ natural human)
    (wisdom : ∀ p, attains p → ¬ (0 < count p) → natural p) :
    count god < count angel ∧ count angel < count human ∧ 0 < count human := by
  have prior := Aquinas.MoralAcquisition.preceding_action_in_the_ordained_order
    (fun x => x = human) natural attains (fun x => 0 < count x) human wisdom
    (fun x h => h ▸ created) rfl reaches
  exact ⟨by rw [zero, one]; decide, one ▸ many, prior⟩

/-- I-II.5.7 arg. 2 and ad 2. The first of a lineage can be constituted
    before any activity of its own. Hebrews 2 supplies the corresponding
    headship of Christ, blessed from the beginning of his human life. -/
theorem a_source_can_possess_from_its_beginning_the_good_it_will_communicate
    {P : Type} (head member : P) (starts : P → Nat) (blessed meritsEarlier : P → Nat → Prop)
    (leads : P → P → Prop) (fromConception : blessed head (starts head))
    (firstGift : ¬ meritsEarlier head (starts head)) (hebrews : leads head member) :
    (∃ x, blessed x (starts x) ∧ ¬ meritsEarlier x (starts x) ∧ leads x member) ∧
      ¬ (∀ x, blessed x (starts x) → meritsEarlier x (starts x)) :=
  ⟨⟨head, fromConception, firstGift, hebrews⟩, fun all => firstGift (all head fromConception)⟩

/-- I-II.5.7 ad 2. Baptism and the merit of Christ are the explicit
    grounds. A child's receiving the benefit requires no act of personal merit. -/
theorem baptismal_membership_allows_the_heads_merit_to_benefit_a_child_without_personal_merit
    {P : Type} (christ child : P) (baptized graced personal aided : P → Prop)
    (headOf meritsFor : P → P → Prop) (baptism : baptized child)
    (membership : ∀ x, baptized x → headOf christ x) (charity : graced christ)
    (extensionRule : ∀ x y, headOf x y → graced x → meritsFor x y)
    (benefit : ∀ x, meritsFor christ x → aided x) (infant : ¬ personal child) :
    meritsFor christ child ∧ aided child ∧ ¬ (∀ x, aided x → personal x) := by
  have merit := Aquinas.Tertia.the_heads_work_can_merit_for_those_united_to_the_head
    P christ child headOf graced meritsFor (membership child baptism) charity extensionRule
  exact ⟨merit, benefit child merit, fun rule => infant (rule child (benefit child merit))⟩

/-- I-II.5.7 arg. 3 and ad 3. Initial justifying grace gives blessedness
    in hope. As the beginning, it cannot reward a preceding graced work. -/
theorem justification_can_begin_the_journey_in_hope_without_being_won_by_prior_merit
    {G : Type} (g : G) (first earned priorGrace givesHope : G → Prop)
    (gift : first g) (priority : ∀ x, first x → ¬ priorGrace x)
    (merit : ∀ x, earned x → priorGrace x) (beginning : ∀ x, first x → givesHope x) :
    givesHope g ∧ ¬ earned g ∧ ¬ (∀ x, givesHope x → earned x) := by
  have unearned := Aquinas.MoralMerit.first_grace_cannot_be_the_reward_of_an_earlier_graced_work
    first earned priorGrace g gift priority merit
  exact ⟨beginning g gift, unearned, fun all => unearned (all g (beginning g gift))⟩

/-- I-II.5.7 s.c. John 13:17 connects doing what Jesus teaches with
    promised blessedness. A sufficient conditional by itself has no converse. -/
theorem the_promise_to_those_who_know_and_do_does_not_make_personal_action_universal :
    ∃ (knows does blessed : Bool → Prop), (∀ x, knows x → does x → blessed x) ∧
      (∃ x, knows x ∧ does x ∧ blessed x) ∧ (∃ y, blessed y ∧ ¬ does y) := by
  exact ⟨fun _ => True, fun x => x = true, fun _ => True, fun _ _ _ => trivial,
    ⟨true, trivial, rfl, trivial⟩, ⟨false, trivial, by decide⟩⟩

/-- I-II.5.8 arg. 1, co., ad 1. The very person unable to identify
    the object can want complete satisfaction under a common description. -/
theorem one_can_seek_complete_fulfilment_while_failing_to_identify_its_object {P : Type}
    (fullness happiness recognizes seeksObject : P → Prop) (appetite : ∀ p, fullness p)
    (common : ∀ p, fullness p → happiness p) (known : ∀ p, seeksObject p → recognizes p)
    (confused : ∃ p, ¬ recognizes p) :
    (∀ p, happiness p) ∧ ∃ p, happiness p ∧ ¬ seeksObject p := by
  obtain ⟨all, witness⟩ := Aquinas.MoralAcquisition.desire_under_two_descriptions
    fullness happiness recognizes seeksObject appetite common known confused
  obtain ⟨p, h⟩ := witness
  exact ⟨all, p, all p, h⟩

/-- I-II.5.8 arg. 2 and ad 2. Two descriptions can refer to one end
    even when desire follows a person's different apprehensions of them. -/
theorem identity_of_the_referent_does_not_make_desire_interchangeable_under_descriptions :
    ∃ (referent : Bool → Unit) (regardedPossible sought : Bool → Prop),
      referent false = referent true ∧ (∀ d, sought d → regardedPossible d) ∧
      sought false ∧ ¬ regardedPossible true ∧ ¬ sought true := by
  exact ⟨fun _ => (), fun d => d = false, fun d => d = false,
    rfl, fun _ h => h, rfl, by decide, by decide⟩

/-- I-II.5.8 s.c. Augustine's imagined theatrical address distinguishes
    the desire each knows in himself from the mime's market generalization. -/
theorem a_common_desire_for_happiness_can_survive_a_counterexample_to_the_mimes_market_claim
    {P : Type} (seeksHappy rejectsMisery seeksBargain : P → Prop)
    (recognition : ∀ p, seeksHappy p ∧ rejectsMisery p) (counter : ∃ p, ¬ seeksBargain p) :
    (∀ p, seeksHappy p) ∧ (∃ p, rejectsMisery p ∧ ¬ seeksBargain p) ∧ ¬ (∀ p, seeksBargain p) := by
  obtain ⟨p, no⟩ := counter
  exact ⟨fun x => (recognition x).1, ⟨p, (recognition p).2, no⟩, fun all => no (all p)⟩

/-- I-II.5.8 arg. 3 and ad 3. The attainment of an ill-chosen wish
    can itself obstruct a naturally desired good and preclude full satisfaction. -/
theorem fulfilment_of_an_endorsed_harmful_wish_can_obstruct_natural_fulfilment
    {P G : Type} (p : P) (illGood requiredGood : G) (endorses obtains naturallyWants : P → G → Prop)
    (blessed : P → Prop) (chooses : endorses p illGood) (receipt : obtains p illGood)
    (need : naturallyWants p requiredGood) (obstruction : obtains p illGood → ¬ obtains p requiredGood)
    (satiety : ∀ x g, blessed x → naturallyWants x g → obtains x g) :
    endorses p illGood ∧ obtains p illGood ∧ ¬ obtains p requiredGood ∧ ¬ blessed p :=
  ⟨chooses, receipt, obstruction receipt, fun h => obstruction receipt (satiety p requiredGood h need)⟩

/-- I-II.5.8 ad 3. Read Augustine's formula first of natural desire.
    The sufficiency direction needs Aquinas's premise that any state
    short of the perfect good leaves some natural desire unsatisfied. -/
theorem possession_of_every_naturally_desired_good_is_sufficient_under_the_perfect_good_premise
    {P G : Type} (p : P) (naturallyWants hasGood : P → G → Prop) (possessesEnd blessed : P → Prop)
    (lack : ∀ x, ¬ possessesEnd x → ∃ g, naturallyWants x g ∧ ¬ hasGood x g)
    (endIsEnough : ∀ x, possessesEnd x → blessed x)
    (fulfils : ∀ x g, blessed x → naturallyWants x g → hasGood x g) :
    blessed p ↔ ∀ g, naturallyWants p g → hasGood p g := by
  refine ⟨fun h g wish => fulfils p g h wish, fun all => endIsEnough p ?_⟩
  apply Classical.byContradiction
  intro without
  obtain ⟨g, wish, absent⟩ := lack p without
  exact absent (all g wish)

end Aquinas.MeritAndTheDesireForHappiness
