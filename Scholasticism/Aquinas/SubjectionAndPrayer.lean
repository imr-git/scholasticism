import Scholasticism.Aquinas.ConcretePredication
import Scholasticism.Aquinas.PassionsInChrist

namespace Aquinas.SubjectionAndPrayer

/-- III.20.1. Created goodness is participated, events of a created nature
    fall under providence, and a free act can fulfil a divine command. These
    are distinct grounds for the three senses of human subjection. -/
theorem participated_goodness_providence_and_obedience {N A : Type}
    (human : N) (obedience : A) (created participates governed : N → Prop)
    (actOf : A → N → Prop) (free conforms : A → Prop) (obeys : N → Prop)
    (nature : created human) (share : ∀ n, created n → participates n)
    (providence : ∀ n, created n → governed n) (hisAct : actOf obedience human)
    (willing : free obedience) (command : conforms obedience)
    (service : ∀ a n, actOf a n → free a → conforms a → obeys n) :
    participates human ∧ governed human ∧ obeys human :=
  ⟨share _ nature, providence _ nature, service _ _ hisAct willing command⟩

/-- III.20.1 ad 1 and III.20.2 co. Apply III.16.8 to the ambiguity of
    attributing subjection to the Son without indicating the human nature. -/
theorem qualifying_service_preserves_divine_equality {R : Type}
    (human divine : R) (available serves equal : R → Prop)
    (humanService : serves human) (sharedNature : equal divine)
    (noSubordination : ∀ r, equal r → ¬ serves r) (live : available divine) :
    serves human ∧ ¬ (∀ r, available r → serves r) :=
  Aquinas.ConcretePredication.qualification_removes_a_false_reading
    human divine available serves live humanService (noSubordination divine sharedNature)

/-- III.20.1 ad 3. Reigning now and the complete conformity of the members
    at the end are different conditions. The head's human obedience can persist in both states. -/
theorem final_subjection_of_members_can_follow_the_heads_present_obedience :
    ∃ (obedient rules fulfilled : Bool → Prop),
      (∀ t, obedient t ∧ rules t) ∧ ¬ fulfilled false ∧ fulfilled true :=
  ⟨fun _ => True, fun _ => True, fun later => later = true,
    fun _ => ⟨True.intro,True.intro⟩, Bool.noConfusion, rfl⟩

/-- III.20.2. A relation between a person's human and divine respects can
    be irreflexive on respects while the bearer at its two ends is identical. -/
theorem ordering_two_respects_does_not_require_two_supposits :
    ∃ (bearer : Bool → Unit) (under : Bool → Bool → Prop),
      (∀ r, ¬ under r r) ∧ under false true ∧ bearer false = bearer true :=
  ⟨fun _ => (), fun a b => a = false ∧ b = true,
    fun _ h => Bool.noConfusion (h.1.symm.trans h.2), ⟨rfl,rfl⟩, rfl⟩

/-- III.20.2 s.c. 2–3. Sharing one divine dominion extends the relation to
    the Son under his divine respect; his humanity is the respect from which he serves. -/
theorem one_divine_dominion_is_shared_by_father_and_son {P R : Type}
    (father son : P) (human : R) (dominion : P → R → Prop)
    (common : dominion father = dominion son) (servant : dominion father human) :
    dominion father human ∧ dominion son human :=
  ⟨servant, congrFun common human ▸ servant⟩

/-- III.21.1. A human will can express a petition for an object beyond its
    independent efficacy. The contrast with a will effective of all it wills
    entails that the two wills in the inference are distinct. -/
theorem a_human_petition_can_request_what_divine_power_effects {W G : Type}
    (human divine : W) (good : G) (wants effects asks : W → G → Prop)
    (desired : wants human good) (dependent : ¬ effects human good)
    (divineWill : wants divine good) (efficacy : ∀ g, wants divine g → effects divine g)
    (expression : ∀ w g, wants w g → ¬ effects w g → asks w g) :
    asks human good ∧ effects divine good ∧ human ≠ divine := by
  have accomplished := efficacy good divineWill
  exact ⟨expression _ _ desired dependent, accomplished, fun same => dependent (same ▸ accomplished)⟩

/-- III.21.1 ad 2. An infallibly foreknown occurrence may have petition as its
    ordained means. One actual and one counterfactual case exhibit the dependence. -/
theorem knowing_a_future_effect_is_compatible_with_its_dependence_on_prayer :
    ∃ (prays occurs : Bool → Prop) (knows : Prop → Prop),
      (∀ p, knows p → p) ∧ knows (occurs true) ∧ (∀ w, occurs w ↔ prays w) ∧ ¬ occurs false :=
  ⟨fun w => w = true, fun w => w = true, id, fun _ => id, rfl, fun _ => Iff.rfl, Bool.noConfusion⟩

/-- III.21.1 ad 3. The present exercise of contemplation requires no
    transition from a prior state without union. -/
theorem abiding_contemplation_can_exercise_an_already_possessed_union :
    ∃ (united contemplates : Bool → Prop), (∀ t, united t ∧ contemplates t) ∧
      ¬ Aquinas.ConcretePredication.Begins united :=
  ⟨fun _ => True, fun _ => True, fun _ => ⟨True.intro,True.intro⟩, fun h => h.1 True.intro⟩

/-- III.21.2. Reason can express the desire of sense as its object.
    Prayer as an act orders that object to fulfilment by God. -/
theorem reason_can_plead_for_a_desire_of_sense {F G : Type}
    (sense reason : F) (relief : G) (desires asks : F → G → Prop) (orders : F → Prop)
    (recoil : desires sense relief) (advocate : ∀ g, desires sense g → asks reason g)
    (formalAct : ∀ f g, asks f g → orders f) (sensoryLimit : ¬ orders sense) :
    asks reason relief ∧ ¬ asks sense relief ∧ sense ≠ reason := by
  have request := advocate relief recoil
  have incapable : ¬ asks sense relief := fun h => sensoryLimit (formalAct sense relief h)
  exact ⟨request, incapable, fun h => incapable (h ▸ request)⟩

/-- III.21.3. Apply III.15.10: thanksgiving can concern the good already
    enjoyed; petition can concern the bodily glory still to be received. -/
theorem thanksgiving_and_petition_can_concern_different_goods {G : Type}
    (vision glory : G) (enjoys possesses tends thanks asks : G → Prop)
    (sight : enjoys vision) (attainment : ∀ g, enjoys g → possesses g)
    (way : tends glory) (outstanding : ∀ g, tends g → ¬ possesses g)
    (gratitude : ∀ g, possesses g → thanks g) (petition : ∀ g, tends g → asks g) :
    thanks vision ∧ asks glory ∧ vision ≠ glory := by
  obtain ⟨present, future, distinct⟩ := Aquinas.PassionsInChrist.attained_vision_and_bodily_glory_still_to_come
    vision glory enjoys possesses tends sight attainment way outstanding
  exact ⟨gratitude _ present, petition _ future, distinct⟩

/-- III.21.3 ad 3. A petition for one's own good can include other
    beneficiaries through the end for which the good is sought. -/
theorem asking_for_ones_own_resurrection_can_benefit_another {P G : Type}
    (christ other : P) (resurrection : G) (asks goodFor : P → G → Prop)
    (benefits : G → P → Prop) (forWhom : P → P → Prop)
    (personal : asks christ resurrection) (hisGood : goodFor christ resurrection)
    (justification : benefits resurrection other)
    (endOfPrayer : ∀ p g q, asks p g → benefits g q → forWhom p q) :
    goodFor christ resurrection ∧ forWhom christ other :=
  ⟨hisGood, endOfPrayer _ _ _ personal justification⟩

/-- III.21.4. Fulfilment of every absolute petition uses conformity of the
    deliberate will. A good expressed only as a natural desire can be unfulfilled. -/
theorem absolute_petitions_are_heard_while_a_conditional_desire_can_remain_unfulfilled {G : Type}
    (relief : G) (absolute natural divine fulfilled : G → Prop)
    (conformity : ∀ g, absolute g → divine g) (efficacy : ∀ g, divine g → fulfilled g)
    (recoil : natural relief) (passion : ¬ fulfilled relief) :
    (∀ g, absolute g → fulfilled g) ∧ natural relief ∧ ¬ absolute relief := by
  have heard := fun g h => efficacy g (conformity g h)
  exact ⟨heard, recoil, fun h => passion (heard relief h)⟩

/-- III.21.4 ad 2–3. Aquinas construes the prayer's range by the persons for
    whom eternal life is intended. One person outside that range does not
    furnish a counterexample inside it. -/
theorem an_ungranted_good_outside_the_intended_range_does_not_refute_a_prayer {P : Type}
    (p : P) (intended forWhom receives : P → Prop)
    (scope : ∀ x, forWhom x ↔ intended x) (fulfilment : ∀ x, intended x → receives x)
    (absent : ¬ receives p) :
    ¬ forWhom p ∧ ∀ x, forWhom x → receives x :=
  ⟨fun h => absent (fulfilment p ((scope p).1 h)), fun x h => fulfilment x ((scope x).1 h)⟩


/-- III.20.1 ad 2. The relational predicate belongs to the acting person
    under a nature. An act's bearer and its natural principle have different types. -/
theorem personal_service_has_a_bearer_and_a_natural_ground {P N A : Type}
    (son father : P) (human : N) (act : A) (agent : A → P) (ground : A → N)
    (obeys : A → P → Prop) (who : agent act = son) (how : ground act = human)
    (obedience : obeys act father) :
    ∃ a, agent a = son ∧ ground a = human ∧ obeys a father := ⟨act,who,how,obedience⟩

/-- III.21.1 ad 1; III.21.3 ad 1. A vocal act may teach its hearers even
    though the desire would be heard in silence. Luke supplies a real
    instance of prayer, while John 11 gives the purpose of audible speech. -/
theorem audible_prayer_can_teach_when_silent_desire_is_already_heard {A : Type}
    (silent spoken : A) (expresses audible heard instructs : A → Prop)
    (desire : expresses silent) (voice : expresses spoken) (sound : audible spoken)
    (silence : ¬ audible silent) (attends : ∀ a, expresses a → heard a)
    (teaching : ∀ a, expresses a → audible a → instructs a) :
    heard silent ∧ heard spoken ∧ instructs spoken ∧ silent ≠ spoken :=
  ⟨attends _ desire, attends _ voice, teaching _ voice sound, fun same => silence (same ▸ sound)⟩

/-- III.21.2 ad 1, 3. Sharing personal union and sharing joy by overflow
    do not transfer the rational power to address a petition to sense. -/
theorem joy_and_personal_union_can_be_common_while_prayer_is_proper_to_reason {F : Type}
    (sense reason : F) (united rejoices orders prays : F → Prop)
    (assumedSense : united sense) (assumedReason : united reason)
    (heart : rejoices reason) (overflow : rejoices reason → rejoices sense)
    (prayer : prays reason) (requiresOrder : ∀ f, prays f → orders f) (limited : ¬ orders sense) :
    (united sense ∧ united reason) ∧ rejoices sense ∧ prays reason ∧ ¬ prays sense :=
  ⟨⟨assumedSense,assumedReason⟩, overflow heart, prayer, fun h => limited (requiresOrder _ h)⟩

/-- III.21.4 ad 1. The same image of a cup yields different objects of
    interpretation. A passing trial entails its arrival and departure.
    Its passage therefore cannot be identified with avoiding it entirely. -/
theorem a_cup_that_passes_must_have_been_received {T : Type}
    (comes gone : T → Prop) (arrival departure : T) (earlier : T → T → Prop)
    (received : comes arrival) (released : gone departure) (order : earlier arrival departure) :
    (∃ t u, comes t ∧ gone u ∧ earlier t u) ∧ ¬ (∀ t, ¬ comes t) :=
  ⟨⟨arrival,departure,received,released,order⟩, fun never => never arrival received⟩

end Aquinas.SubjectionAndPrayer
