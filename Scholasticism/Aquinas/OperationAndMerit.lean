import Scholasticism.Aquinas.BeingAndWill
import Scholasticism.Aquinas.HeadAndMembers
import Scholasticism.Aquinas.MoralMerit
import Scholasticism.Aquinas.PassionsInChrist

namespace Aquinas.OperationAndMerit

/-- III.19.1 co. Different operative forms specify different proper operations.
    Their coordination is expressed by use and participation in a common work. -/
theorem distinct_proper_operations_concur_in_one_work {N A E : Type}
    (human divine : N) (proper : N → A) (form : A → N) (work : E)
    (contributes : A → E → Prop) (uses : A → A → Prop)
    (specifies : ∀ n, form (proper n) = n) (distinct : human ≠ divine)
    (divineWork : contributes (proper divine) work) (instrument : uses (proper divine) (proper human))
    (participation : ∀ a b e, uses a b → contributes a e → contributes b e) :
    proper human ≠ proper divine ∧ contributes (proper human) work ∧ contributes (proper divine) work :=
  ⟨fun same => distinct ((specifies human).symm.trans ((congrArg form same).trans (specifies divine))),
   participation _ _ _ instrument divineWork, divineWork⟩

/-- III.19.1 ad 1. The Father's sharing in an act as divine and his
    nonparticipation in the act of bodily touching distinguish the acts.
    Willing mercifully that the touch occur is a different relation. -/
theorem shared_divine_action_distinguishes_it_from_a_willed_human_action {A : Type}
    (touch cure : A) (shares wills : A → Prop) (common : shares cure)
    (properToSon : ¬ shares touch) (merciful : wills touch) :
    cure ≠ touch ∧ wills touch := ⟨fun same => properToSon (same ▸ common), merciful⟩

/-- III.19.1 ad 2, 5. The proper result of touching and that of healing
    differ even when the former is employed in the one work of healing. -/
theorem a_common_effect_does_not_identify_the_immediate_effects {A E : Type}
    (touch heal : A) (contact health : E) (immediate : A → E) (serves : A → E → Prop)
    (first : immediate touch = contact) (second : immediate heal = health)
    (different : contact ≠ health) (instrumental : serves touch health)
    (own : ∀ a, serves a (immediate a)) :
    touch ≠ heal ∧ ∃ e, serves touch e ∧ serves heal e :=
  ⟨fun h => different (first.symm.trans ((congrArg immediate h).trans second)),
   health, instrumental, second ▸ own heal⟩

/-- III.19.1 ad 3–4. One fire can illuminate and heat. The model has a
    unique bearer, one personal being for that bearer, and two act-kinds. -/
theorem one_bearer_and_one_being_allow_two_kinds_of_operation :
    ∃ (agent : Bool → Unit) (being : Unit → Unit) (kind : Bool → Bool),
      agent true = agent false ∧ being (agent true) = being (agent false) ∧ kind true ≠ kind false :=
  ⟨fun _ => (), id, id, rfl, rfl, by decide⟩

/-- III.19.2 co. Compare acts by objects, then by their first rational
    principle. Distinct objects establish distinct acts without dividing that principle. -/
theorem one_first_principle_can_order_acts_with_distinct_objects {A O P : Type}
    (a b : A) (object : A → O) (principle : A → P) (reason : P) (humanAct : A → Prop)
    (ordered : ∀ x, humanAct x → principle x = reason) (ha : humanAct a) (hb : humanAct b)
    (objects : object a ≠ object b) :
    a ≠ b ∧ principle a = principle b :=
  ⟨fun h => objects (congrArg object h), (ordered a ha).trans (ordered b hb).symm⟩

/-- III.19.2 co. and ad 1. A natural bodily activity can be willed to take
    its own course although its immediate origin is not deliberation. -/
theorem permitting_digestion_does_not_make_it_a_deliberate_act {A : Type}
    (digestion : A) (vegetative directlyDirected permitted strictlyHuman : A → Prop)
    (natural : vegetative digestion) (consent : permitted digestion)
    (uncommanded : ∀ a, vegetative a → ¬ directlyDirected a)
    (proper : ∀ a, strictlyHuman a → directlyDirected a) :
    permitted digestion ∧ ¬ strictlyHuman digestion :=
  ⟨consent, fun h => uncommanded _ natural (proper _ h)⟩

/-- III.19.2 arg. 3. Distinct members suited to distinct bodily acts can
    both execute acts under one governing principle. -/
theorem different_organs_do_not_force_two_governing_principles :
    ∃ (organ : Bool → Bool) (governor : Bool → Unit),
      organ true ≠ organ false ∧ governor true = governor false :=
  ⟨id, fun _ => (), by decide, rfl⟩

/-- III.19.3 co. and ad 1–2. A merited reward must at some time have been
    absent. Apply I-II.114.1 to a free work assigned a bodily reward.
    An already possessed good, under the same description, is excluded. -/
theorem bodily_glory_can_be_merited_alongside_an_unmerited_good {A G T : Type}
    (act : A) (body prior : G) (freeWork : A → Prop) (assigned merit : A → G → Prop)
    (has : T → G → Prop) (obedient : freeWork act) (ordinance : assigned act body)
    (justice : ∀ a g, freeWork a → assigned a g → merit a g)
    (future : ∀ a g, merit a g → ∃ t, ¬ has t g) (fromBeginning : ∀ t, has t prior) :
    merit act body ∧ ¬ merit act prior ∧ body ≠ prior := by
  have reward := Aquinas.MoralMerit.merit_before_god_presupposes_divine_ordination
    freeWork assigned merit act body obedient ordinance justice
  have noPrior : ¬ merit act prior := by
    intro h
    obtain ⟨t, lacked⟩ := future act prior h
    exact lacked (fromBeginning t)
  exact ⟨reward, noPrior, fun eq => noPrior (eq ▸ reward)⟩

/-- III.19.3 co. The comparison of excellences determines which ordinary
    rewards may be deferred. The model takes the comparison as a premise. -/
theorem the_cost_of_initial_lack_limits_the_goods_received_by_merit {G : Type}
    (essential bodily : G) (loss : G → Nat) (gain : Nat) (ordinary earned : G → Prop)
    (tooHigh : gain < loss essential) (lesser : loss bodily < gain) (usual : ordinary bodily)
    (preserve : ∀ g, gain < loss g → ¬ earned g)
    (perfectWay : ∀ g, ordinary g → loss g < gain → earned g) :
    ¬ earned essential ∧ earned bodily := ⟨preserve _ tooHigh, perfectWay _ usual lesser⟩

/-- III.19.3 ad 3. The act exercised in the body comes under one divine
    ordinance which rewards both its spiritual and its bodily aspect. -/
theorem bodily_exercise_explains_why_a_bodily_reward_falls_under_merit {A G : Type}
    (act : A) (glory : G) (enactedInBody freeWork : A → Prop) (assigned merit : A → G → Prop)
    (embodied : enactedInBody act) (free : freeWork act)
    (ordinance : ∀ a, enactedInBody a → assigned a glory)
    (justice : ∀ a g, freeWork a → assigned a g → merit a g) : merit act glory :=
  Aquinas.MoralMerit.merit_before_god_presupposes_divine_ordination
    freeWork assigned merit act glory free (ordinance act embodied) justice

/-- III.19.3 ad 4. Manifestation benefits a knower intrinsically. The
    excellence manifested also belongs to the one known, under the respect of being known. -/
theorem one_manifestation_benefits_the_knower_and_represents_the_known {P : Type}
    (christ disciple : P) (knownBy : P → P → Prop) (perfects : P → Prop)
    (manifestIn : P → P → Prop) (recognition : knownBy christ disciple)
    (knowledge : ∀ d, knownBy christ d → perfects d)
    (disclosure : ∀ p d, knownBy p d → manifestIn p d) :
    perfects disciple ∧ manifestIn christ disciple :=
  ⟨knowledge _ recognition, disclosure _ _ recognition⟩

/-- III.19.4 co. III.8.5 identifies the personally perfecting and
    communicative grace of the head. Here its domain is the members;
    the further headship premise specifies the reach of a meritorious act. -/
theorem the_heads_merit_reaches_his_members {G P A : Type}
    (grace : G) (act : A) (perfects eminent : G → Prop) (member : P → Prop)
    (communicates : G → {p // member p} → Prop) (benefits : A → P → Prop)
    (own : perfects grace) (full : eminent grace)
    (influx : ∀ g, perfects g → eminent g → ∀ m, communicates g m)
    (meritOfHead : ∀ m, communicates grace m → benefits act m.val) :
    perfects grace ∧ ∀ p, member p → benefits act p := by
  obtain ⟨one, rfl, personal, shared⟩ :=
    Aquinas.HeadAndMembers.one_habit_with_personal_and_communicative_effects
      grace perfects eminent communicates own full influx
  exact ⟨personal, fun p hp => meritOfHead ⟨p,hp⟩ (shared ⟨p,hp⟩)⟩

/-- III.19.4 ad 1. Personal fault and the fault of the appointed natural
    head are differently situated; grace is communicated by a distinct bond. -/
theorem natural_and_spiritual_headship_use_different_bonds {P : Type}
    (p : P) (descends regenerated affected receives : P → Prop)
    (nature : ∀ x, descends x → affected x) (grace : ∀ x, receives x → regenerated x)
    (born : descends p) (notReborn : ¬ regenerated p) :
    affected p ∧ ¬ receives p := ⟨nature p born, fun h => notReborn (grace p h)⟩

/-- III.19.4 ad 2. Receiving from a source need not confer that source's
    communicative role on each recipient. -/
theorem receiving_a_gift_does_not_confer_headship :
    ∃ (gives : Bool → Bool → Prop), gives true false ∧ ¬ (∃ p, gives false p) :=
  ⟨fun giver receiver => giver = true ∧ receiver = false, ⟨rfl,rfl⟩,
    fun ⟨_,h⟩ => Bool.noConfusion h.1⟩

/-- III.19.4 ad 3. A reward due to a head's act reaches a member through a
    bond whose bestowal is itself gracious. Both descriptions can hold together. -/
theorem a_reward_due_to_the_head_can_be_gratuitous_to_the_member {P : Type}
    (p : P) (regenerated member receives gifted : P → Prop)
    (rebirth : regenerated p) (baptism : ∀ x, regenerated x → member x)
    (headMerit : ∀ x, member x → receives x) (divineGift : ∀ x, regenerated x → gifted x) :
    receives p ∧ gifted p := ⟨headMerit p (baptism p rebirth), divineGift p rebirth⟩

/-- III.19.3 ad 1 appeals to III.15.10. The charity of the wayfarer can
    earn a still-future good distinct from the object of present fruition. -/
theorem fruition_and_meritorious_charity_can_have_different_objects {G A : Type}
    (vision glory : G) (act : A) (enjoys possesses tends : G → Prop)
    (freeWork : A → Prop) (assigned merit : A → G → Prop)
    (sight : enjoys vision) (attainment : ∀ g, enjoys g → possesses g)
    (way : tends glory) (outstanding : ∀ g, tends g → ¬ possesses g)
    (charity : ∀ g, tends g → assigned act g) (free : freeWork act)
    (justice : ∀ a g, freeWork a → assigned a g → merit a g) :
    possesses vision ∧ merit act glory ∧ vision ≠ glory := by
  obtain ⟨possession, _, different⟩ := Aquinas.PassionsInChrist.attained_vision_and_bodily_glory_still_to_come
    vision glory enjoys possesses tends sight attainment way outstanding
  exact ⟨possession, Aquinas.MoralMerit.merit_before_god_presupposes_divine_ordination
    freeWork assigned merit act glory free (charity glory way) justice, different⟩

end Aquinas.OperationAndMerit
