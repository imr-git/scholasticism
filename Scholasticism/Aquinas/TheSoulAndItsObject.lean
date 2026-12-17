import Scholasticism.Aquinas.BodyAndPleasure
import Scholasticism.Aquinas.Perfection

namespace Aquinas.TheSoulAndItsObject

/-- I-II.2.7 arg. 1 and ad 1. The tripartition is exhaustive when
    "good of the soul" includes the object it is good for the soul to attain. -/
theorem the_tripartition_of_goods_can_include_an_extrinsic_object_of_the_soul {G : Type}
    (last : G) (external bodily inherent object : G → Prop)
    (exhaustive : ∀ g, external g ∨ bodily g ∨ inherent g ∨ object g)
    (outside : ¬ external last) (notBody : ¬ bodily last) (notInherent : ¬ inherent last) :
    object last ∧ ¬ (∀ g, object g → inherent g) := by
  have obj := (exhaustive last).resolve_left outside |>.resolve_left notBody |>.resolve_left notInherent
  exact ⟨obj, fun same => notInherent (same _ obj)⟩

/-- I-II.2.7 arg. 2 and ad 2. Love for the person to whom a good
    is wished has a different object-role from love for that good. -/
theorem a_beneficiary_and_the_good_wished_for_that_beneficiary_can_differ {G : Type}
    (self friend money happiness : G) (wishes : G → G → G → Prop)
    (selfLove : wishes self self happiness) (friendship : wishes self friend money)
    (different : self ≠ happiness) :
    (∃ g, wishes self self g ∧ g ≠ self) ∧ (∃ p, wishes self p money) :=
  ⟨⟨happiness, selfLove, Ne.symm different⟩, friend, friendship⟩

/-- I-II.2.7 arg. 3 and ad 3. The perfection inhering in the subject
    can be an attainment, which has a different object outside the subject. -/
theorem an_inherent_act_of_attainment_can_have_an_extrinsic_perfecting_object {G : Type}
    (act object : G) (inSoul : G → Prop) (attains : G → G → Prop)
    (perfection : inSoul act) (possession : attains act object) (beyond : ¬ inSoul object) :
    (∃ a, inSoul a ∧ attains a object) ∧ object ≠ act :=
  ⟨⟨act, perfection, possession⟩, fun eq => beyond (eq ▸ perfection)⟩

/-- I-II.2.7 s.c. Augustine's direction of love precludes enjoyment
    as final of something in the human person that is ordered to God. -/
theorem augustines_order_of_love_excludes_an_inherent_good_as_the_final_object {G : Type}
    (god : G) (inHuman : G → Prop) (forSake : G → G → Prop)
    (order : ∀ x, inHuman x → forSake x god) :
    ∀ x, inHuman x → ¬ Aquinas.MoralCandidates.Final forSake x :=
  fun x inside final => final god (order x inside)

/-- I-II.2.7 co. The soul can be potentially knowing or virtuous and
    pass to act. A potential principle, taken precisely as potential,
    points beyond itself to completion. -/
theorem a_soul_in_potency_is_ordered_to_its_exercise_as_completion {G : Type}
    (soul knowledge virtue : G) (potentialFor orderedTo : G → G → Prop)
    (learning : potentialFor soul knowledge) (formation : potentialFor soul virtue)
    (actuality : ∀ x y, potentialFor x y → orderedTo x y) :
    orderedTo soul knowledge ∧ orderedTo soul virtue ∧ ¬ Aquinas.MoralCandidates.Final orderedTo soul :=
  ⟨actuality _ _ learning, actuality _ _ formation, fun last => last knowledge (actuality _ _ learning)⟩

/-- I-II.2.7 co. Power, habit and act are cases of inherent goods.
    Their participation can restrict their range while an operation
    of the soul can still attain the ultimate object. -/
theorem limited_inherent_goods_can_coexist_with_attainment_of_an_extrinsic_object {G : Type}
    (x act last : G) (desired inherent participated : G → Prop)
    (supplies attains : G → G → Prop) (inside : inherent x)
    (share : ∀ g, inherent g → participated g)
    (limit : ∀ g, participated g → ∃ k, desired k ∧ ¬ supplies g k)
    (here : inherent act) (attainment : attains act last) :
    ¬ Aquinas.MoralCandidates.Adequate desired supplies x ∧ ∃ g, inherent g ∧ attains g last :=
  ⟨Aquinas.MoralCandidates.particular_soul_good_inadequate desired inherent participated supplies share limit inside,
    act, here, attainment⟩

/-- I-II.2.8 arg. 1 and ad 1. A contact in likeness with a higher
    created nature can have a further source as end. -/
theorem likeness_to_an_angel_can_mark_a_stage_below_the_common_source {G : Type}
    (human angel god : G) (resembles serves : G → G → Prop)
    (contact : resembles human angel) (further : serves angel god) :
    resembles human angel ∧ ¬ Aquinas.MoralCandidates.Final serves angel :=
  ⟨contact, fun final => final _ further⟩

/-- I-II.2.8 arg. 2 and ad 2. Strict ordering of a part to its whole
    composes with ordering of the created whole to an ulterior end. -/
theorem an_ordered_whole_can_transmit_an_ulterior_end_to_its_part {G : Type}
    (human world god : G) (serves : G → G → Prop)
    (part : serves human world) (whole : serves world god)
    (trans : ∀ x y z, serves x y → serves y z → serves x z) :
    serves human god ∧ ¬ Aquinas.MoralCandidates.Final serves world :=
  ⟨trans _ _ _ part whole, fun last => last _ whole⟩

/-- I-II.2.8 arg. 3 and ad 3. A finite act may concern an object
    extending beyond the finite scope of what inheres in the subject.
    A numerical model exhibits the distinction between the two capacities. -/
theorem finite_inherent_capacity_is_compatible_with_unbounded_objective_scope (bound : Nat) :
    ∃ (inherent accessible : Nat → Prop), (∀ n, inherent n → n ≤ bound) ∧
      (∀ n, accessible n) ∧ (∀ k, ∃ n, k < n ∧ accessible n) ∧ (∃ n, accessible n ∧ ¬ inherent n) := by
  refine ⟨fun n => n ≤ bound, fun _ => True, fun _ h => h, fun _ => True.intro,
    fun k => ⟨k+1, Nat.lt_succ_self k, True.intro⟩, bound+1, True.intro, ?_⟩
  exact Nat.not_succ_le_self bound

/-- I-II.2.8 s.c. Augustine's comparison distinguishes the life of the
    body through the soul from blessed life through God. The Psalm identifies
    the people as blessed through the relation to God. -/
theorem distinct_life_giving_relations_can_hold_of_the_same_blessed_person {P G : Type}
    (p : P) (soul god : G) (alive blessed : P → Prop)
    (bodilySource beatifyingSource : P → G) (life : ∀ x, alive x → bodilySource x = soul)
    (gift : ∀ x, blessed x → beatifyingSource x = god) (living : alive p) (happy : blessed p)
    (different : soul ≠ god) :
    bodilySource p = soul ∧ beatifyingSource p = god ∧ bodilySource p ≠ beatifyingSource p :=
  ⟨life _ living, gift _ happy, fun eq => different ((life _ living).symm.trans (eq.trans (gift _ happy)))⟩

/-- I-II.2.8 co. If any object actually satisfies the full range of
    will, it is God. To assert an attained object also requires a witness. -/
theorem a_witness_of_complete_satisfaction_identifies_the_object_as_god {G : Type}
    (god : G) (desired created participated : G → Prop) (supplies : G → G → Prop)
    (division : ∀ g, g = god ∨ created g) (receives : ∀ g, created g → participated g)
    (limited : ∀ g, participated g → ∃ x, desired x ∧ ¬ supplies g x)
    (fulfilled : ∃ g, Aquinas.MoralCandidates.Adequate desired supplies g) :
    Aquinas.MoralCandidates.Adequate desired supplies god ∧
    ∀ g, Aquinas.MoralCandidates.Adequate desired supplies g → g = god := by
  have unique := fun g (h : Aquinas.MoralCandidates.Adequate desired supplies g) =>
    Aquinas.MoralCandidates.only_god_adequate desired created participated supplies god division receives limited h
  obtain ⟨g, complete⟩ := fulfilled
  exact ⟨unique g complete ▸ complete, unique⟩

/-- I-II.2.8 co. and I.4.2. In the positive direction, the first
    cause has the desired perfections of creatures formally or eminently.
    The premise connecting eminence with sufficiency for appetite is
    distinct from the metaphysical argument that locates a perfection. -/
theorem the_universal_source_can_answer_each_desired_perfection {E F : Type}
    (god : E) (creature : E → Prop) (causes : E → E → Prop)
    (has eminent canAnswer : E → F → Prop) (desirable : F → Prop)
    (first : ∀ x, creature x → causes god x)
    (preexistence : ∀ a x f, causes a x → has x f → has a f ∨ eminent a f)
    (scope : ∀ f, desirable f → has god f ∨ ∃ x, creature x ∧ has x f)
    (sufficiency : ∀ f, has god f ∨ eminent god f → canAnswer god f) :
    ∀ f, desirable f → canAnswer god f := by
  have inCause := Aquinas.Prima.perfections_present_in_first_cause E F god creature causes has eminent first preexistence
  intro f wanted
  rcases scope f wanted with divine | ⟨x, finite, perfection⟩
  · exact sufficiency f (Or.inl divine)
  · exact sufficiency f (inCause x f finite perfection)

end Aquinas.TheSoulAndItsObject
