import Scholasticism.Aquinas.MoralMerit
import Scholasticism.Aquinas.ConcretePredication

namespace Aquinas.AdoptionAndPredestination

/-- III.23.1. Ordinary adoption presumes a suitable heir. In divine
    adoption grace makes the recipient suitable. I-II.114.3 gives the
    consequent title to the inheritance. -/
theorem grace_makes_the_adopted_recipient_fit_for_the_inheritance {P : Type}
    (p : P) (graced adopted fit heir : P → Prop) (gift : graced p)
    (participation : ∀ x, graced x → adopted x) (inheritance : ∀ x, adopted x → heir x)
    (enabling : ∀ x, graced x → fit x) : adopted p ∧ fit p ∧ heir p :=
  ⟨participation _ gift, enabling _ gift, Aquinas.MoralMerit.adoption_supplies_a_title_to_the_inheritance
    graced adopted heir p gift participation inheritance⟩

/-- III.23.2. One power of external action for the three persons is
    compatible with a personal property of generating. Adoption falls on
    the side of bringing about a created effect. -/
theorem adoption_as_a_created_effect_is_common_to_the_three {P E : Type}
    (father son spirit : P) (adoption : E) (works : P → E → Prop) (generates : P → Prop)
    (sharedSon : works father = works son) (sharedSpirit : works father = works spirit)
    (makes : works father adoption) (personal : generates father) (distinct : ¬ generates son) :
    (works father adoption ∧ works son adoption ∧ works spirit adoption) ∧ father ≠ son :=
  ⟨⟨makes, congrFun sharedSon adoption ▸ makes, congrFun sharedSpirit adoption ▸ makes⟩,
    fun h => distinct (h ▸ personal)⟩

/-- III.23.3. Formal likeness, intellectual likeness and union in charity
    are increasingly strong. Natural rationality by itself can fail to
    bring a person within the class of adopted children. -/
theorem the_charity_of_adoption_exceeds_natural_intellectual_likeness {P : Type}
    (adopted charity rational likeness : P → Prop) (p : P)
    (rule : ∀ x, adopted x ↔ rational x ∧ charity x) (mind : ∀ x, rational x → likeness x)
    (intellect : rational p) (absent : ¬ charity p) :
    (∀ x, adopted x → rational x ∧ likeness x) ∧ likeness p ∧ ¬ adopted p :=
  ⟨fun x h => ⟨((rule x).1 h).1, mind x ((rule x).1 h).1⟩, mind _ intellect,
    fun h => absent (((rule p).1 h).2)⟩

/-- III.23.4. Filiation is predicated of the person. Designating a single
    natural son as this man does not introduce a second personal subject
    for whom sonship would be a participated likeness. -/
theorem one_natural_son_cannot_be_adopted_under_another_designation {P : Type}
    (word man : P) (natural participated adopted : P → Prop) (same : word = man)
    (sonship : natural word) (proper : ∀ p, natural p → ¬ participated p)
    (likeness : ∀ p, adopted p → participated p) :
    natural man ∧ ¬ adopted man := by
  have byNature : natural man := same ▸ sonship
  exact ⟨byNature, fun h => proper _ byNature (likeness _ h)⟩

/-- III.24.1. By the immutability premise, a divine act of ordering
    cannot be acquired anew when the temporal gift occurs. The other
    premise identifies the temporal union as gratuitous. -/
theorem the_temporal_grace_of_union_falls_under_prior_ordination {E : Type}
    (union : E) (ordered : Bool → E → Prop) (gracious predestined : E → Prop)
    (effect : ordered true union) (immutable : ∀ e, ordered true e → ordered false e)
    (gift : gracious union) (definitionOf : ∀ e, ordered false e → gracious e → predestined e) :
    ordered false union ∧ predestined union :=
  ⟨immutable _ effect, definitionOf _ (immutable _ effect) gift⟩

/-- III.24.2. The gift which begins is the human nature's personal union.
    The divine Son is the antecedently existing bearer. III.16.6 supplies
    the temporal distinction needed to predicate the gift in a respect. -/
theorem the_gift_of_union_begins_in_the_human_respect {P : Type}
    (son : P) (existsAt human : P → Bool → Prop) (forever : ∀ t, existsAt son t)
    (before : ¬ human son false) (assumed : human son true) (graced : Prop) (gift : graced) :
    (Aquinas.ConcretePredication.Begins (human son) ∧ graced) ∧ ¬ Aquinas.ConcretePredication.Begins (existsAt son) := by
  obtain ⟨newHuman, existing⟩ := Aquinas.ConcretePredication.becoming_human_presupposes_no_beginning_of_the_subject
    (existsAt son) (human son) forever before assumed
  exact ⟨⟨newHuman,gift⟩, existing⟩

/-- III.24.3. The act of predestination is one. The human effects can
    be related as pattern and participated likeness, with grace as their
    common mode of attainment. -/
theorem one_divine_act_can_order_distinct_exemplar_and_image {E D : Type}
    (christ ours : E) (decree : E → D) (same : decree christ = decree ours)
    (images : E → E → Prop) (gracious : E → Prop) (likeness : images ours christ)
    (properImage : ∀ x, ¬ images x x) (union : gracious christ) (adoption : gracious ours) :
    decree christ = decree ours ∧ christ ≠ ours ∧ images ours christ ∧ gracious christ ∧ gracious ours :=
  ⟨same, fun h => properImage ours (h ▸ likeness), likeness, union, adoption⟩

/-- III.24.4. Causation among the temporal effects does not entail a
    causal order between two divine decrees when the act of ordering is one. -/
theorem temporal_means_can_cause_an_effect_under_one_decree {E D : Type}
    (incarnation salvation : E) (decree : E → D) (causes : E → E → Prop)
    (grounds : D → D → Prop) (way : causes incarnation salvation)
    (single : decree incarnation = decree salvation) (irreflexive : ∀ d, ¬ grounds d d) :
    causes incarnation salvation ∧ ¬ grounds (decree incarnation) (decree salvation) :=
  ⟨way, fun h => irreflexive _ (single ▸ h)⟩

end Aquinas.AdoptionAndPredestination
