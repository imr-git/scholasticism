import Scholasticism.Aquinas.BeingAndGoodness

namespace Aquinas.ConceptualPriority

/-- I.5.2 co. The intelligible object presents an actuality, so the
    first account under which the intellect receives its object is being.
    Given the distinction of accounts in I.5.1, apply the order of first
    conception. This is a claim about an intellect's formal object. -/
theorem the_intellects_first_object_places_being_before_good_in_conception {C : Type}
    (being good : C) (first proper : C → Prop) (prior : C → C → Prop)
    (object : proper being) (reception : ∀ c, proper c → first c) (different : good ≠ being)
    (order : ∀ a b, first a → b ≠ a → prior a b) : prior being good :=
  Aquinas.Prima.being_conceptually_prior C being good prior first (reception being object) different order

/-- I.5.2 s.c. The Book of Causes calls being the first of created
    things. To use that testimony for the question about conception
    requires a bridge between the first actuality and what is first
    intelligible; the two orders need not agree just by definition. -/
theorem the_priority_of_created_act_supports_intellectual_priority_given_a_bridge {C : Type}
    (being good : C) (firstAct firstIntelligible : C → Prop) (prior : C → C → Prop)
    (authority : firstAct being) (bridge : ∀ c, firstAct c → firstIntelligible c)
    (distinct : good ≠ being) (order : ∀ a b, firstIntelligible a → b ≠ a → prior a b) :
    prior being good :=
  Aquinas.Prima.being_conceptually_prior C being good prior firstIntelligible (bridge being authority) distinct order

/-- I.5.2 arg. 1 and ad 1. The end directs the agent, which brings
    the form about. Thus a list of names ordered by divine causality
    can start with good while an intellectual order starts with being. -/
theorem the_end_can_precede_form_in_causation_while_being_is_first_in_conception {C : Type}
    (good acting being : C) (causal intellectual : C → C → Prop)
    (moves : causal good acting) (produces : causal acting being)
    (trans : ∀ a b c, causal a b → causal b c → causal a c)
    (cognition : intellectual being good)
    (strict : ∀ a b, intellectual a b → ¬ intellectual b a) :
    causal good being ∧ ¬ intellectual good being :=
  ⟨trans good acting being moves produces, strict being good cognition⟩

/-- I.5.2 args. 1–2 and ad 1. On the Platonic terminology Aquinas
    reports, matter with privation counts as nonbeing and yet participates
    in the good by tending toward it. This comparison is conditional
    on the reported use of being and of participation. -/
theorem the_reported_platonic_use_of_nonbeing_allows_a_wider_participation_in_good {E : Type}
    (matter : E) (participatesBeing participatesGood seeksGood : E → Prop)
    (privation : ¬ participatesBeing matter) (appetite : seeksGood matter)
    (likeness : ∀ x, seeksGood x → participatesGood x) :
    ∃ x, participatesGood x ∧ ¬ participatesBeing x :=
  ⟨matter, likeness matter appetite, privation⟩

/-- I.5.2 arg. 2 and ad 2. A future form can direct a present change
    before its attainment. The good's final causality therefore reaches
    beyond actual possession without extending actual predication. -/
theorem the_unattained_end_can_direct_what_is_only_in_potency_to_it {E F : Type}
    (x : E) (f : F) (inPotency possesses tends : E → F → Prop)
    (potential : inPotency x f) (lack : ¬ possesses x f) (direction : ∀ y a, inPotency y a → tends y a) :
    tends x f ∧ ¬ (∀ y a, tends y a → possesses y a) :=
  ⟨direction x f potential, fun all => lack (all x f (direction x f potential))⟩

/-- I.5.2 arg. 3 and ad 3. Matthew's comparison about Judas concerns
    escape from an evil that deprives a person of a good. One may prefer
    an absence by that relation while never desiring sheer nonbeing as
    an end in itself. -/
theorem desiring_the_removal_of_a_privation_need_not_make_nonbeing_an_intrinsic_end {E : Type}
    (absence evil dueGood : E) (removes deprives : E → E → Prop)
    (desiredFor : E → E → Prop) (desiredInItself : E → Prop)
    (relief : removes absence evil) (loss : deprives evil dueGood)
    (order : ∀ x y z, removes x y → deprives y z → desiredFor x z)
    (intrinsic : ¬ desiredInItself absence) :
    desiredFor absence dueGood ∧ ¬ (∀ x y, desiredFor x y → desiredInItself x) :=
  ⟨order _ _ _ relief loss, fun all => intrinsic (all _ _ (order _ _ _ relief loss))⟩

/-- I.5.2 arg. 4 and ad 4. Life and knowledge are sought as acts.
    Their variety does not make the intrinsic object of appetite wider
    than being, since each perfection desired in this way is an actuality. -/
theorem the_variety_of_desirable_perfections_still_falls_within_being {F : Type}
    (life knowledge : F) (desired actual being : F → Prop) (ends : desired life ∧ desired knowledge)
    (asAct : ∀ f, desired f → actual f) (asBeing : ∀ f, actual f → being f) :
    being life ∧ being knowledge ∧ ¬ ∃ f, desired f ∧ ¬ being f :=
  ⟨asBeing _ (asAct _ ends.1), asBeing _ (asAct _ ends.2),
    fun ⟨f, hd, hn⟩ => hn (asBeing f (asAct f hd))⟩

/-- I.5.3 arg. 1 and ad 1. A generic determination may exclude some
    beings. The ratio of appetibility applies to each actual nature and
    so adds an account that does not restrict the range. -/
theorem adding_a_common_account_need_not_restrict_being_as_a_category_does {E : Type}
    (being determinate appetible : E → Prop) (outside : ∃ x, being x ∧ ¬ determinate x)
    (common : ∀ x, being x → appetible x) :
    (∃ x, being x ∧ ¬ determinate x) ∧ (∀ x, (being x ∧ appetible x) ↔ being x) :=
  ⟨outside, fun x => ⟨And.left, fun h => ⟨h, common x h⟩⟩⟩

/-- I.5.3 arg. 2 and ad 2. Isaiah's condemnation of calling evil good
    is consistent with one bearer having actuality and lacking what is
    due to its vision or virtue. The affirmation and denial concern
    different respects. -/
theorem a_defective_eye_can_be_good_as_a_being_and_deprived_as_an_eye {E R : Type}
    (eye : E) (existence sight : R) (due present : E → R → Prop)
    (actual : present eye existence) (ought : due eye sight) (blind : ¬ present eye sight) :
    existence ≠ sight ∧ present eye existence ∧ (due eye sight ∧ ¬ present eye sight) :=
  ⟨fun eq => blind (eq ▸ actual), actual, ought, blind⟩

/-- I.5.3 arg. 3 and ad 3. Prime matter has an aptitude for form.
    In this sense its potential being is a potential good. Its inclination
    does not make it the attained perfection to which it is inclined. -/
theorem aptitude_for_form_gives_matter_a_potential_good_without_actual_possession {E F : Type}
    (m : E) (f : F) (apt goodInPotency has : E → F → Prop)
    (receptive : apt m f) (order : ∀ x a, apt x a → goodInPotency x a) (unformed : ¬ has m f) :
    goodInPotency m f ∧ ¬ (∀ x a, goodInPotency x a → has x a) :=
  ⟨order m f receptive, fun all => unformed (all m f (order m f receptive))⟩

/-- I.5.3 arg. 4 and ad 4. An abstraction can omit end and motion
    from a geometrical account of an existing thing. Omission from the
    account does not exclude goodness in the thing's actual being. -/
theorem mathematical_abstraction_can_omit_an_end_without_removing_goodness_from_the_subject {E : Type}
    (x : E) (being actual perfect appetible considersEnd : E → Prop)
    (existsAs : being x) (asAct : ∀ y, being y → actual y) (attains : ∀ y, actual y → perfect y)
    (desired : ∀ y, perfect y → appetible y) (abstraction : ¬ considersEnd x) :
    appetible x ∧ ¬ (∀ y, appetible y → considersEnd y) := by
  have h := (Aquinas.Prima.each_being_is_good_as_actual E being actual perfect appetible asAct attains desired x existsAs).2
  exact ⟨h, fun all => abstraction (all x h)⟩

/-- I.5.3 s.c. The authority of 1 Timothy 4 supplies goodness for
    creatures. The premise about the supreme good covers the other
    case under the division into creator and creatures. -/
theorem the_creator_creature_division_extends_the_pauline_testimony_to_every_being {E : Type}
    (g : E) (being created good : E → Prop) (division : ∀ x, being x → x = g ∨ created x)
    (paul : ∀ x, created x → good x) (supreme : good g) : ∀ x, being x → good x := by
  intro x h
  rcases division x h with rfl | made
  · exact supreme
  · exact paul x made

end Aquinas.ConceptualPriority
