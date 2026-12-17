import Scholasticism.Aquinas.ConceptualPriority

namespace Aquinas.FormsAndEnds

/-- I.5.4 arg. 1 and ad 1. One form may ground delight upon being
    perceived and movement of appetite towards its object. A common
    bearer does not identify the cognitive and appetitive descriptions. -/
theorem a_common_form_can_ground_distinct_cognitive_and_appetitive_relations {E F : Type}
    (x : E) (form : F) (formedBy seenAsProportioned soughtThrough : E → F → Prop)
    (pleases attracts : E → Prop) (ground : formedBy x form)
    (vision : seenAsProportioned x form) (appetite : soughtThrough x form)
    (cognition : ∀ y f, formedBy y f → seenAsProportioned y f → pleases y)
    (finality : ∀ y f, formedBy y f → soughtThrough y f → attracts y) :
    ∃ f, formedBy x f ∧ pleases x ∧ attracts x :=
  ⟨form, ground, cognition _ _ ground vision, finality _ _ ground appetite⟩

/-- I.5.4 arg. 2 and ad 2. An end can be called diffusive because it
    moves an agent to communicate perfection to an effect. The intermediate
    agent remains distinguishable from the end it pursues. -/
theorem goodness_can_move_an_agent_to_communicate_a_good_without_being_that_agent {E : Type}
    (endGood agent effect : E) (moves produces : E → E → Prop)
    (motive : moves endGood agent) (operation : produces agent effect) (distinct : endGood ≠ agent) :
    ∃ a, moves endGood a ∧ produces a effect ∧ endGood ≠ a :=
  ⟨agent, motive, operation, distinct⟩

/-- I.5.4 arg. 3 and ad 3. The will directs the use of other powers.
    Excellence of intellect without a good use need not make its bearer
    good as an agent. In the Augustinian citation divine willing
    introduces the end for which God produces the creature. -/
theorem excellence_of_intellect_alone_does_not_ensure_a_well_ordered_will {E : Type}
    (p : E) (intellectGood willGood goodPerson : E → Prop)
    (insight : intellectGood p) (disorder : ¬ willGood p) (useOfPowers : ∀ x, goodPerson x → willGood x) :
    ¬ goodPerson p ∧ ¬ (∀ x, intellectGood x → goodPerson x) :=
  ⟨fun h => disorder (useOfPowers p h), fun all => disorder (useOfPowers p (all p insight))⟩

/-- I.5.4 s.c. What something is for stands to it as end and good.
    Aristotle's testimony identifies the respect in which both names
    apply to the very same object. -/
theorem the_object_for_whose_sake_an_action_occurs_is_both_end_and_good {E : Type}
    (act : E) (forSake endOf goodFor : E → E → Prop)
    (aim : ∃ e, forSake act e) (aristotle : ∀ x e, forSake x e → endOf e x ∧ goodFor e x) :
    ∃ e, endOf e act ∧ goodFor e act := by
  obtain ⟨e, h⟩ := aim
  exact ⟨e, aristotle act e h⟩

/-- I.5.4 co. The productive fire heats before the new fire's form is
    induced. In the constituted fire its heat depends on its form. A
    single temporal ordering would conflate successive events in a
    patient with explanatory priority within the agent. -/
theorem fire_can_heat_before_a_new_form_arises_while_its_own_heat_depends_on_form {E : Type}
    (heat action newForm ownForm : E) (before depends : E → E → Prop)
    (heating : before action newForm) (fromForm : depends heat ownForm)
    (strict : ∀ x y, before x y → ¬ before y x) :
    before action newForm ∧ ¬ before newForm action ∧ depends heat ownForm :=
  ⟨heating, strict _ _ heating, fromForm⟩

/-- I.5.5 arg. 1 and ad 1. Measure, number and weight are interpreted
    through the three aspects of perfection. This makes them applicable
    to a being precisely under the respect in which it is good. -/
theorem the_three_marks_of_perfected_being_apply_to_it_under_the_account_of_goodness {E : Type}
    (x : E) (good perfect form measure inclination : E → Prop) (hx : good x)
    (perfection : ∀ y, good y → perfect y) (integrity : ∀ y, perfect y → form y)
    (determination : ∀ y, form y → measure y) (towardEnd : ∀ y, form y → inclination y) :
    measure x ∧ form x ∧ inclination x :=
  Aquinas.Prima.mode_species_and_order E good perfect form measure inclination perfection integrity determination towardEnd x hx

/-- I.5.5 arg. 2 and ad 2. The whiteness by which a bearer is white
    need not itself be a bearer of some further whiteness. A model of
    formal denomination can terminate at a principle of another thing. -/
theorem formal_denomination_can_terminate_without_an_infinite_sequence_of_bearers :
    ∃ (byForm : Bool → Bool → Prop) (subject principle : Bool),
      byForm subject principle ∧ ¬ ∃ other, byForm principle other := by
  refine ⟨fun s f => s = true ∧ f = false, true, false, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, h, _⟩
  exact Bool.noConfusion h

/-- I.5.5 arg. 3 and ad 3. Blindness deprives sight of its due order,
    yet leaves the human being a subject with an order belonging to
    its nature. Privation is indexed to the particular act that is lost. -/
theorem loss_of_the_order_of_sight_can_leave_the_order_of_human_nature {E R : Type}
    (x : E) (nature sight : R) (hasForm hasOrder : E → R → Prop)
    (subject : hasForm x nature) (consequence : ∀ y r, hasForm y r → hasOrder y r)
    (blind : ¬ hasOrder x sight) : nature ≠ sight ∧ ¬ (∀ r, ¬ hasOrder x r) := by
  have retained := consequence x nature subject
  exact ⟨fun eq => blind (eq ▸ retained), fun none => none nature retained⟩

/-- I.5.5 arg. 4 and ad 4. A measure can be too small relative to
    what is due, or a feature appropriate to one subject can be
    misplaced in another. In neither case is every measure as such bad. -/
theorem the_same_measure_can_be_due_to_one_subject_and_deficient_in_another {E : Type}
    (a b : E) (required : E → Nat) (measure : Nat)
    (fits : measure = required a) (short : measure < required b) :
    a ≠ b ∧ measure = required a ∧ measure ≠ required b := by
  have unequal := Nat.ne_of_lt short
  exact ⟨fun same => unequal (same ▸ fits), fits, unequal⟩

/-- I.5.5 arg. 5 and ad 5. On Aquinas's historical account light can
    act throughout the bodily domain. Acting on all those bodies does
    not entail that its own active power lacks determination. -/
theorem a_determinate_power_can_have_every_body_in_its_domain {E : Type}
    (light : E) (body measured : E → Prop) (actsOn : E → E → Prop)
    (scope : ∀ x, body x → actsOn light x) (determinate : measured light) :
    ¬ (∀ p, (∀ x, body x → actsOn p x) → ¬ measured p) :=
  fun restriction => restriction light scope determinate

/-- I.5.5 s.c. Augustine compares the positivity of the marks with that
    of goodness. Under the explicit covariation rule, complete absence
    of the triad is incompatible with positive goodness of that respect. -/
theorem augustines_absence_test_excludes_goodness_where_all_three_marks_are_absent {E : Type}
    (x : E) (good mode species order : E → Prop)
    (test : ∀ y, ¬ mode y → ¬ species y → ¬ order y → ¬ good y)
    (positive : good x) : ¬ (¬ mode x ∧ ¬ species x ∧ ¬ order x) :=
  fun h => test x h.1 h.2.1 h.2.2 positive

/-- I.5.5 co. A real specific difference changes the extension of a
    definition when the old account covered a subject without it. The
    comparison with adding a unit to a number needs this qualification. -/
theorem adding_a_genuine_difference_changes_the_specific_account {E : Type}
    (genus difference : E → Prop) (excluded : ∃ x, genus x ∧ ¬ difference x) :
    ¬ (∀ x, genus x ↔ genus x ∧ difference x) := by
  obtain ⟨x, hg, hd⟩ := excluded
  exact fun same => hd (((same x).mp hg).2)

/-- I.5.6 arg. 1 and ad 1. A classification of bearers by category
    need not determine the role by which the same bearer is desirable. -/
theorem sharing_a_category_does_not_determine_the_role_of_a_good :
    ∃ (category : Bool → Unit) (role : Bool → Bool),
      category true = category false ∧ role true ≠ role false :=
  ⟨fun _ => (), id, rfl, Bool.noConfusion⟩

/-- I.5.6 arg. 2 and ad 2. A single thing can be desired for itself
    and pleasant to possess. Bitter medicine exhibits pursuit for an end
    without pleasure in taking it. -/
theorem a_worthy_pleasant_good_and_a_bitter_means_can_exemplify_distinct_accounts {E : Type}
    (worthy medicine : E) (forItself pleasant leadsToEnd : E → Prop)
    (one : forItself worthy ∧ pleasant worthy) (bitter : ¬ pleasant medicine)
    (therapy : leadsToEnd medicine) :
    (∃ x, forItself x ∧ pleasant x) ∧ (∃ x, leadsToEnd x ∧ ¬ pleasant x) ∧ worthy ≠ medicine :=
  ⟨⟨worthy, one⟩, ⟨medicine, therapy, bitter⟩, fun eq => bitter (eq ▸ one.2)⟩

/-- I.5.6 arg. 3 and ad 3. A means can be desirable through the end.
    The ranking of the worthy, the pleasant and the useful is one of
    dependence of accounts, compatible with all three being called good. -/
theorem an_order_of_analogical_predication_preserves_the_goodness_of_the_means {E : Type}
    (worthy pleasant useful : E) (good : E → Prop) (prior : E → E → Prop)
    (members : good worthy ∧ good pleasant ∧ good useful)
    (first : prior worthy pleasant) (second : prior pleasant useful)
    (order : ∀ a b c, prior a b → prior b c → prior a c) :
    good useful ∧ prior worthy useful :=
  ⟨members.2.2, order _ _ _ first second⟩

/-- I.5.6 s.c. and co. Ambrose's threefold vocabulary matches the
    partial terminus, the ultimate object sought, and rest in possession.
    The division is exhaustive under the two stated divisions of appetite. -/
theorem an_appetitive_terminus_is_a_means_an_end_sought_or_rest_in_an_end {E : Type}
    (good intermediate final sought rest : E → Prop)
    (route : ∀ x, good x → intermediate x ∨ final x)
    (terminus : ∀ x, final x → sought x ∨ rest x) :
    ¬ ∃ x, good x ∧ ¬ intermediate x ∧ ¬ sought x ∧ ¬ rest x := by
  rintro ⟨x, hg, hm, he, hr⟩
  rcases Aquinas.Prima.three_terminations_of_appetite E good intermediate final sought rest route terminus x hg with m | e | r
  · exact hm m
  · exact he e
  · exact hr r

/-- I.5.4 ad 1. Aquinas relates sensory pleasure in due proportion to
    the proportion of the cognitive power itself. The further premise
    that cognition proceeds by assimilation relates beauty to form. -/
theorem proportion_can_ground_pleasure_in_apprehension_through_formal_likeness {P F : Type}
    (power : P) (f : F) (proportioned assimilates delightsIn : P → F → Prop)
    (fitting : proportioned power f) (likeness : ∀ p a, proportioned p a → assimilates p a)
    (pleasure : ∀ p a, proportioned p a → assimilates p a → delightsIn p a) :
    assimilates power f ∧ delightsIn power f :=
  ⟨likeness _ _ fitting, pleasure _ _ fitting (likeness _ _ fitting)⟩

/-- I.5.4 ad 3. The maker produces the creature efficiently. The same
    production has an end apprehended and willed as good. Asking why the
    maker willed to create can therefore yield a final explanation of
    the very effect for which the maker is the efficient cause. -/
theorem a_voluntary_production_can_have_both_an_agent_and_a_good_end {E : Type}
    (maker effect : E) (produces willsFor : E → E → Prop) (good : E → Prop)
    (productive : produces maker effect) (willed : ∃ e, willsFor effect e ∧ good e) :
    ∃ a e, produces a effect ∧ willsFor effect e ∧ good e := by
  obtain ⟨e, he, hg⟩ := willed
  exact ⟨maker, e, productive, he, hg⟩

/-- I.5.5 s.c. In the comparison reported by Augustine, a gain in all
    three respects gives a greater good, on the premise that this measure
    of created goodness increases when the three marks increase together. -/
theorem increasing_the_three_marks_can_increase_goodness_without_identifying_the_marks {E : Type}
    (small great : E) (mode species order goodness : E → Nat)
    (growth : mode small < mode great ∧ species small < species great ∧ order small < order great)
    (comparison : ∀ a b, mode a < mode b → species a < species b → order a < order b → goodness a < goodness b) :
    goodness small < goodness great ∧ small ≠ great := by
  have more := comparison small great growth.1 growth.2.1 growth.2.2
  exact ⟨more, fun same => Nat.lt_irrefl _ (same ▸ more)⟩

/-- I.5.5 ad 4. A form can be fitting to its proper subject and foreign
    to another. The alleged badness can concern that mismatch while the
    form is still a good of the subject to which it belongs. -/
theorem an_incongruous_placement_need_not_make_the_form_bad_in_itself {E F : Type}
    (proper displaced : E) (f : F) (fits goodFor : F → E → Prop)
    (right : fits f proper) (foreign : ¬ fits f displaced) (apt : ∀ a x, fits a x → goodFor a x) :
    goodFor f proper ∧ ¬ fits f displaced ∧ proper ≠ displaced :=
  ⟨apt _ _ right, foreign, fun same => foreign (same ▸ right)⟩

/-- I.5.6 ad 2. The pleasure taken in an object need not certify its
    worth. The objection from the pleasantness of worthy goods reverses
    an implication that a harmful pleasure can defeat. -/
theorem the_pleasantness_of_worthy_goods_does_not_make_every_pleasure_worthy {E : Type}
    (p : E) (worthy pleasant harmful : E → Prop) (agreeable : pleasant p) (damage : harmful p)
    (incompatible : ∀ x, harmful x → ¬ worthy x) (worthyPleasant : ∀ x, worthy x → pleasant x) :
    (∀ x, worthy x → pleasant x) ∧ ¬ (∀ x, pleasant x → worthy x) :=
  ⟨worthyPleasant, fun all => incompatible p damage (all p agreeable)⟩

end Aquinas.FormsAndEnds
