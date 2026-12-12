import Scholasticism.Aquinas.FormsAndEnds

namespace Aquinas.DivineGoodness

/-- I.6.1 arg. 1 and ad 1. The marks in I.5.5 belong to the effect as
    received determinations. Their cause can give them without receiving
    its own measure from another. -/
theorem a_cause_can_give_the_marks_of_created_goodness_without_receiving_a_measure {E : Type}
    (g x : E) (good perfect form measure order : E → Prop) (causes measuredBy : E → E → Prop)
    (hx : good x) (perfection : ∀ y, good y → perfect y) (integrity : ∀ y, perfect y → form y)
    (determination : ∀ y, form y → measure y) (inclination : ∀ y, form y → order y)
    (origin : causes g x) (unmeasured : ∀ y, ¬ measuredBy g y) :
    (∃ y, causes g y ∧ measure y ∧ form y ∧ order y) ∧ ¬ ∃ y, measuredBy g y :=
  ⟨⟨x, origin, Aquinas.FormsAndEnds.the_three_marks_of_perfected_being_apply_to_it_under_the_account_of_goodness
    x good perfect form measure order hx perfection integrity determination inclination⟩,
    fun ⟨y, h⟩ => unmeasured y h⟩

/-- I.6.1 s.c. Lamentations applies goodness to the Lord in relation
    to the hoper and seeker. Taking such beneficence as a sign of
    goodness is the interpretive step from the testimony. -/
theorem the_beneficence_named_in_lamentations_supplies_a_witness_to_goodness {E : Type}
    (lord soul : E) (hopes seeks goodTo : E → E → Prop) (good : E → Prop)
    (response : hopes soul lord ∨ seeks soul lord)
    (lamentations : ∀ x, hopes x lord ∨ seeks x lord → goodTo lord x)
    (sign : ∀ x y, goodTo x y → good x) : goodTo lord soul ∧ good lord := by
  have h := lamentations soul response
  exact ⟨h, sign _ _ h⟩

/-- I.6.1 co. and ad 2. A natural appetite can reach a likeness of
    the first cause through an end determined by another intelligence.
    The inference to the subject's own knowledge of God then fails. -/
theorem natural_appetite_for_a_likeness_can_have_an_extrinsic_knower {E F : Type}
    (g x guide : E) (creature : E → Prop) (acts : E → E → Prop) (completion : E → F)
    (likeness : F → E → Prop) (desires knowsEnd : E → F → Prop) (knows directs : E → E → Prop)
    (first : ∀ y, creature y → acts g y) (agentLikeness : ∀ a y, acts a y → likeness (completion y) a)
    (appetite : ∀ y, creature y → desires y (completion y)) (natural : creature x)
    (guidance : directs guide x ∧ knowsEnd guide (completion x)) (unaware : ¬ knows x g) :
    (∃ f, desires x f ∧ likeness f g) ∧
    (∃ a, directs a x ∧ knowsEnd a (completion x)) ∧ ¬ knows x g := by
  have toward := Aquinas.Prima.first_cause_desired_in_its_likeness E F g creature acts completion
    likeness desires first agentLikeness appetite
  exact ⟨toward x natural, ⟨guide, guidance⟩, unaware⟩

/-- I.6.1 ad 2. Sensing a participated good and recognizing its first
    source are different cognitive achievements. Knowing God as such
    requires a rational creature on the stated account. -/
theorem sensing_a_participation_can_fall_short_of_recognizing_its_source {E F : Type}
    (animal g : E) (f : F) (perceives : E → F → Prop) (likeness : F → E → Prop)
    (recognizes : E → E → Prop) (rational : E → Prop)
    (sensation : perceives animal f) (participation : likeness f g)
    (scope : ∀ x, recognizes x g → rational x) (senseOnly : ¬ rational animal) :
    (∃ v, perceives animal v ∧ likeness v g) ∧ ¬ recognizes animal g :=
  ⟨⟨f, sensation, participation⟩, fun h => senseOnly (scope animal h)⟩

/-- I.6.2 arg. 1 and ad 1. A new comparison to a knower can obtain
    while the knowable object's intrinsic state stays the same. -/
theorem a_relative_description_can_vary_with_the_knower_at_fixed_intrinsic_state :
    ∃ (state : Bool → Unit) (knownBy : Bool → Unit → Prop),
      state false = state true ∧ (¬ ∃ k, knownBy false k) ∧ (∃ k, knownBy true k) := by
  refine ⟨fun _ => (), fun t _ => t = true, rfl, ?_, ⟨(), rfl⟩⟩
  rintro ⟨_, h⟩
  exact Bool.noConfusion h

/-- I.6.2 arg. 2 and ad 2. The account of the good as the desirable
    binds the object of an appetite. It need not make each good the
    object of the appetite of every subject. -/
theorem every_appetite_can_aim_at_a_good_without_every_good_being_sought_by_all :
    ∃ (seeks : Bool → Bool → Prop) (good : Bool → Prop),
      (∀ a x, seeks a x → good x) ∧ (∀ x, good x → ∃ a, seeks a x) ∧
      ¬ (∀ x, good x → ∀ a, seeks a x) := by
  refine ⟨Eq, fun _ => True, fun _ _ _ => True.intro, fun x _ => ⟨x, rfl⟩, ?_⟩
  intro all
  exact Bool.noConfusion (all true True.intro false)

/-- I.6.2 arg. 3 and ad 3. Excellence as the cause of the perfections
    of every genus yields a comparison even when no genus contains the
    cause. Two members of unrelated genera provide no such inference. -/
theorem comparison_by_causal_excess_requires_no_genus_containing_the_first_good {E F G : Type}
    (g x : E) (f : F) (creature : E → Prop) (has : E → F → Prop)
    (inGenus : E → G → Prop) (communicates exceeds : E → E → F → Prop)
    (source : ∀ y v, creature y → has y v → communicates g y v)
    (outside : ∀ k, ¬ inGenus g k)
    (eminence : ∀ a y v, communicates a y v → (¬ ∃ k, inGenus a k ∧ inGenus y k) → exceeds a y v)
    (subject : creature x) (perfection : has x f) :
    exceeds g x f ∧ ¬ ∃ k, inGenus g k ∧ inGenus x k := by
  have apart : ∀ y, creature y → ¬ ∃ k, inGenus g k ∧ inGenus y k :=
    fun _ _ ⟨k, h, _⟩ => outside k h
  have all := Aquinas.Prima.supreme_good_exceeds_created_modes E F g creature has communicates exceeds
    (fun a b => ∃ k, inGenus a k ∧ inGenus b k) source apart eminence
  exact ⟨all x f subject perfection, apart x subject⟩

/-- I.6.2 s.c. Augustine identifies the Trinity as the supreme good
    discerned by purified minds. The condition concerns vision of the
    good; failure to discern it does not revoke its surpassing goodness. -/
theorem failure_of_discernment_is_compatible_with_augustines_supreme_good {E : Type}
    (g mind : E) (above sees : E → E → Prop) (pure : E → Prop)
    (supremacy : ∀ y, y ≠ g → above g y) (augustine : ∃ y, pure y ∧ sees y g)
    (limited : ¬ sees mind g) :
    (∀ y, y ≠ g → above g y) ∧ ∃ y, pure y ∧ sees y g ∧ y ≠ mind := by
  obtain ⟨y, purified, vision⟩ := augustine
  exact ⟨supremacy, y, purified, vision, fun eq => limited (eq ▸ vision)⟩

/-- I.6.2 co. If the goods sought in effects come from the first agent,
    their mode in the cause follows from I.4.2. The example of solar
    heating illustrates a principle of communication already assumed. -/
theorem every_sought_created_perfection_is_precontained_in_the_first_cause_eminently {E F : Type}
    (g : E) (creature : E → Prop) (causes sharesOrder : E → E → Prop)
    (has sameMode eminent : E → F → Prop) (sought : F → Prop)
    (first : ∀ x, creature x → causes g x)
    (communication : ∀ a x f, causes a x → has x f → sameMode a f ∧ sharesOrder a x ∨ eminent a f)
    (transcendent : ∀ x, creature x → ¬ sharesOrder g x) :
    ∀ f, sought f → (∃ x, creature x ∧ has x f) → eminent g f ∧ sought f := by
  have higher := Aquinas.PerfectionAndParticipation.the_perfections_of_effects_preexist_eminently_in_a_nongeneric_first_cause
    g creature causes sharesOrder has sameMode eminent first communication transcendent
  exact fun f aim ⟨x, cx, hx⟩ => ⟨higher x f cx hx, aim⟩

/-- I.6.2 ad 2 and I.6.3 co. Essential goodness ascribed to God alone
    in Matthew is consistent with a creature possessing good. -/
theorem the_matthean_exclusive_leaves_room_for_a_creatures_received_good {E : Type}
    (g x : E) (subsistent essentialPowers ownEnd good : E → Prop)
    (being : subsistent g) (powers : essentialPowers g) (endInSelf : ownEnd g)
    (received : ∀ a, a ≠ g → ¬ subsistent a) (other : x ≠ g) (perfection : good x) :
    good x ∧ ¬ (subsistent x ∧ essentialPowers x ∧ ownEnd x) := by
  have unique := Aquinas.Prima.essential_goodness_is_unique E g subsistent essentialPowers ownEnd
    being powers endInSelf received
  exact ⟨perfection, fun whole => other ((unique x).mp whole)⟩

/-- I.6.3 arg. 1 and ad 1. A composite remains one in act despite
    being divisible in potency. Its intrinsic unity can coexist with a
    perfection still to be acquired. -/
theorem actual_indivision_can_coexist_with_potential_division_and_an_unreached_end {E F : Type}
    (x : E) (f : F) (divided divisible one : E → Prop) (due attained : E → F → Prop)
    (unity : ∀ y, one y ↔ ¬ divided y) (intact : ¬ divided x) (composite : divisible x)
    (needed : due x f) (missing : ¬ attained x f) :
    one x ∧ divisible x ∧ ¬ (∀ v, due x v → attained x v) :=
  ⟨(unity x).mpr intact, composite, fun all => missing (all f needed)⟩

/-- I.6.3 arg. 2 and ad 2. An act of existence can belong to a created
    subject and be sought by it without being identical to its essence. -/
theorem desiring_ones_own_received_act_cannot_establish_identity_with_essence {E F : Type}
    (x : E) (essence act : F) (desires receives : E → F → Prop)
    (desired : desires x act) (participates : receives x act)
    (receivedAct : ∀ f, receives x f → f ≠ essence) :
    (∃ f, desires x f ∧ receives x f) ∧ act ≠ essence :=
  ⟨⟨act, desired, participates⟩, receivedAct act participates⟩

/-- I.6.3 arg. 3 and ad 3. A received goodness may be called good as
    that by which a subject is good. It need not receive another such
    principle. I.5.5 supplies a terminating model of formal denomination. -/
theorem a_form_can_denominate_its_subject_without_needing_a_second_form :
    ∃ (byForm : Bool → Bool → Prop) (form : Bool),
      (∃ bearer, byForm bearer form) ∧ ¬ ∃ further, byForm form further := by
  obtain ⟨byForm, x, f, applies, stops⟩ :=
    Aquinas.FormsAndEnds.formal_denomination_can_terminate_without_an_infinite_sequence_of_bearers
  exact ⟨byForm, f, ⟨x, applies⟩, stops⟩

/-- I.6.3 s.c. Boethius's testimony introduces participation. The
    inference to goodness and its contrast with self-sufficiency uses
    the received character of what the subject participates in. -/
theorem boethian_participation_gives_goodness_with_a_received_ground {E F : Type}
    (g : E) (participates : E → F → Prop) (good essential : E → Prop)
    (boethius : ∀ x, x ≠ g → ∃ f, participates x f)
    (denomination : ∀ x f, participates x f → good x)
    (received : ∀ x f, participates x f → ¬ essential x) :
    ∀ x, x ≠ g → good x ∧ ¬ essential x := by
  intro x other
  obtain ⟨f, h⟩ := boethius x other
  exact ⟨denomination x f h, received x f h⟩

/-- I.6.3 co. In the example of fire, having the form and the qualities
    for its operation can precede reaching its natural place. Two stages
    suffice to distinguish its first and second perfections from its third. -/
theorem a_fire_with_its_operative_qualities_can_still_be_on_the_way_to_its_rest :
    ∃ (hasForm operative atRest : Bool → Prop),
      (∀ t, hasForm t ∧ operative t) ∧ ¬ atRest false ∧ atRest true :=
  ⟨fun _ => True, fun _ => True, fun t => t = true, fun _ => ⟨True.intro, True.intro⟩,
    Bool.noConfusion, rfl⟩

/-- I.6.4 arg. 1, arg. 2 and co. The same divine goodness is the
    exemplar, productive source and end of two distinct goods.
    Their individual forms of goodness can be numerically distinct. -/
theorem distinct_bearers_can_have_distinct_intrinsic_goods_from_one_exemplar_agent_and_end {E F : Type}
    (g a b : E) (creature : E → Prop) (form : E → F)
    (exemplifies fromAgent toward inherent : F → E → Prop)
    (source : ∀ x, creature x → exemplifies (form x) g ∧ fromAgent (form x) g ∧ toward (form x) g)
    (intrinsic : ∀ x, creature x → inherent (form x) x)
    (inOne : ∀ f x y, inherent f x → inherent f y → x = y)
    (ca : creature a) (cb : creature b) (different : a ≠ b) :
    ∃ f h, f ≠ h ∧ inherent f a ∧ inherent h b ∧
      (exemplifies f g ∧ fromAgent f g ∧ toward f g) ∧
      (exemplifies h g ∧ fromAgent h g ∧ toward h g) := by
  have all := Aquinas.Prima.one_source_many_intrinsic_goods E F g creature form exemplifies fromAgent toward inherent source intrinsic
  obtain ⟨f, fa, cf⟩ := all a ca
  obtain ⟨h, hb, ch⟩ := all b cb
  exact ⟨f, h, fun eq => different (inOne f a b fa (eq ▸ hb)), fa, hb, cf, ch⟩

/-- I.6.4 s.c. The parallel with proper existence concerns the
    formal ground in the bearer. Inherence leaves room for an
    efficient source distinct from the bearer. -/
theorem a_creatures_proper_act_and_formal_good_can_depend_on_another {E F : Type}
    (x g : E) (esse bonum : F) (inheres fromSource : F → E → Prop)
    (own : inheres esse x ∧ inheres bonum x) (cause : fromSource esse g ∧ fromSource bonum g)
    (distinct : g ≠ x) :
    (∃ f, inheres f x ∧ fromSource f g) ∧ ¬ (∀ f a, inheres f x → fromSource f a → a = x) :=
  ⟨⟨bonum, own.2, cause.2⟩, fun only => distinct (only esse g own.1 cause.1)⟩

/-- I.6.4 co. Being measured admits an external measure. The example
    of a relative denomination gives no rule that all absolute
    predicates must have external formal grounds. -/
theorem a_relative_denomination_can_have_an_external_measure_and_an_absolute_one_an_inherent_form :
    ∃ (locatedBy formedBy : Bool → Bool → Prop) (x : Bool),
      (∃ p, locatedBy x p ∧ p ≠ x) ∧ (∃ f, formedBy x f) ∧ (∀ f, formedBy x f → ¬ locatedBy x f) := by
  refine ⟨Ne, Eq, true, ⟨false, ?_, ?_⟩, ⟨true, rfl⟩, ?_⟩
  · decide
  · decide
  · exact fun _ eq ne => ne eq

/-- I.6.4 co. Existence of one first good imitated by every natural
    kind does not entail the reported Platonic thesis of a separately
    subsisting exemplar for each species. -/
theorem a_universal_exemplar_of_goodness_does_not_entail_a_separate_human_or_equine_species :
    ∃ (imitates : Bool → Unit → Prop) (separateSpecies : Bool → Unit → Prop),
      (∃ g, ∀ kind, imitates kind g) ∧ (∀ kind, ¬ ∃ f, separateSpecies kind f) :=
  ⟨fun _ _ => True, fun _ _ => False, ⟨(), fun _ => True.intro⟩, fun _ ⟨_, h⟩ => h⟩

/-- I.6.4 arg. 1. Removing the index to this or that good in Augustine’s
    exercise of consideration can direct two thoughts to one exemplar.
    This abstraction alone does not identify the goods in the bearers. -/
theorem attending_to_goodness_alone_can_preserve_one_exemplar_for_distinct_forms :
    ∃ (considers : Bool → Unit) (a b : Bool), a ≠ b ∧ considers a = considers b :=
  ⟨fun _ => (), true, false, by decide, rfl⟩

/-- I.6.4 arg. 2. In the Boethian argument the received good can both
    resemble the first principle and be directed to it as end. A
    dependent likeness supplies a distinct formal principle in the bearer. -/
theorem a_received_likeness_directed_to_the_first_good_retains_its_own_formal_role {E : Type}
    (x g f : E) (inheres dependsOn toward : E → E → Prop) (good : E → Prop)
    (form : inheres f x) (participation : dependsOn f g) (endward : toward x g)
    (asymmetric : ∀ a, ¬ dependsOn a a) (denomination : ∀ a y, inheres a y → good y) :
    good x ∧ toward x g ∧ ∃ h, h ≠ g ∧ inheres h x ∧ dependsOn h g :=
  ⟨denomination f x form, endward, f, fun eq => asymmetric g (eq ▸ participation), form, participation⟩

end Aquinas.DivineGoodness
