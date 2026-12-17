import Scholasticism.Aquinas.WealthAndHonor
import Scholasticism.Aquinas.Knowledge

namespace Aquinas.FameAndPower

/-- I-II.2.3 arg. 1 and ad 1. Being acknowledged before angels specifies
    the witnesses. The promised glory takes its origin from God. -/
theorem witnesses_to_the_promised_glory_do_not_determine_who_confers_it {P G : Type}
    (glory : G) (god : P) (source : G → P) (divine human angel : P → Prop) (sees : P → G → Prop)
    (promise : source glory = god) (creator : divine god) (distinct : ∀ p, divine p → ¬ human p)
    (public : ∃ p, angel p ∧ sees p glory) :
    ¬ human (source glory) ∧ ∃ p, angel p ∧ sees p glory := ⟨promise ▸ distinct god creator, public⟩

/-- I-II.2.3 arg. 2 and ad 2. Divide the report into the true and the
    false. A true report of an excellence takes its basis from that good.
    A false ascription of that very excellence lacks its subject matter. -/
theorem diffusion_of_a_report_does_not_make_the_report_the_source_of_excellence {G : Type}
    (report excellence : G) (trueReport hasGood : Prop) (grounds : G → G → Prop)
    (trueCase : trueReport → grounds excellence report)
    (falseCase : ¬ trueReport → ¬ hasGood) (depends : grounds report excellence → hasGood)
    (strict : ∀ x y, grounds x y → ¬ grounds y x) : ¬ grounds report excellence := by
  intro makes
  by_cases h : trueReport
  · exact strict _ _ (trueCase h) makes
  · exact falseCase h (depends makes)

/-- I-II.2.3 s.c. and co. A divine commendation is unfailing, whereas
    mistaken human commendation gives a counterexample to the identity. -/
theorem a_falsely_praised_person_separates_human_fame_from_divine_approval {P : Type}
    (public divine good : P → Prop) (error : ∃ p, public p ∧ ¬ good p)
    (unfailing : ∀ p, divine p → good p) :
    (¬ ∀ p, public p ↔ good p) ∧ ∃ p, public p ∧ ¬ divine p := by
  obtain ⟨p, famous, lacks⟩ := error
  exact ⟨Aquinas.MoralCandidates.fame_can_misidentify public good ⟨p, famous, lacks⟩,
    p, famous, fun h => lacks (unfailing p h)⟩

/-- I-II.2.3 co. The direction of dependence reverses between a true
    human report and the divine knowledge of a willed creaturely good.
    The qualification on divine causation comes from I.14.8. -/
theorem a_human_report_receives_its_measure_from_the_good_divine_knowledge_produces {E F : Type}
    (effect reported : E → Prop) (plan : E → F) (known : F → Prop)
    (produces chosen : F → E → Prop) (measures : E → E → Prop) (subject account : E)
    (art : ∀ x, effect x → known (plan x)) (decision : ∀ x, effect x → chosen (plan x) x)
    (execution : ∀ f x, known f → chosen f x → produces f x)
    (actual : effect subject) (truthful : reported account)
    (reception : reported account → measures subject account)
    (asymmetry : ∀ x y, measures x y → ¬ measures y x) :
    (∃ f, known f ∧ chosen f subject ∧ produces f subject) ∧
    measures subject account ∧ ¬ measures account subject := by
  have fromGood := reception truthful
  exact ⟨Aquinas.Prima.productive_knowledge_requires_determination_by_will E F
    effect plan produces chosen known art decision execution subject actual,
    fromGood, asymmetry _ _ fromGood⟩

/-- I-II.2.3 arg. 3 and ad 3. A favorable history of fame can continue
    indefinitely in one course and be interrupted by rumor in another. -/
theorem an_enduring_reputation_can_still_lack_necessary_stability :
    ∃ fame : Bool → Nat → Prop, (∀ t, fame true t) ∧ fame false 0 ∧
      (∀ t, ¬ fame false (t+1)) ∧ ¬ (∀ w t, fame w t) :=
  ⟨fun w t => w = true ∨ t = 0, fun _ => Or.inl rfl, Or.inr rfl,
    fun _ => by simp, fun h => by simpa using h false 1⟩

/-- I-II.2.4 arg. 1 and ad 1. A ruler can resemble divine power under
    one description yet admit a use which divine goodness excludes. -/
theorem likeness_in_power_alone_leaves_open_unlikeness_in_its_exercise {P A : Type}
    (god ruler : P) (hasPower : P → Prop) (canUse : P → A → Prop) (bad : A → Prop)
    (divine : hasPower god) (human : hasPower ruler) (goodness : ∀ a, canUse god a → ¬ bad a)
    (misuse : ∃ a, canUse ruler a ∧ bad a) :
    (hasPower ruler ∧ hasPower god) ∧ ∃ a, canUse ruler a ∧ ¬ canUse god a := by
  obtain ⟨a, permitted, harmful⟩ := misuse
  exact ⟨⟨human, divine⟩, a, permitted, fun h => goodness a h harmful⟩

/-- I-II.2.4 arg. 2 and ad 2. Either kind of rule has a public effect.
    Extending its reach to many can multiply its harm as well as its good. -/
theorem the_scope_of_rule_can_extend_benefit_and_harm_to_the_same_people {P A : Type}
    (subject : P → Prop) (a b : A) (goodRule badRule : A → Prop) (helps harms : A → P → Prop)
    (just : goodRule a) (abuse : badRule b) (benefit : ∀ x p, goodRule x → subject p → helps x p)
    (damage : ∀ x p, badRule x → subject p → harms x p) :
    ∀ p, subject p → helps a p ∧ harms b p := fun p h => ⟨benefit a p just h, damage b p abuse h⟩

/-- I-II.2.4 arg. 3 and ad 3. Freedom from an impediment can be a
    condition for good exercise while failing to bring the end with it. -/
theorem escaping_servitude_can_remove_an_obstacle_and_leave_good_rule_unrealized :
    ∃ (free usesWell happy : Nat → Prop),
      (∀ p, usesWell p → free p) ∧ (∃ p, ¬ free p ∧ ¬ usesWell p) ∧
      (∃ p, usesWell p ∧ happy p) ∧ (∃ p, free p ∧ ¬ usesWell p ∧ ¬ happy p) := by
  refine ⟨fun p => p ≠ 0, fun p => p = 1, fun p => p = 1, ?_, ?_, ?_, ?_⟩
  · rintro p rfl
    decide
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, by decide, by decide, by decide⟩

/-- I-II.2.4 s.c. An armed guard can accompany someone whose fear
    remains. Holding power consequently fails to imply secure enjoyment. -/
theorem the_guarded_rulers_fear_defeats_a_claim_to_complete_security {P : Type}
    (p : P) (power guarded afraid perfect : P → Prop)
    (rules : power p) (guards : guarded p) (fears : afraid p) (secure : ∀ x, perfect x → ¬ afraid x) :
    guarded p ∧ ¬ (∀ x, power x → perfect x) :=
  ⟨guards, fun all => secure p (all p rules) fears⟩

/-- I-II.2.4 co., two local arguments. Capacity originates exercise,
    whose end lies beyond that origin. Its possible bad exercise
    independently excludes identity with the perfect human good. -/
theorem power_fails_the_tests_of_finality_and_good_exercise_independently {G A : Type}
    (power last : G) (directed : G → G → Prop) (issues : G → A → Prop) (bad : A → Prop)
    (principle : ∃ x, directed power x) (misuse : ∃ a, issues power a ∧ bad a)
    (perfect : ∀ a, issues last a → ¬ bad a) :
    ¬ Aquinas.MoralCandidates.Final directed power ∧ power ≠ last := by
  obtain ⟨x, further⟩ := principle
  exact ⟨fun final => final x further, Aquinas.MoralCandidates.power_admits_misuse issues bad power last misuse perfect⟩

/-- I-II.2.4 co., four general tests. The witnesses for moral evil,
    lack of a necessary good, and injurious effects can belong to
    different people. The fourth test concerns the candidate's origin. -/
theorem each_of_four_tests_for_external_goods_can_exclude_a_candidate {P G : Type}
    (x h : G) (possesses : P → G → Prop) (evil lacks : P → Prop)
    (injures : G → P → Prop) (dependsOnFortune : G → Prop)
    (moral : ∀ p, possesses p h → ¬ evil p) (sufficient : ∀ p, possesses p h → ¬ lacks p)
    (harmless : ∀ p, ¬ injures h p) (inward : ¬ dependsOnFortune h) :
    ((∃ p, possesses p x ∧ evil p) → x ≠ h) ∧
    ((∃ p, possesses p x ∧ lacks p) → x ≠ h) ∧
    ((∃ p, injures x p) → x ≠ h) ∧ (dependsOnFortune x → x ≠ h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨p, has, defect⟩ eq
    exact moral p (eq ▸ has) defect
  · rintro ⟨p, has, need⟩ eq
    exact sufficient p (eq ▸ has) need
  · rintro ⟨p, injury⟩ eq
    exact harmless p (eq ▸ injury)
  · exact fun exterior eq => inward (eq ▸ exterior)

end Aquinas.FameAndPower
