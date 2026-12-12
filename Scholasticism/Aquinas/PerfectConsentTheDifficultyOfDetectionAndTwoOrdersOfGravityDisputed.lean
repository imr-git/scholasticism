import Scholasticism.Aquinas.TheArduousGoodGregorysFourSpeciesAndBernardsTwelveDegreesDisputed

namespace Aquinas.PerfectConsentTheDifficultyOfDetectionAndTwoOrdersOfGravityDisputed

/-- II-II.162.5, arg. 1. The objection applies the name universal fault from a gloss on Psalm 7 to every individual offense. Its inference depends on universal actual participation in fully formed pride. -/
theorem the_psalm_gloss_would_make_every_fault_grave_only_if_every_fault_had_fully_formed_pride
    {A : Type}
    (fault completePride grave : A → Prop)
    (extension : ∀ a, fault a → completePride a)
    (gravity : ∀ a, completePride a → grave a) :
    ∀ a, fault a → grave a := fun a h => gravity a (extension a h)

/-- II-II.162.5, arg. 2. The objection looks for conflict with divine honor or a neighbor’s advantage in the excellence sought. An act may benefit a neighbor materially while violating the order of divine love in the end chosen. -/
theorem a_desirable_excellence_can_benefit_a_neighbor_even_when_the_mode_of_seeking_it_opposes_divine_order
    {A : Type}
    (benefitsNeighbor refusesRule accordsWithDivineLove : A → Prop)
    (act : A)
    (useful : benefitsNeighbor act)
    (refusal : refusesRule act)
    (obligation : ∀ a, accordsWithDivineLove a → ¬ refusesRule a) :
    ∃ a, benefitsNeighbor a ∧ ¬ accordsWithDivineLove a := ⟨act,useful,fun h => obligation act h refusal⟩

/-- II-II.162.5, arg. 3. The objection treats Gregory’s example of someone puffed up by spiritual virtues as evidence of compatibility. A possible misuse does not establish that practicing the virtue as such produces pride. -/
theorem the_fact_that_a_good_work_can_become_an_occasion_for_pride_does_not_make_pride_an_effect_proper_to_virtue
    {A : Type}
    (good occasion proud : A → Prop)
    (modest proudOfGood : A)
    (humbleAct : good modest ∧ ¬ proud modest)
    (possibleOccasion : good proudOfGood ∧ occasion proudOfGood ∧ proud proudOfGood) :
    (∃ a, good a ∧ occasion a ∧ proud a) ∧ ¬ (∀ a, good a → proud a) := ⟨⟨proudOfGood,possibleOccasion⟩,fun h => humbleAct.2 (h modest humbleAct.1)⟩

/-- II-II.162.5, s. c.. Gregory calls pride characteristic of the reprobate. The inference needs the theological premise that this fault is a ground of condemnation and the claim that a merely venial fault is insufficient. A visible sign on its own would not establish that attribution. -/
theorem gregorys_language_of_a_sign_supports_gravity_when_the_case_is_attributed_to_pride_itself
    {A : Type}
    (condemnedFor merelyVenial : A → Prop)
    (pride : A)
    (interpretation : condemnedFor pride)
    (limit : ∀ a, merelyVenial a → ¬ condemnedFor a) :
    ¬ merelyVenial pride := fun h => limit pride h interpretation

theorem possible_influence_over_each_kind_is_compatible_with_a_nonproud_occasion :
    ∃ prideIn : Bool → Bool → Prop,
      (∀ kind, ∃ occasion, prideIn kind occasion) ∧ ¬ (∀ kind occasion, prideIn kind occasion) :=
  Aquinas.PrideAndItsCausality.possible_pride_in_every_kind_does_not_make_every_instance_proud

/-- II-II.162.5, ad 2. Aquinas ascribes opposition to love of God to completed pride as such. Some cases also include wrongful self-preference regarding a neighbor. Its absence leaves the former ground in place. -/
theorem a_refusal_of_divine_rule_and_injury_to_a_neighbor_have_different_conditions
    {A : Type}
    (completePride refusesRule outranksNeighbor : A → Prop)
    (hiddenAct publicAct : A)
    (privateCase : completePride hiddenAct ∧ ¬ outranksNeighbor hiddenAct)
    (comparison : completePride publicAct ∧ outranksNeighbor publicAct)
    (refusal : ∀ a, completePride a → refusesRule a) :
    (∃ a, refusesRule a ∧ ¬ outranksNeighbor a) ∧ (∃ b, refusesRule b ∧ outranksNeighbor b) := ⟨⟨hiddenAct,refusal hiddenAct privateCase.1,privateCase.2⟩,⟨publicAct,refusal publicAct comparison.1,comparison.2⟩⟩

/-- II-II.162.5, ad 3. Aquinas even admits pride in humility. The earlier example of two good acts distinguishes an instance of misuse from a rule making pride the effect of the good as such. -/
theorem one_persons_pride_in_humility_can_be_an_incidental_consequence_without_humility_as_its_proper_cause
    {A : Type}
    (good occasion proud : A → Prop)
    (modest ostentatious : A)
    (humbleAct : good modest ∧ ¬ proud modest)
    (misuse : good ostentatious ∧ occasion ostentatious ∧ proud ostentatious) :
    (∃ a, good a ∧ occasion a ∧ proud a) ∧ ¬ (∀ a, good a → proud a) := the_fact_that_a_good_work_can_become_an_occasion_for_pride_does_not_make_pride_an_effect_proper_to_virtue good occasion proud modest ostentatious humbleAct misuse

/-- II-II.162.6, arg. 1. Augustine’s rule describes pride lurking even in good works. The objector treats this difficulty like the strength of a passion. A risk which is initially unnoticed can arise without overpowering pressure. -/
theorem difficulty_of_noticing_pride_in_a_good_work_does_not_show_an_overpowering_impulse
    {A : Type}
    (hardToNotice intense : A → Prop)
    (motive : A)
    (hidden : hardToNotice motive)
    (quiet : ¬ intense motive) :
    ¬ (∀ a, hardToNotice a → intense a) := fun h => quiet (h motive hidden)

/-- II-II.162.6, arg. 2. The objection ranks by the goods opposed, recalling humility’s lesser rank. The comparison settles the conclusion only under a transfer from this ordering to the ordering by direct aversion. -/
theorem ranking_faults_by_their_opposed_virtues_requires_the_same_measure_as_the_comparison_of_gravity
    {V : Type}
    (greaterByObject greaterByAversion : V → V → Prop)
    (other pride : V)
    (objectRank : greaterByObject other pride) :
    (∀ x y, greaterByObject x y → greaterByAversion x y) → greaterByAversion other pride := fun transfer => transfer other pride objectRank

/-- II-II.162.6, arg. 3. Romans 1 supplies the pattern of a later permitted fall. The order of events alone gives no ordering of gravity unless every later condition permitted in response is at least as grave. -/
theorem the_inference_from_punishment_to_a_graver_subsequent_fault_requires_a_rule_about_relative_gravity
    {A : Type}
    (permittedAfter atLeastAsGrave : A → A → Prop)
    (first later : A)
    (history : permittedAfter later first) :
    (∀ a b, permittedAfter a b → atLeastAsGrave a b) → atLeastAsGrave later first := fun transfer => transfer later first history

/-- II-II.162.6, s. c.. The contrary cites the gloss on Psalm 118. The body supplies the aspect under which it reads the superlative, direct aversion from divine order. The earlier implication under that criterion applies. -/
theorem the_glosss_ranking_of_pride_is_compatible_with_reserving_it_to_the_formal_measure_of_aversion
    {A : Type}
    (directAversion formallyGrave : A → Prop)
    (pride : A)
    (character : directAversion pride)
    (criterion : ∀ a, directAversion a → formallyGrave a) :
    ∃ a, directAversion a ∧ formallyGrave a := Aquinas.PrideAndItsCausality.the_rank_assigned_to_pride_depends_on_aversion_as_a_formal_principle directAversion formallyGrave pride character criterion

/-- II-II.162.6, ad 1. The reply distinguishes the vehemence of temptation from its hidden onset. Applying article 5 to a movement before discernment and consent shows why that movement lacks the gravest imputation. -/
theorem a_movement_hidden_before_discernment_lacks_deliberate_contempt_when_rational_consent_is_absent
    {A : Type}
    (movement consent contempt : A → Prop)
    (impulse : A)
    (early : movement impulse)
    (unnoticed : ¬ consent impulse)
    (responsibility : ∀ a, contempt a → consent a) :
    ∃ a, movement a ∧ ¬ contempt a := Aquinas.PrideAndItsCausality.an_unconsented_proud_movement_lacks_a_condition_of_deliberate_contempt movement consent contempt impulse early unnoticed responsibility

/-- II-II.162.6, ad 2. Aquinas compares unbelief arising from contempt with unbelief through ignorance or weakness. Keeping its material description constant leaves room for different measures of aversion. -/
theorem cases_of_the_same_material_offense_can_differ_in_gravity_when_one_proceeds_from_contempt
    {A M : Type}
    (material : A → M)
    (contempt ignorant : A)
    (greaterAversion : A → A → Prop)
    (matter : material contempt = material ignorant)
    (contrast : greaterAversion contempt ignorant)
    (irreflexive : ∀ x, ¬ greaterAversion x x) :
    ∃ a b, a ≠ b ∧ material a = material b ∧ greaterAversion a b := ⟨contempt,ignorant,fun eq => irreflexive ignorant (eq ▸ contrast),matter,contrast⟩

theorem a_later_fault_can_be_less_grave_yet_more_manifest_than_the_pride_it_exposes :
    ∃ gravity visibility : Bool → Nat, gravity false < gravity true ∧ visibility true < visibility false :=
  ⟨fun proud => if proud then 2 else 1, fun proud => if proud then 1 else 2, by decide⟩

end Aquinas.PerfectConsentTheDifficultyOfDetectionAndTwoOrdersOfGravityDisputed
