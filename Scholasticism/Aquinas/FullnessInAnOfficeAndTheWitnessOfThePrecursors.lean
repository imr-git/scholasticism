import Scholasticism.Aquinas.HabitualDisorderActualFaultAndTheSwordOfSimeon

namespace Aquinas.FullnessInAnOfficeAndTheWitnessOfThePrecursors

/-- III.27.5, arg. 1. John 1 identifies Christ as full of grace and truth. Applying this as an exclusion of a fullness in Mary imports the premise that every instance of fullness is proper to the only Son. -/
theorem johns_attribution_of_fullness_to_the_only_begotten_excludes_other_fullness_if_every_use_implies_his_unique_privilege
    {P : Type}
    (christ mary : P)
    (fullness : P → Prop)
    (gospel : fullness christ)
    (privilege : ∀ p q, fullness p → fullness q → p = q)
    (persons : mary ≠ christ) :
    ¬ fullness mary := fun h => persons (privilege mary christ h gospel)

/-- III.27.5, ad 1. Christ’s fullness extends to all recipients in John 1. Mary receives and bears the one from whom they receive. The mediating description in the reply depends on these different relations. -/
theorem grace_received_by_all_from_christ_and_the_mothers_bearing_of_its_source_have_different_causal_roles
    {P : Type}
    (mary christ : P)
    (bears receives : P → P → Prop)
    (recipient : P → Prop)
    (carriesSourceFor : P → P → Prop)
    (birth : bears mary christ)
    (source : ∀ p, recipient p → receives p christ)
    (mediation : ∀ m c p, bears m c → receives p c → carriesSourceFor m p) :
    ∀ p, recipient p → receives p christ ∧ carriesSourceFor mary p := fun p r => ⟨source p r,mediation mary christ p birth (source p r)⟩

/-- III.27.5, arg. 2. Aquinas’s objector adduces the Spirit’s advent and glorification as further gifts. The argument identifies the prior perfection with a terminal completeness. -/
theorem a_later_increase_disproves_earlier_fullness_if_the_sense_of_perfection_in_question_precludes_any_later_addition
    {S : Type}
    (sanctification conception : S)
    (complete : S → Prop)
    (increases : S → S → Prop)
    (later : increases sanctification conception)
    (terminal : ∀ s t, complete s → ¬ increases s t) :
    ¬ complete sanctification := fun h => terminal sanctification conception h later

/-- III.27.5, ad 2. Aquinas compares disposition, form and end. Grace prepares for motherhood, Christ’s presence brings a further confirmation, and glory perfects fruition. Distinct acquisitions keep the first perfection from collapsing the sequence. -/
theorem perfection_of_disposition_can_precede_perfection_of_presence_and_of_fruition_in_three_distinct_stages
    {S : Type}
    (initial conception glory : S)
    (prepared confirmed enjoys : S → Prop)
    (sanctification : prepared initial ∧ ¬ confirmed initial)
    (incarnation : confirmed conception ∧ ¬ enjoys conception)
    (finalGood : enjoys glory)
    (retained : ∀ s, enjoys s → confirmed s) :
    (prepared initial ∧ confirmed conception ∧ enjoys glory) ∧ initial ≠ conception ∧ conception ≠ glory ∧ initial ≠ glory := ⟨⟨sanctification.1,incarnation.1,finalGood⟩,fun e => sanctification.2 (e ▸ incarnation.1),fun e => incarnation.2 (e ▸ finalGood),fun e => sanctification.2 (e ▸ retained glory finalGood)⟩

/-- III.27.5, arg. 3. The objector treats the absence of recorded teaching as absence of use and appeals to divine purposiveness to exclude an idle gift. This states the teaching branch of the argument. -/
theorem the_objection_from_gifts_never_used_requires_that_the_only_use_of_wisdom_be_public_teaching
    {P : Type}
    (mary : P)
    (wisdom usesWisdom teaches : P → Prop)
    (recordReading : ¬ teaches mary)
    (purpose : ∀ p, wisdom p → usesWisdom p)
    (monopoly : ∀ p, usesWisdom p → teaches p) :
    ¬ wisdom mary := fun h => recordReading (monopoly mary (purpose mary h))

/-- III.27.5, ad 3. Aquinas adduces inward contemplation as a use of wisdom and the Magnificat as an exercise of prophecy. The absence of the public teaching he assigns to a different office leaves those exercises available. -/
theorem pondering_the_words_provides_a_use_of_wisdom_and_the_magnificat_a_use_of_prophecy_in_aquinass_reading_of_luke
    {P : Type}
    (mary : P)
    (ponders sings contemplates prophesies publiclyTeaches : P → Prop)
    (luke : ponders mary ∧ sings mary)
    (wisdom : ∀ p, ponders p → contemplates p)
    (canticle : ∀ p, sings p → prophesies p)
    (attribution : ¬ publiclyTeaches mary) :
    (contemplates mary ∧ prophesies mary) ∧ ¬ (∀ p, contemplates p → publiclyTeaches p) := by
  have h := wisdom mary luke.1
  exact ⟨⟨h,canticle mary luke.2⟩,fun all => attribution (all mary h)⟩

/-- III.27.5, s. c.. The angelic greeting identifies Mary. The sermon received under Jerome distinguishes the fullness in her from goods distributed by parts to others. The proof states what follows under that exegesis. -/
theorem the_greeting_in_luke_and_the_assumption_sermons_comparison_support_a_fullness_beyond_the_partial_gifts_in_the_comparison
    {P : Type}
    (mary other : P)
    (greeted hasFullness receivesByParts : P → Prop)
    (luke : greeted mary)
    (sermon : ∀ p, greeted p → hasFullness p)
    (comparison : receivesByParts other)
    (contrast : ∀ p, receivesByParts p → ¬ hasFullness p) :
    (hasFullness mary ∧ ¬ hasFullness other) ∧ mary ≠ other := by
  have h := sermon mary luke
  have c := contrast other comparison
  exact ⟨⟨h,c⟩,fun e => c (e ▸ h)⟩

/-- III.27.6, arg. 1. The first objection treats preparation for divine motherhood as the sole possible purpose of prenatal sanctification. Uniqueness then transfers from vocation to the gift. -/
theorem unique_motherhood_excludes_other_prenatal_sanctifications_only_if_the_gift_has_no_other_end
    {P : Type}
    (mary : P)
    (prenatal mother : P → Prop)
    (properOffice : ∀ p, mother p → p = mary)
    (solePurpose : ∀ p, prenatal p → mother p) :
    ∀ p, prenatal p → p = mary := fun p h => properOffice p (solePurpose p h)

/-- III.27.6, ad 1. Aquinas distinguishes the maternal vocation from the precursor’s. On the earlier preparation argument actual fault is excluded in Mary. The protection ascribed to John and Jeremiah from mortal fault remains compatible with their receiving another extent of the gift. -/
theorem a_more_comprehensive_protection_in_the_mother_does_not_exclude_a_prenatal_grace_in_the_precursor
    {P : Type}
    (mary precursor : P)
    (chosen fitting actual mortal prenatal : P → Prop)
    (election : chosen mary)
    (preparation : ∀ p, chosen p → fitting p)
    (dignity : ∀ p, fitting p → ¬ actual p)
    (gravity : ∀ p, mortal p → actual p)
    (prophet : prenatal precursor ∧ ¬ mortal precursor)
    (roles : precursor ≠ mary) :
    (¬ actual mary ∧ ¬ mortal mary) ∧ (prenatal precursor ∧ ¬ mortal precursor) ∧ ¬ (∀ p, prenatal p → p = mary) := by
  have mother := Aquinas.Tertia.the_preparation_for_divine_motherhood_excludes_actual_fault_in_the_proposed_account P mary chosen fitting actual election preparation dignity
  exact ⟨⟨mother,fun h => mother (gravity mary h)⟩,prophet,fun all => roles (all precursor prophet.1)⟩

/-- III.27.6, arg. 2. The promises to David and Abraham, Isaiah’s prophecy and the apostles’ companionship supply instances of nearness. The objector needs the gift to increase uniformly with this measure together with its absence in the closer instance. -/
theorem the_absence_of_a_report_for_ancestors_or_apostles_weighs_against_the_prophets_only_on_an_unqualified_scale_of_nearness
    {P : Type}
    (other prophet : P)
    (closer : P → P → Prop)
    (receives : P → Prop)
    (comparison : closer other prophet)
    (silenceAsAbsence : ¬ receives other)
    (transfer : ∀ p q, closer p q → receives q → receives p) :
    ¬ receives prophet := fun h => silenceAsAbsence (transfer other prophet comparison h)

/-- III.27.6, ad 2. Jeremiah figures the Passion and John prepares for baptism. These comparisons have a specific respect, while a different saint can be nearer in ancestry or companionship. -/
theorem the_forerunners_preeminence_in_figuring_sanctification_can_coexist_with_another_persons_closer_historical_relation
    {P R : Type}
    (other prophet : P)
    (historical typological : R)
    (closer : R → P → P → Prop)
    (history : closer historical other prophet)
    (figure : closer typological prophet other)
    (asymmetric : ∀ r p q, closer r p q → ¬ closer r q p) :
    (closer historical other prophet ∧ closer typological prophet other) ∧ historical ≠ typological := ⟨⟨history,figure⟩,fun e => asymmetric typological prophet other figure (e ▸ history)⟩

/-- III.27.6, arg. 3. The objection compares Job’s congenital compassion with the two prenatal texts. Since Job’s words do not require a conclusion of infused virtue, the same would follow of the prophets if the warrants were equivalent. -/
theorem jobs_testimony_would_equal_the_two_prophetic_witnesses_if_every_birth_text_had_equal_force_for_infusion
    {W : Type}
    (job prophet : W)
    (requiresInfusion : W → Prop)
    (jobCase : ¬ requiresInfusion job)
    (sameWarrant : requiresInfusion prophet ↔ requiresInfusion job) :
    ¬ requiresInfusion prophet := fun h => jobCase (sameWarrant.mp h)

/-- III.27.6, ad 3. Job describes compassion accompanying him from infancy. A reading under which a natural disposition suffices for that conduct can satisfy the testimony without establishing the infusion of a virtue at that stage. -/
theorem jobs_mention_of_compassion_from_the_womb_can_be_satisfied_by_a_natural_inclination_to_the_act
    {C : Type}
    (childhood : C)
    (natural tendsToAid satisfiesText infused : C → Prop)
    (temperament : natural childhood)
    (inclination : ∀ c, natural c → tendsToAid c)
    (testimony : ∀ c, tendsToAid c → satisfiesText c)
    (caseWithoutInfusion : ¬ infused childhood) :
    (satisfiesText childhood ∧ ¬ infused childhood) ∧ ¬ (∀ c, satisfiesText c → infused c) := by
  have h := testimony childhood (inclination childhood temperament)
  exact ⟨⟨h,caseWithoutInfusion⟩,fun all => caseWithoutInfusion (all childhood h)⟩

/-- III.27.6, s. c.. Jeremiah expressly locates sanctification before birth, whereas Luke’s promise speaks of being filled with the Spirit while in the womb. The transfer from the latter wording to sanctification is separately exposed. -/
theorem the_prophecies_distinguish_jeremiahs_express_sanctification_and_johns_promised_fullness_of_the_spirit
    {P : Type}
    (jeremiah john : P)
    (expresslySanctified promisedSpirit prenatalGrace : P → Prop)
    (jeremiahText : expresslySanctified jeremiah)
    (luke : promisedSpirit john)
    (firstReading : ∀ p, expresslySanctified p → prenatalGrace p)
    (secondReading : ∀ p, promisedSpirit p → prenatalGrace p) :
    (expresslySanctified jeremiah ∧ prenatalGrace jeremiah) ∧ (promisedSpirit john ∧ prenatalGrace john) := ⟨⟨jeremiahText,firstReading jeremiah jeremiahText⟩,luke,secondReading john luke⟩

end Aquinas.FullnessInAnOfficeAndTheWitnessOfThePrecursors
