import Scholasticism.Aquinas.TheBearerAndTerminusOfBirthAndItsTwoMeasures

namespace Aquinas.LivingGenerationAndTheTitleMotherOfGod

/-- III.35.3, arg. 1. The objector proposes wood and a bench as the test of the thesis that providing material as such suffices for maternity. Under the thesis the wood would count as a mother, contrary to the accepted case. -/
theorem material_origin_alone_would_make_the_material_of_an_artifact_its_mother
    {P : Type}
    (timber bench : P)
    (madeFrom motherOf : P → P → Prop)
    (material : madeFrom bench timber)
    (artifact : ¬ motherOf timber bench) :
    ¬ (∀ product material, madeFrom product material → motherOf material product) := fun universal => artifact (universal _ _ material)

/-- III.35.3, ad 1. Aquinas restricts parental relations to the generation of living things. An artifact and an infant can each have material supplied, but only the latter satisfies the additional condition. The artifact does not furnish a counterexample to maternity so restricted. -/
theorem restricting_maternity_to_living_generation_keeps_bodily_maternity_and_the_origin_of_an_artifact_distinct
    {P : Type}
    (mary child timber bench : P)
    (supplies livingGeneration motherOf : P → P → Prop)
    (body : supplies mary child ∧ livingGeneration mary child)
    (wood : supplies timber bench ∧ ¬ livingGeneration timber bench)
    (sufficient : ∀ m c, supplies m c → livingGeneration m c → motherOf m c)
    (requiresLiving : ∀ m c, motherOf m c → livingGeneration m c) :
    (motherOf mary child ∧ ¬ motherOf timber bench) ∧ ¬ (∀ m c, supplies m c → motherOf m c) := by
  have noMother : ¬ motherOf timber bench := fun h => wood.2 (requiresLiving _ _ h)
  exact ⟨⟨sufficient _ _ body.1 body.2,noMother⟩,fun all => noMother (all _ _ wood.1)⟩

/-- III.35.3, arg. 2. The objection draws on Eve’s origin from Adam without his being her father. That example excludes a rule from extraordinary origin alone to filiation. To exclude maternity in Mary it would also need to claim that all such origins exclude filiation. -/
theorem the_generation_of_eve_from_adam_shows_an_extraordinary_origin_is_insufficient_alone_to_establish_parental_filiation
    {P : Type}
    (adam eve : P)
    (extraordinaryFrom childOf : P → P → Prop)
    (genesis : extraordinaryFrom eve adam)
    (kinship : ¬ childOf eve adam) :
    ¬ (∀ child parent, extraordinaryFrom child parent → childOf child parent) := fun all => kinship (all _ _ genesis)

/-- III.35.3, ad 2. Aquinas cites Damascene on the ordinary maternal origin and the extraordinary principle in this event. The established distinction from III.33.4 permits both qualifications of one event, while maternity is assessed by the contribution from the mother. -/
theorem a_natural_maternal_contribution_and_an_extraordinary_principal_agent_jointly_account_for_the_mode_of_this_birth
    {E : Type}
    (birth : E)
    (maternal divine extraordinary realMaternity : E → Prop)
    (material : maternal birth)
    (agency : divine birth)
    (miracle : ∀ e, divine e → extraordinary e)
    (relation : ∀ e, maternal e → realMaternity e) :
    realMaternity birth ∧ extraordinary birth := by
  have both := Aquinas.Tertia.a_natural_material_contribution_is_compatible_with_supernatural_principal_agency E birth maternal divine extraordinary material agency miracle
  exact ⟨relation _ both.1,both.2⟩

/-- III.35.3, arg. 3. The objector takes a feature of its physiology as indispensable for maternity and invokes Damascene’s account of formation by the Spirit. The negative conclusion depends on the alleged universal requirement. -/
theorem if_a_particular_mode_of_generation_were_required_for_every_mother_its_absence_would_exclude_mary
    {P : Type}
    (mary : P)
    (mother providesSeed : P → Prop)
    (necessity : ∀ p, mother p → providesSeed p)
    (extraordinary : ¬ providesSeed mary) :
    ¬ mother mary := fun m => extraordinary (necessity _ m)

/-- III.35.3, ad 3. In Aquinas’s historical account the disputed physiological condition is unnecessary to conception. Where the accepted bodily origin suffices for maternity its conjunction with absence of that further condition disproves the requirement. -/
theorem a_maternal_origin_sufficient_in_the_source_account_can_be_realized_without_the_additional_condition_proposed_by_the_objection
    {P : Type}
    (mary : P)
    (maternalOrigin allegedCondition mother : P → Prop)
    (origin : maternalOrigin mary)
    (ordinary : ∀ p, maternalOrigin p → mother p)
    (absent : ¬ allegedCondition mary) :
    mother mary ∧ ¬ (∀ p, mother p → allegedCondition p) := ⟨ordinary _ origin,fun all => absent (all _ (ordinary _ origin))⟩

/-- III.35.3, s. c.. Matthew 1:18 names Mary in the description of Jesus’s mother and of the woman betrothed to Joseph. Reading the two descriptions with one referent yields the conjunction. -/
theorem matthews_designation_of_jesuss_mother_identifies_the_mother_with_mary_who_is_betrothed_to_joseph
    {P : Type}
    (mary jesus joseph namedMother : P)
    (motherOf betrothedTo : P → P → Prop)
    (matthew : motherOf namedMother jesus)
    (name : namedMother = mary)
    (espousal : betrothedTo mary joseph) :
    ∃ p, motherOf p jesus ∧ betrothedTo p joseph := ⟨mary,name ▸ matthew,espousal⟩

/-- III.35.4, arg. 1. The objection finds the titles mother of Christ and mother of the child in Matthew and asks for the exact wording mother of God. Its negative conclusion requires that a valid theological designation occur as an express formula. -/
theorem an_exact_wording_test_for_every_valid_title_would_exclude_a_title_not_found_verbatim_in_scripture
    {N : Type}
    (title : N)
    (expresslyWritten warranted : N → Prop)
    (literal : ∀ n, warranted n → expresslyWritten n)
    (absence : ¬ expresslyWritten title) :
    ¬ warranted title := fun justified => absence (literal _ justified)

/-- III.35.4, ad 1. Matthew identifies the mother of Jesus and 1 John 5:20 supplies the divine predication in Aquinas’s reading. The two assertions have one subject, so there exists someone truly God whose mother she is. The derivation exhibits the entailment Aquinas sets against the exact-wording test. -/
theorem matthew_on_jesuss_mother_and_john_on_the_true_god_yield_the_title_even_without_the_derived_formula_in_either_premise
    {P : Type}
    (mary jesus word : P)
    (motherOf : P → P → Prop)
    (trulyGod : P → Prop)
    (matthew : motherOf mary jesus)
    (identity : jesus = word)
    (john : trulyGod word) :
    ∃ p, trulyGod p ∧ motherOf mary p := ⟨word,john,Aquinas.Tertia.a_maternal_relation_transfers_across_identity_of_the_person_named P mary jesus word motherOf matthew identity⟩

/-- III.35.4, arg. 2. The objection moves from the divine nature lacking an origin in the Virgin to a denial concerning the divine person. The missing premise makes maternity the origin of everything by which that person is designated. -/
theorem if_maternity_to_a_person_required_giving_origin_to_every_nature_of_that_person_the_ungenerated_divinity_would_exclude_the_title
    {P N : Type}
    (mary son : P)
    (divinity : N)
    (motherOf : P → P → Prop)
    (hasNature supplies : P → N → Prop)
    (divine : hasNature son divinity)
    (unborn : ¬ supplies mary divinity)
    (universal : ∀ m p n, motherOf m p → hasNature p n → supplies m n) :
    ¬ motherOf mary son := fun m => unborn (universal _ _ _ m divine)

/-- III.35.4, ad 2. Cyril takes the human mother to be mother of the one born with soul and body together. Aquinas applies this predication to the one Word born according to the flesh while expressly excluding the derivation of divinity from Mary. -/
theorem cyrils_body_and_soul_analogy_bears_on_predicating_birth_of_a_person_without_deriving_every_constituent_from_the_mother
    {P N : Type}
    (mary word : P)
    (humanity divinity : N)
    (motherOf : P → P → Prop)
    (borneAccordingTo fromMother : P → N → Prop)
    (birth : borneAccordingTo word humanity)
    (subject : ∀ p, borneAccordingTo p humanity → motherOf mary p)
    (eternal : ¬ fromMother word divinity) :
    (motherOf mary word ∧ ¬ fromMother word divinity) ∧ ¬ (∀ p, motherOf mary p → fromMother p divinity) := ⟨⟨subject _ birth,eternal⟩,fun all => eternal (all _ (subject _ birth))⟩

/-- III.35.4, arg. 3. The objection treats mother of God as mother of every person of whom God is truly predicated. On that reading true divinity of the Father would force the unintended maternity. The step needing examination is the universal distribution. -/
theorem a_common_predicate_does_not_determine_one_referent_if_it_is_distributed_over_every_person_in_the_maternal_proposition
    {P : Type}
    (mary father : P)
    (divine : P → Prop)
    (motherOf : P → P → Prop)
    (godhead : divine father)
    (exclusion : ¬ motherOf mary father) :
    ¬ (∀ p, divine p → motherOf mary p) := fun universal => exclusion (universal _ godhead)

/-- III.35.4, ad 3. Aquinas uses personal supposition of a common name. True maternal predication of the incarnate Son supplies an existential statement, and the equally divine Father supplies a counterinstance to the corresponding universal statement. -/
theorem the_name_common_to_three_can_designate_the_son_here_while_the_maternal_predicate_fails_of_the_father
    {P : Type}
    (mary son father : P)
    (divine : P → Prop)
    (motherOf : P → P → Prop)
    (incarnate : divine son ∧ motherOf mary son)
    (fatherhood : divine father ∧ ¬ motherOf mary father) :
    (∃ p, divine p ∧ motherOf mary p) ∧ ¬ (∀ p, divine p → motherOf mary p) := ⟨⟨son,incarnate⟩,fun all => fatherhood.2 (all _ fatherhood.1)⟩

/-- III.35.4, s. c.. Cyril’s first anathema combines the true divinity of Emmanuel with the Word made flesh being born of the Virgin. Under the maternal meaning of bodily bearing, the designation follows of that one person. -/
theorem cyrils_first_anathema_connects_emmanuels_divinity_and_the_virgins_bodily_bearing_of_the_word
    {P : Type}
    (mary emmanuel : P)
    (trulyGod : P → Prop)
    (bearsInFlesh motherOf : P → P → Prop)
    (confession : trulyGod emmanuel)
    (flesh : bearsInFlesh mary emmanuel)
    (relation : ∀ m p, bearsInFlesh m p → motherOf m p) :
    ∃ p, trulyGod p ∧ motherOf mary p := ⟨emmanuel,confession,relation _ _ flesh⟩

end Aquinas.LivingGenerationAndTheTitleMotherOfGod
