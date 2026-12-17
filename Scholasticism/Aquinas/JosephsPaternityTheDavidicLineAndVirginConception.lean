import Scholasticism.Aquinas.TertiaMotherAndAnnunciation

namespace Aquinas.JosephsPaternityTheDavidicLineAndVirginConception

/-- III.28.1, arg. 1. Luke 2 calls Joseph father. The objection takes the title always to report generation. That restriction is the premise needed to infer loss of virginity from Luke’s wording. -/
theorem lukes_use_of_father_excludes_virgin_conception_only_on_a_restricted_sense_of_paternity
    {P : Type}
    (calledFather begot : P → Prop)
    (joseph : P)
    (virginal : Prop)
    (luke : calledFather joseph)
    (narrow : ∀ p, calledFather p → begot p)
    (conflict : begot joseph → ¬ virginal) :
    ¬ virginal := conflict (narrow _ luke)

/-- III.28.1, ad 1. Aquinas gives Bede’s public supposition and an Augustinian argument from marriage. Even an adoptive father is a father without begetting the child. An actual marital bond to the child’s mother yields an additional ground for calling Joseph father. -/
theorem an_adoptive_father_already_refutes_the_restriction_of_all_paternity_to_begetting
    {P : Type}
    (calledFather begot adopts marriedToMother : P → Prop)
    (adoptive joseph : P)
    (adoption : adopts adoptive ∧ ¬ begot adoptive)
    (civil : ∀ p, adopts p → calledFather p)
    (marriage : marriedToMother joseph)
    (household : ∀ p, marriedToMother p → calledFather p) :
    calledFather joseph ∧ ¬ (∀ p, calledFather p → begot p) := ⟨household _ marriage,fun all => adoption.2 (all _ (civil _ adoption.1))⟩

/-- III.28.1, arg. 2. The objector treats the route through Joseph in Matthew as indispensable evidence. If an inference through that route required generation by Joseph and its evidence were conceded, paternal generation would follow. -/
theorem the_objection_to_matthews_genealogy_requires_joseph_to_be_the_only_possible_conduit_of_descent
    {P : Type}
    (davidic paternalRoute : P → Prop)
    (jesus : P)
    (validByJoseph : Prop)
    (matthew : validByJoseph)
    (exclusive : validByJoseph → paternalRoute jesus)
    (descent : ∀ p, paternalRoute p → davidic p) :
    paternalRoute jesus ∧ davidic jesus := ⟨exclusive matthew,descent _ (exclusive matthew)⟩

/-- III.28.1, ad 2. Jerome and Augustine say both spouses were of David’s family. Matthew’s written line ends with Joseph. Descent transmitted through Mary can establish the child’s Davidic origin while leaving the written genealogical convention intact. -/
theorem a_davidic_mother_can_transmit_descent_to_her_child_without_a_second_descent_through_joseph
    {P : Type}
    (davidic listed : P → Prop)
    (mother : P → P → Prop)
    (mary joseph jesus : P)
    (spouses : davidic mary ∧ davidic joseph)
    (genealogy : listed joseph)
    (nativity : mother mary jesus)
    (inherited : ∀ p c, davidic p → mother p c → davidic c) :
    (listed joseph ∧ davidic joseph) ∧ davidic jesus := ⟨⟨genealogy,spouses.2⟩,inherited _ _ spouses.1 nativity⟩

/-- III.28.1, arg. 3. The objection reads Galatians 4:4 through a customary use of woman as one who has known a man. Its conclusion depends on choosing that sense for Paul’s use. -/
theorem pauls_word_woman_implies_prior_relations_only_if_its_customary_narrow_sense_governs_the_verse
    {P : Type}
    (calledWoman hasKnownMan virgin : P → Prop)
    (mary : P)
    (paul : calledWoman mary)
    (construal : ∀ p, calledWoman p → hasKnownMan p)
    (exclusion : ∀ p, hasKnownMan p → ¬ virgin p) :
    ¬ virgin mary := exclusion _ (construal _ paul)

/-- III.28.1, ad 3. Aquinas transcribes the gloss’s explanation that woman can designate a female person. Peter Lombard’s longer Pauline gloss illustrates this use with Eve in Genesis 2:22. The counterexample defeats the universal narrowing premise and leaves Paul’s designation of Mary intact. -/
theorem the_glosss_example_of_eve_refutes_the_rule_that_the_biblical_word_woman_requires_prior_relations
    {P : Type}
    (calledWoman female hasKnownMan : P → Prop)
    (eve mary : P)
    (genesis : female eve ∧ ¬ hasKnownMan eve)
    (hebrewUsage : ∀ p, female p → calledWoman p)
    (paul : female mary) :
    calledWoman mary ∧ ¬ (∀ p, calledWoman p → hasKnownMan p) := ⟨hebrewUsage _ paul,fun narrow => genesis.2 (narrow _ (hebrewUsage _ genesis.1))⟩

/-- III.28.1, arg. 4. The objection extends the specification of a natural movement by its end into a claim that the species of the child determines a single manner of its generation. Given the latter premise, comparison with another human birth yields the usual manner. -/
theorem taking_the_species_of_a_child_to_specify_its_only_mode_of_origin_identifies_the_two_modes
    {P S M : Type}
    (kind : P → S)
    (mode : P → M)
    (ordinary jesus : P)
    (human : kind jesus = kind ordinary)
    (fixed : ∀ x y, kind x = kind y → mode x = mode y) :
    mode jesus = mode ordinary := fixed _ _ human

/-- III.28.1, ad 4. Aquinas invokes Adam’s formation from earth to qualify the rule by its domain. A divinely produced human and a naturally generated human may share a species while differing in the manner of origin. -/
theorem adam_supplies_an_internal_counterexample_to_extending_one_natural_mode_of_origin_to_every_human
    {P S M : Type}
    (kind : P → S)
    (mode : P → M)
    (earth ordinary : M)
    (adam other : P)
    (human : kind adam = kind other)
    (origins : mode adam = earth ∧ mode other = ordinary)
    (different : earth ≠ ordinary) :
    ¬ (∀ x y, kind x = kind y → mode x = mode y) := fun all => different (origins.1.symm.trans ((all _ _ human).trans origins.2))

/-- III.28.1, arg. 5. The objection reasons from a natural form’s requirement of its matter to the necessity of both parental contributions. Its conclusion requires counting the male contribution as necessary matter, in addition to accepting the form–matter principle. -/
theorem treating_the_usual_agent_as_indispensable_persisting_matter_changes_the_claim_about_human_form
    {B : Type}
    (human adequate bothContributions : B → Prop)
    (body : B)
    (nature : human body)
    (matter : ∀ b, human b → adequate b)
    (identification : ∀ b, adequate b → bothContributions b) :
    bothContributions body := identification _ (matter _ nature)

/-- III.28.1, ad 5. Aquinas answers first using Aristotle’s distinction between active cause and material contribution. His second answer allows the opponent’s account of matter and distinguishes what natural agency can transform from what divine agency can transform. This proof concerns the latter conditional argument, within the metaphysics of the text. -/
theorem the_absence_of_a_customary_agent_does_not_establish_the_absence_of_what_a_form_requires
    {M : Type}
    (supplied adequateNaturally transformable acceptedMatter : M → Prop)
    (maternal : M)
    (provided : supplied maternal ∧ ¬ adequateNaturally maternal)
    (power : ∀ m, supplied m → transformable m)
    (form : ∀ m, transformable m → acceptedMatter m) :
    acceptedMatter maternal ∧ ¬ (∀ m, acceptedMatter m → adequateNaturally m) := by
  have fit := form _ (power _ provided.1)
  exact ⟨fit,fun all => provided.2 (all _ fit)⟩

/-- III.28.1, s. c.. The contrary cites Isaiah 7:14. The reference of the prediction to Mary and its fulfillment in Christ are the exegetical premises of the inference from this text to a virginal conception. -/
theorem isaiahs_prediction_supports_the_confession_once_the_referent_and_fulfillment_are_specified
    {P : Type}
    (foretold conceivedAsVirgin : P → Prop)
    (subject mary : P)
    (oracle : foretold subject)
    (interpretation : subject = mary)
    (fulfillment : ∀ p, foretold p → conceivedAsVirgin p) :
    conceivedAsVirgin mary := interpretation ▸ fulfillment subject oracle

end Aquinas.JosephsPaternityTheDavidicLineAndVirginConception
