import Scholasticism.Aquinas.ReportedOmensAndTheEndsOfAllocationDisputed
import Scholasticism.Aquinas.ObservanceAndCausalGrounds

namespace Aquinas.GiftsInstructionAndTheCausalPowersOfThingsDisputed

/-- II-II.96.1, arg. 1. The objection combines prayer and fasting with the end of acquiring knowledge. It needs permission for the manner in which these acts are expected to produce that end. -/
theorem a_good_end_and_an_independently_permissible_act_do_not_exhaust_the_moral_description_of_the_means
    {A : Type}
    (independentlyPermitted goodRemoteEnd dueMeans : A → Prop)
    (observance : A)
    (kind : independentlyPermitted observance)
    (aim : goodRemoteEnd observance)
    (missing : ¬ dueMeans observance) :
    ¬ (∀ a, independentlyPermitted a → goodRemoteEnd a → dueMeans a) := fun h => missing (h observance kind aim)

/-- II-II.96.1, arg. 2. The objection adduces Daniel 1. From an observance and a gift in the same case it would infer an efficacy for similar observances. A second instance without the gift rules out that entailment. -/
theorem the_gift_in_daniel_does_not_turn_a_shared_case_of_abstinence_into_a_repeatable_guarantee_of_knowledge
    {P : Type}
    (observesAbstinence receivesKnowledge : P → Prop)
    (youths imitator : P)
    (daniel : observesAbstinence youths ∧ receivesKnowledge youths)
    (shared : observesAbstinence imitator)
    (contrast : ¬ receivesKnowledge imitator) :
    receivesKnowledge youths ∧ ¬ (∀ p, observesAbstinence p → receivesKnowledge p) := ⟨daniel.2, fun h => contrast (h imitator shared)⟩

/-- II-II.96.1, arg. 3. The objector distinguishes necessary truths from contingent future acts. An inference to authority would require possession of truths in the former domain to suffice for authorized reliance. -/
theorem a_sources_possession_of_knowledge_does_not_itself_authorize_reliance_on_that_source
    {P : Type}
    (knowsNecessaryTruth maySeekGuidanceFrom : P → Prop)
    (source : P)
    (knowledge : knowsNecessaryTruth source)
    (unauthorized : ¬ maySeekGuidanceFrom source) :
    ¬ (∀ p, knowsNecessaryTruth p → maySeekGuidanceFrom p) := fun h => unauthorized (h source knowledge)

/-- II-II.96.1, s. c.. The contrary invokes Deuteronomy 18. Its classification depends on a theological attribution of an agreement to the practices in question, alongside the separate normative prohibition. -/
theorem the_contrary_applies_the_prohibition_of_inquiry_by_a_particular_kind_of_alliance
    {A : Type}
    (attributedAlliance forbidden : A → Prop)
    (practice : A)
    (attribution : attributedAlliance practice)
    (deuteronomy : ∀ a, attributedAlliance a → forbidden a) :
    forbidden practice := deuteronomy practice attribution

/-- II-II.96.1, ad 1. The reply specifies the intended object as acquisition in a certain manner. A good epistemic end can coexist with the absence of suitability in the means actually chosen. -/
theorem a_good_end_does_not_make_an_improper_means_a_good_way_of_acquiring_knowledge
    {A : Type}
    (seeksKnowledge fittingMeans goodAcquisition : A → Prop)
    (prescribedPractice : A)
    (aim : seeksKnowledge prescribedPractice)
    (defect : ¬ fittingMeans prescribedPractice)
    (norm : ∀ a, goodAcquisition a → fittingMeans a) :
    seeksKnowledge prescribedPractice ∧ ¬ goodAcquisition prescribedPractice := ⟨aim, fun h => defect (norm prescribedPractice h)⟩

/-- II-II.96.1, ad 2. The reply reads Daniel’s abstaining youths as obeying the law. Distinguishing their obedience and the reported gift from an automatic efficacy of the physical action limits the comparison with the alleged art. -/
theorem aquinas_attributes_the_gift_to_the_youths_obedience_rather_than_to_an_automatic_property_of_the_diet
    {A : Type}
    (observedInObedience followedByGift automaticCause : A → Prop)
    (danielsAbstention : A)
    (law : observedInObedience danielsAbstention)
    (narration : followedByGift danielsAbstention)
    (giftFree : ¬ automaticCause danielsAbstention) :
    (observedInObedience danielsAbstention ∧ followedByGift danielsAbstention) ∧ ¬ (∀ a, observedInObedience a → followedByGift a → automaticCause a) := ⟨⟨law, narration⟩, fun h => giftFree (h danielsAbstention law narration)⟩

/-- II-II.96.1, ad 3. The reply identifies two concerns and retains the objection to the source even for necessary truths. The fact that the proposed source knows the answer leaves open a restriction on the relation. -/
theorem an_objection_to_the_kind_of_association_can_survive_even_where_a_proposed_informant_knows_the_answer
    {A : Type}
    (sourceKnows prohibitedAssociation permissibleInquiry : A → Prop)
    (approach : A)
    (capacity : sourceKnows approach)
    (relation : prohibitedAssociation approach)
    (norm : ∀ a, prohibitedAssociation a → ¬ permissibleInquiry a) :
    sourceKnows approach ∧ ¬ permissibleInquiry approach := ⟨capacity, norm approach relation⟩

/-- II-II.96.2, arg. 1. The objection appeals to effects whose cause its observers cannot explain. An observed natural power and the observer’s incomplete explanation are logically compatible. -/
theorem lack_of_an_explanation_for_a_power_does_not_entail_the_absence_of_a_natural_effect
    {C E : Type}
    (hasNaturalPower mechanismExplained : C → E → Prop)
    (cause : C)
    (effect : E)
    (natural : hasNaturalPower cause effect)
    (notExplained : ¬ mechanismExplained cause effect) :
    ¬ (∀ c e, hasNaturalPower c e → mechanismExplained c e) := fun h => notExplained (h cause effect natural)

/-- II-II.96.2, arg. 2. The objection extends a power attributed to bodies under celestial influence to artificial images as such. Such a transfer would require the arrangement itself to share the power of its natural material. -/
theorem the_material_of_an_artifact_and_its_arrangement_as_a_sign_need_not_have_the_same_powers
    {A : Type}
    (materialHasPower arrangementHasPower : A → Prop)
    (artifact : A)
    (material : materialHasPower artifact)
    (distinction : ¬ arrangementHasPower artifact) :
    ¬ (∀ a, materialHasPower a → arrangementHasPower a) := fun h => distinction (h artifact material)

/-- II-II.96.2, arg. 3. The objection infers lawful use from the divine source of power. That conclusion would need a premise granting the human agent authority over the particular use. -/
theorem deriving_a_power_from_god_does_not_confer_on_every_person_the_right_to_employ_it
    {P : Type}
    (hasDerivativePower licensedForUse : P → Prop)
    (agent : P)
    (derivation : hasDerivativePower agent)
    (noDelegation : ¬ licensedForUse agent) :
    ¬ (∀ p, hasDerivativePower p → licensedForUse p) := fun h => noDelegation (h agent derivation)

/-- II-II.96.2, s. c.. The contrary cites Christian Doctrine. On the particular classification Augustine assigns, naming something as a remedy cannot alone confer the status claimed for it. -/
theorem augustine_identifies_a_class_of_sign_based_observances_rejected_under_the_claim_of_remedy
    {A : Type}
    (advertisedAsRemedy rejectedObservance : A → Prop)
    (purportedRemedy : A)
    (claim : advertisedAsRemedy purportedRemedy)
    (augustine : rejectedObservance purportedRemedy) :
    ¬ (∀ a, advertisedAsRemedy a → ¬ rejectedObservance a) := fun h => h purportedRemedy claim augustine

/-- II-II.96.2, ad 1. Aquinas allows the use of natural things within their powers. The earlier causal theorem proves the positive case, while the reply separately discusses an added mark without such a power. -/
theorem a_natural_thing_may_be_used_as_a_cause_for_an_effect_within_its_own_power
    {C E : Type}
    (hasPower mayUseAsCause : C → E → Prop)
    (means : C)
    (effect : E)
    (proper : hasPower means effect)
    (legitimate : ∀ c e, hasPower c e → mayUseAsCause c e) :
    ∃ c, hasPower c effect ∧ mayUseAsCause c effect := Aquinas.ObservanceAndCausalGrounds.using_a_natural_cause_for_its_proper_effect_differs_from_arbitrary_signification hasPower mayUseAsCause means effect proper legitimate

/-- II-II.96.2, ad 2. Aquinas distinguishes the natural body from the arrangement conceived by the maker. Under the metaphysical premises of his reply, the former may retain an active power that the latter does not supply as a sign. -/
theorem an_effect_due_to_a_material_does_not_by_itself_belong_to_the_figure_as_a_figure
    {A : Type}
    (dueToMaterial dueToSymbolicFigure : A → Prop)
    (effect : A)
    (matter : dueToMaterial effect)
    (figure : ¬ dueToSymbolicFigure effect) :
    ∃ a, dueToMaterial a ∧ ¬ dueToSymbolicFigure a := ⟨effect, matter, figure⟩

/-- II-II.96.2, ad 3. Aquinas affirms divine authority over spirits while denying a general human title to enlist them. From the former account of dominion one cannot infer unrestricted delegation to another agent. -/
theorem divine_dominion_and_a_human_delegation_have_different_scopes_in_aquinass_account
    {P : Type}
    (hasUnrestrictedTitle : P → Prop)
    (god human : P)
    (dominion : hasUnrestrictedTitle god)
    (limit : ¬ hasUnrestrictedTitle human) :
    god ≠ human ∧ ¬ (∀ p, hasUnrestrictedTitle p) := ⟨fun h => limit (h ▸ dominion), fun h => limit (h human)⟩

end Aquinas.GiftsInstructionAndTheCausalPowersOfThingsDisputed
