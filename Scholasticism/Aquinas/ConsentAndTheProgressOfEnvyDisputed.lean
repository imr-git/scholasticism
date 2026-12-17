import Scholasticism.Aquinas.ComparisonEmulationAndEnvyDisputed

namespace Aquinas.ConsentAndTheProgressOfEnvyDisputed

/-- II-II.36.3, arg. 1. The objection locates sorrow in the sensitive appetite and cites Augustine for the requirement of reason in mortal sin. The inference applies to the case confined to sense. -/
theorem the_objectors_appeal_to_augustine_excludes_mortal_fault_for_a_movement_confined_to_sense
    {A : Type}
    (limitedToSense rationalConsent mortal : A → Prop)
    (initialSorrow : A)
    (sensitive : limitedToSense initialSorrow)
    (confined : ∀ a, limitedToSense a → ¬ rationalConsent a)
    (augustine : ∀ a, mortal a → rationalConsent a) :
    ¬ mortal initialSorrow := fun h => confined initialSorrow sensitive (augustine initialSorrow h)

/-- II-II.36.3, arg. 2. The infant in the Confessions exhibits a jealous reaction without the exercise of reason. A counterexample refutes the universal claim that every such movement is mortal. -/
theorem augustines_observation_of_a_nursing_child_counts_against_an_unrestricted_claim_about_every_envious_movement
    {A : Type}
    (jealousMovement mortal : A → Prop)
    (infantsReaction : A)
    (confessions : jealousMovement infantsReaction)
    (infancy : ¬ mortal infantsReaction) :
    ¬ (∀ a, jealousMovement a → mortal a) := fun h => infancy (h infantsReaction confessions)

/-- II-II.36.3, arg. 3. The objection treats Aristotelian indignation as the sole contrary of envy and invokes the requirement that mortal faults oppose a virtue. -/
theorem the_objection_from_nemesis_requires_the_opposition_to_a_passion_to_exhaust_every_other_opposition
    {A : Type}
    (mortal opposedToVirtue opposedToNemesis : A → Prop)
    (envy : A)
    (aristotle : opposedToNemesis envy)
    (exhaustive : ∀ a, opposedToNemesis a → ¬ opposedToVirtue a)
    (condition : ∀ a, mortal a → opposedToVirtue a) :
    ¬ mortal envy := fun h => exhaustive envy aristotle (condition envy h)

/-- II-II.36.3, s. c.. Job 5 supplies the language of death through envy. The opposing argument infers mortal fault by adding a spiritual interpretation of that death. -/
theorem the_opposing_argument_reads_the_death_of_the_little_one_in_job_in_a_spiritual_sense
    {A : Type}
    (causesSpiritualDeath mortal : A → Prop)
    (envy : A)
    (readingOfJob : causesSpiritualDeath envy)
    (criterion : ∀ a, causesSpiritualDeath a → mortal a) :
    mortal envy := criterion envy readingOfJob

/-- II-II.36.3, ad 1. The reply applies the preceding question’s general analysis of an imperfect first movement to an occurrence of sorrow over another’s good. -/
theorem the_sensible_beginning_of_envious_sorrow_is_incomplete_under_the_criterion_of_rational_consent
    {A : Type}
    (grieves consents completeEnvy : A → Prop)
    (movement : A)
    (initial : grieves movement)
    (limit : ¬ consents movement)
    (complete : ∀ a, completeEnvy a → consents a) :
    grieves movement ∧ ¬ completeEnvy movement := Aquinas.CharityAndAcedia.the_first_movement_of_reluctance_can_lack_consent grieves consents completeEnvy movement initial limit complete

/-- II-II.36.3, ad 2. Aquinas explicitly refers to the preceding reply. The infant lacks the use of reason and therefore the consent required for a completed human act of envy. -/
theorem the_childs_movement_falls_under_the_preceding_reply_when_the_use_of_reason_is_absent
    {A : Type}
    (grieves usesReason consents completeEnvy : A → Prop)
    (childhood : A)
    (confessions : grieves childhood)
    (infancy : ¬ usesReason childhood)
    (faculty : ∀ a, consents a → usesReason a)
    (completion : ∀ a, completeEnvy a → consents a) :
    grieves childhood ∧ ¬ completeEnvy childhood := the_sensible_beginning_of_envious_sorrow_is_incomplete_under_the_criterion_of_rational_consent grieves consents completeEnvy childhood confessions (fun h => infancy (faculty childhood h)) completion

/-- II-II.36.3, ad 3. Aquinas opposes envy directly to mercy by the good or evil of the neighbor and distinguishes a further comparison with indignation by the standing of the recipient. -/
theorem the_principal_objects_of_misericordia_and_envy_differ_even_when_the_sorrow_is_for_the_same_neighbor
    {A G : Type}
    (primaryObject : A → G)
    (envy mercy : A)
    (neighborsGain neighborsMisery : G)
    (enviesGood : primaryObject envy = neighborsGain)
    (pitiesMisery : primaryObject mercy = neighborsMisery)
    (difference : neighborsGain ≠ neighborsMisery) :
    envy ≠ mercy := fun h => difference (enviesGood.symm.trans ((congrArg primaryObject h).trans pitiesMisery))

/-- II-II.36.4, arg. 1. The objector makes being produced by another vice incompatible with being a capital vice, then invokes desire for honor as a source of envy. -/
theorem the_objection_from_vainglory_excludes_being_both_a_daughter_and_a_source
    {V : Type}
    (generates : V → V → Prop)
    (capital : V → Prop)
    (vainglory envy : V)
    (birth : generates vainglory envy)
    (exclusive : ∀ x y, generates x y → ¬ capital y) :
    ¬ capital envy := exclusive vainglory envy birth

/-- II-II.36.4, arg. 2. The objector treats capital vices as lighter than their offspring and reads Gregory’s severe description as giving envy maximal gravity. -/
theorem the_objection_from_gregorys_description_compares_gravity_where_the_definition_requires_a_source_of_acts
    {V : Type}
    (worse : V → V → Prop)
    (capital : V → Prop)
    (envy : V)
    (comparativePremise : ∀ v, capital v → ∃ w, worse w v)
    (superlativeReading : ∀ v, ¬ worse v envy) :
    ¬ capital envy := fun h => let ⟨w, hw⟩ := comparativePremise envy h; superlativeReading w hw

/-- II-II.36.4, arg. 3. The objection identifies a sorrow listed by Gregory with the generating vice itself and uses the distinction of source and offspring. -/
theorem identifying_grief_over_prosperity_with_envy_would_keep_it_from_being_a_distinct_daughter
    {V : Type}
    (daughter : V → V → Prop)
    (envy griefAtProsperity : V)
    (identification : griefAtProsperity = envy)
    (properOffspring : ∀ x y, daughter x y → x ≠ y) :
    ¬ daughter envy griefAtProsperity := fun h => properOffspring envy griefAtProsperity h identification.symm

/-- II-II.36.4, s. c.. Gregory treats envy as capital and lists five daughters. The citation alone suffices for the stated existential claim about a source with offspring. -/
theorem gregorys_listing_of_envy_and_its_offspring_gives_the_opposing_authority_an_instance
    {V : Type}
    (capital : V → Prop)
    (produces : V → V → Prop)
    (envy hatred : V)
    (designation : capital envy)
    (genealogy : produces envy hatred) :
    ∃ v, capital v ∧ (∃ w, produces v w) := ⟨envy, designation, hatred, genealogy⟩

/-- II-II.36.4, ad 1. Aquinas describes vainglory producing envy and envy motivating another act. These two relations can coexist in one intermediate term. -/
theorem a_middle_term_in_the_genealogy_of_vices_can_both_be_produced_and_act_as_a_source
    {V A : Type}
    (produces : V → V → Prop)
    (weighsDown : V → Prop)
    (seeksEscape : A → V → Prop)
    (motivates : V → A → Prop)
    (vainglory envy : V)
    (act : A)
    (origin : produces vainglory envy)
    (burden : weighsDown envy)
    (choice : seeksEscape act envy)
    (endReason : ∀ v a, weighsDown v → seeksEscape a v → motivates v a) :
    produces vainglory envy ∧ (∃ a, motivates envy a) := ⟨origin, Aquinas.CharityAndEnvy.envy_can_generate_actions_aimed_at_escaping_its_sorrow weighsDown seeksEscape motivates envy act burden choice endReason⟩

/-- II-II.36.4, ad 2. The reply distinguishes the special case of envy at the increase of grace itself from the more general comparison with another person’s good. -/
theorem a_grave_specific_case_of_envy_does_not_make_every_instance_envy_at_the_work_of_grace
    {A : Type}
    (resentsNeighborsGood resentsGrowthOfGrace graveInThisWay : A → Prop)
    (spiritualEnvy ordinaryRivalry : A)
    (special : resentsGrowthOfGrace spiritualEnvy)
    (gravity : ∀ a, resentsGrowthOfGrace a → graveInThisWay a)
    (ordinary : resentsNeighborsGood ordinaryRivalry)
    (limitedObject : ¬ resentsGrowthOfGrace ordinaryRivalry) :
    graveInThisWay spiritualEnvy ∧ ¬ (∀ a, resentsNeighborsGood a → resentsGrowthOfGrace a) := ⟨gravity spiritualEnvy special, fun h => limitedObject (h ordinaryRivalry ordinary)⟩

inductive EnviousResponse where
  | whispering | detraction | rejoicingAtAdversity | griefAtProsperity | hatred
  deriving DecidableEq

inductive Phase where
  | beginning | intermediate | endPoint
  deriving DecidableEq

def phase : EnviousResponse → Phase
  | .whispering | .detraction => .beginning
  | .rejoicingAtAdversity | .griefAtProsperity => .intermediate
  | .hatred => .endPoint

/-- II-II.36.4, ad 3. Aquinas divides the attempt to diminish a neighbor’s standing into its beginning, intermediate outcome, and end. Private and manifest attacks begin the process, success and frustration distinguish intermediate responses, and hatred terminates it. -/
theorem the_five_daughters_of_envy_separate_into_two_beginnings_two_intermediate_outcomes_and_one_end (r : EnviousResponse) :
    (phase r = .beginning ↔ r = .whispering ∨ r = .detraction) ∧
    (phase r = .intermediate ↔ r = .rejoicingAtAdversity ∨ r = .griefAtProsperity) ∧
    (phase r = .endPoint ↔ r = .hatred) := by
  cases r <;> simp [phase]

end Aquinas.ConsentAndTheProgressOfEnvyDisputed
