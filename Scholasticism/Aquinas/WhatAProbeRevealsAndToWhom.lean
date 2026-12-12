import Scholasticism.Aquinas.TheAssailantsPurposeAndTheJusticeOfPermission

namespace Aquinas.Prima

/-- ST I. 114.2, arg. 1 Testing Abraham. -/
theorem abrahams_trial_refutes_an_exclusive_agent_claim_only_if_testing_is_taken_in_its_common_sense
    (Agent : Type)
    (god devil : Agent)
    (tests aimsAtSin : Agent → Prop)
    (genesis : tests god)
    (distinction : god ≠ devil)
    (divineAim : ¬ aimsAtSin god)
    : (∃ a, tests a ∧ a ≠ devil ∧ ¬ aimsAtSin a) ∧ ¬ (∀ a, tests a → a = devil) := by
  exact ⟨⟨god,genesis,distinction,divineAim⟩,fun all => distinction (all _ genesis)⟩

/-- ST I. 114.2, arg. 2 The extent of the alleged knowledge. -/
theorem knowing_every_observed_act_leaves_the_test_of_an_unobserved_disposition_open
    (Fact : Type)
    (outward inward : Fact)
    (observable known : Fact → Prop)
    (seen : observable outward)
    (notice : ∀ f, observable f → known f)
    (hidden : ¬ known inward)
    : (known outward ∧ ¬ observable inward ∧ outward ≠ inward) ∧ ¬ (∀ f, known f) := by
  have h := notice _ seen
  exact ⟨⟨h,fun s => hidden (notice _ s),fun eq => hidden (eq ▸ h)⟩,fun all => hidden (all _)⟩

/-- ST I. 114.2, arg. 3 The agent who opens a way to sin. -/
theorem a_path_to_a_voluntary_fault_can_be_opened_without_the_power_to_complete_the_fault_by_compulsion
    (Episode : Type)
    (proposal : Episode)
    (suggested compelled consents : Episode → Prop)
    (trial : suggested proposal)
    (refusal : ¬ consents proposal)
    (necessity : ∀ e, compelled e → consents e)
    : (suggested proposal ∧ ¬ compelled proposal) ∧ ¬ (∀ e, suggested e → consents e) := by
  exact ⟨⟨trial,fun c => refusal (necessity _ c)⟩,fun rule => refusal (rule _ trial)⟩

/-- ST I. 114.2, s. c. The two agents in First Thessalonians. -/
theorem pauls_sending_someone_to_learn_and_the_tempters_attempt_to_deceive_have_different_ulterior_ends_with_regard_to_the_same_people
    (Agent : Type)
    (paul tempter : Agent)
    (seeksNews deceives : Agent → Prop)
    (inquiry : seeksNews paul ∧ ¬ deceives paul)
    (endOfTemptation : deceives tempter)
    : (seeksNews paul ∧ paul ≠ tempter) ∧ ¬ (∀ a, seeksNews a → deceives a) := by
  exact ⟨⟨inquiry.1,fun eq => inquiry.2 (eq ▸ endOfTemptation)⟩,fun law => inquiry.2 (law _ inquiry.1)⟩

/-- ST I. 114.2, co. The first end and the further end of a test. -/
theorem two_tests_can_seek_knowledge_of_a_person_while_aiming_respectively_at_promotion_or_ruin
    (Test End : Type)
    (examination entrapment : Test)
    (knowledge promotion ruin : End)
    (immediate ulterior : Test → End)
    (firstAim : immediate examination = knowledge ∧ immediate entrapment = knowledge)
    (laterAim : ulterior examination = promotion ∧ ulterior entrapment = ruin)
    (opposed : promotion ≠ ruin)
    : (immediate examination = immediate entrapment ∧ ulterior examination ≠ ulterior entrapment) ∧ ¬ (∀ x y, immediate x = immediate y → ulterior x = ulterior y) := by
  have same := firstAim.1.trans firstAim.2.symm
  have ne : ulterior examination ≠ ulterior entrapment := fun eq => opposed (laterAim.1.symm.trans (eq.trans laterAim.2))
  exact ⟨⟨same,ne⟩,fun rule => ne (rule _ _ same)⟩

/-- ST I. 114.2, co. The knower in the quotation from Deuteronomy. -/
theorem gods_trial_can_make_love_known_to_the_person_tested_without_any_acquisition_of_knowledge_by_god
    (Agent Fact : Type)
    (god witness : Agent)
    (fidelity : Fact)
    (knew learns : Agent → Fact → Prop)
    (reveals : Agent → Agent → Fact → Prop)
    (prior : knew god fidelity)
    (test : reveals god witness fidelity)
    (makesKnown : ∀ x y f, reveals x y f → learns y f)
    (novelty : ∀ x f, knew x f → ¬ learns x f)
    : (learns witness fidelity ∧ ¬ learns god fidelity ∧ knew god fidelity) ∧ witness ≠ god := by
  have h := a_test_can_disclose_fidelity_to_others_without_new_divine_knowledge Agent Fact god witness fidelity knew learns reveals prior test makesKnown novelty
  exact ⟨⟨h.1,h.2,prior⟩,fun e => h.2 (e ▸ h.1)⟩

/-- ST I. 114.2, co. The flesh and the world. -/
theorem the_material_on_which_a_disposition_is_tested_need_not_have_the_experimental_intention_of_the_one_using_it
    (Item : Type)
    (agent occasion : Item)
    (uses : Item → Item → Prop)
    (discloses intends : Item → Prop)
    (test : uses agent occasion ∧ intends agent)
    (evidence : discloses occasion ∧ ¬ intends occasion)
    : (uses agent occasion ∧ discloses occasion ∧ agent ≠ occasion) ∧ ¬ (∀ x, discloses x → intends x) := by
  exact ⟨⟨test.1,evidence.1,fun eq => evidence.2 (eq ▸ test.2)⟩,fun rule => evidence.2 (rule _ evidence.1)⟩

/-- ST I. 114.2, ad 1 Applying the distinctions to the cases. -/
theorem the_proper_office_of_harmful_testing_and_the_attribution_of_a_test_to_god_have_different_conditions
    (Test : Type)
    (abraham seduction : Test)
    (manifests aimsAtFall hostileOffice : Test → Prop)
    (both : manifests abraham ∧ manifests seduction)
    (purposes : ¬ aimsAtFall abraham ∧ aimsAtFall seduction)
    (condition : ∀ e, hostileOffice e ↔ aimsAtFall e)
    : (manifests abraham ∧ ¬ hostileOffice abraham) ∧ (manifests seduction ∧ hostileOffice seduction) ∧ abraham ≠ seduction := by
  exact ⟨⟨both.1,fun h => purposes.1 ((condition _).1 h)⟩,⟨both.2,(condition _).2 purposes.2⟩,fun eq => purposes.1 (eq ▸ purposes.2)⟩

/-- ST I. 114.2, ad 2 Provocation as an additional sign. -/
theorem a_response_to_a_probe_can_separate_interior_dispositions_that_the_same_prior_outward_conduct_left_undetermined
    (Person Kind : Type)
    (first second : Person)
    (before answer disposition : Person → Kind)
    (interpretationOf : Kind → Kind)
    (common : before first = before second)
    (difference : disposition first ≠ disposition second)
    (signs : interpretationOf (answer first) = disposition first ∧ interpretationOf (answer second) = disposition second)
    : answer first ≠ answer second ∧ ¬ (∃ decode : Kind → Kind, decode (before first) = disposition first ∧ decode (before second) = disposition second) ∧ first ≠ second := by
  have h := knowledge_of_a_disposition_from_a_sign_can_increase_when_a_subtler_observer_distinguishes_states_the_coarser_sign_does_not Person Kind first second before answer disposition interpretationOf common difference signs
  exact ⟨h.1,h.2,fun e => difference (congrArg disposition e)⟩

/-- ST I. 114.2, ad 3 The lower powers and consent. -/
theorem an_induced_stirring_of_the_lower_powers_is_compatible_with_a_refusal_of_the_resulting_inclination
    (Episode : Type)
    (trial : Episode)
    (proposed stirred resists obeys : Episode → Prop)
    (assault : proposed trial)
    (movement : ∀ e, proposed e → stirred e)
    (refusal : resists trial)
    (free : ∀ e, resists e → ¬ obeys e)
    : (proposed trial ∧ stirred trial ∧ ¬ obeys trial) ∧ ¬ (∀ e, proposed e → obeys e) := by
  have h := a_stirred_passion_can_be_resisted_by_the_human_will Episode trial stirred resists obeys (movement _ assault) refusal free
  exact ⟨⟨assault,h⟩,fun rule => h.2 (rule _ assault)⟩

end Aquinas.Prima
