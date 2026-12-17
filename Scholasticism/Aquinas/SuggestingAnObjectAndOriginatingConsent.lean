import Scholasticism.Lombard.BodiesAndOrdersArguments
import Scholasticism.Aquinas.MoralTemptation
import Scholasticism.Aquinas.WhoseGoodFollowsFromTheWithdrawal

namespace Aquinas.SuggestingAnObjectAndOriginatingConsent

/-- I-II.80.1, arg. 1. The objection groups Augustine, Bede on Acts and Isidore under the affective motion where sin occurs. It moves from influence on affection to direct authorship of fault. -/
theorem the_three_witnesses_on_an_inducement_to_a_wrong_affection_support_direct_causation_only_if_producing_the_occasion_suffices
    {A : Type}
    (episode : A)
    (attractsToWrong affectionInvolved directCause : A → Prop)
    (witnesses : attractsToWrong episode)
    (locus : ∀ a, attractsToWrong a → affectionInvolved a)
    (transfer : ∀ a, attractsToWrong a → affectionInvolved a → directCause a) :
    directCause episode := transfer _ witnesses (locus _ witnesses)

/-- I-II.80.1, ad 1. Aquinas interprets the authorities by presentation and suggestion. The actual Bede excerpt preserved by Lombard reads both tempted and filled as instigation and denies substantial entry. -/
theorem bedes_two_wordings_of_acts_five_can_describe_the_inducement_of_ananias_without_making_the_affection_or_its_consent_necessary
    {A R : Type}
    (ananias refusal : A)
    (tempted filled : R)
    (describes : R → A → Prop)
    (suggested substantial consents : A → Prop)
    (variants : tempted ≠ filled)
    (caseOfActs : suggested ananias)
    (first : ∀ a, suggested a → describes tempted a)
    (second : ∀ a, suggested a → describes filled a)
    (created : ¬ substantial ananias)
    (resisted : suggested refusal ∧ ¬ consents refusal) :
    (describes tempted ananias ∧ describes filled ananias) ∧ ¬ (∀ a, describes filled a → substantial a) ∧ ¬ (∀ a, suggested a → consents a) := by
  have r := Lombard.bedes_readings_tempted_and_filled_converge_on_the_instigation_of_ananias ananias tempted filled describes suggested substantial variants caseOfActs first second created
  exact ⟨r.1.2,r.2,fun all => resisted.2 (all _ resisted.1)⟩

/-- I-II.80.1, arg. 2. The objection extends the comparison between a source of good and a source of evil to a common manner of affecting the will. -/
theorem jeromes_comparison_of_assistance_in_good_and_evil_transfers_directness_only_if_the_analogy_preserves_the_mode_of_causation
    {C : Type}
    (god adversary : C)
    (contributes direct : C → Prop)
    (comparison : contributes god ∧ contributes adversary)
    (divine : direct god)
    (transfer : ∀ x y, contributes x → contributes y → direct x → direct y) :
    direct adversary := transfer _ _ comparison.1 comparison.2 divine

/-- I-II.80.1, ad 2. Aquinas denies the transfer of manner of causality. Earlier he argued from the production of the will as a rational faculty to the creator of a rational soul. -/
theorem the_creator_alone_can_originate_the_wills_inclination_in_the_way_proper_to_the_author_of_its_nature
    {C : Type}
    (god adversary : C)
    (givesMotion causesFaculty createsSoul contributes : C → Prop)
    (distinction : adversary ≠ god)
    (persuasive : contributes adversary)
    (intrinsic : ∀ x, givesMotion x → causesFaculty x)
    (faculty : ∀ x, causesFaculty x → createsSoul x)
    (creation : ∀ x, createsSoul x → x = god) :
    (contributes adversary ∧ ¬ givesMotion adversary) ∧ ¬ (∀ c, contributes c → givesMotion c) := by
  have n := fun m => distinction (Aquinas.MoralMovers.creator_alone_moves_will_from_within givesMotion causesFaculty createsSoul god adversary intrinsic faculty creation m)
  exact ⟨⟨persuasive,n⟩,fun all => n (all _ persuasive)⟩

/-- I-II.80.1, arg. 3. The objection appeals to the Eudemian Ethics on an exterior source of human deliberation and assigns good and bad counsel to different agents by analogy. -/
theorem a_required_external_source_for_deliberation_does_not_yield_a_second_first_source_for_bad_counsel_without_the_objections_pairing_rule
    {A C : Type}
    (bad : A)
    (adversary : C)
    (starts : C → A → Prop)
    (counsel disordered : A → Prop)
    (act : counsel bad ∧ disordered bad)
    (extrinsic : ∀ a, counsel a → ∃ c, starts c a)
    (pairing : ∀ a, disordered a → (∃ c, starts c a) → starts adversary a) :
    starts adversary bad := pairing _ act.2 (extrinsic _ act.1)

/-- I-II.80.1, ad 3. Aquinas distinguishes the universal principle of interior motion, the person’s own disordered determination and the adversary’s persuasive role. -/
theorem a_universal_origin_of_a_cognitive_motion_and_a_local_inducement_can_coexist_with_the_created_wills_specification_of_bad_counsel
    {C A : Type}
    (god human adversary : C)
    (bad : A)
    (originates determines suggests : C → A → Prop)
    (counsel disordered : A → Prop)
    (act : counsel bad ∧ disordered bad)
    (universal : ∀ a, counsel a → originates god a)
    (localChoice : ∀ a, disordered a → determines human a)
    (external : suggests adversary bad)
    (mediation : ¬ determines adversary bad) :
    (originates god bad ∧ determines human bad ∧ suggests adversary bad) ∧ ¬ (∀ c a, suggests c a → determines c a) := ⟨⟨universal _ act.1,localChoice _ act.2,external⟩,fun all => mediation (all _ _ external)⟩

/-- I-II.80.1, s. c.. Augustine’s argument in On Free Choice concerns what makes the rational mind subject to disordered desire. A suggestion while consent is withheld cannot alone establish that subjection. -/
theorem augustines_requirement_of_ones_own_will_for_servitude_to_lust_leaves_an_unconsenting_agent_outside_that_servitude
    {A : Type}
    (refused : A)
    (tempted consents enslaved : A → Prop)
    (occasion : tempted refused ∧ ¬ consents refused)
    (augustine : ∀ a, enslaved a → consents a) :
    (tempted refused ∧ ¬ enslaved refused) ∧ ¬ (∀ a, tempted a → enslaved a) := by
  have n := fun s => occasion.2 (augustine _ s)
  exact ⟨⟨occasion.1,n⟩,fun all => n (all _ occasion.1)⟩

/-- I-II.80.1, co.. The object, the person who offers it, and the person who represents it as good are three ways of moving the will on the side of its object. The existence of refusal excludes sufficiency. -/
theorem proposing_an_object_and_persuading_someone_of_its_goodness_can_influence_election_without_being_sufficient_for_consent
    {A : Type}
    (refused accepted : A)
    (suggested consents fault : A → Prop)
    (offers : suggested refused ∧ suggested accepted)
    (resistance : ¬ consents refused)
    (voluntary : ∀ a, fault a → consents a)
    (agreement : consents accepted ∧ fault accepted) :
    (suggested refused ∧ ¬ fault refused) ∧ (suggested accepted ∧ fault accepted) ∧ ¬ (∀ a, suggested a → fault a) := by
  have r := Aquinas.InternalPowersExternalInducementsAndConsent.refusal_under_persuasion_and_consent_under_persuasion_distinguish_inducing_a_choice_from_completing_it refused accepted suggested consents fault offers resistance voluntary agreement
  exact ⟨⟨offers.1,r.1.2⟩,⟨r.2.1,r.2.2.2⟩,r.1.1⟩

end Aquinas.SuggestingAnObjectAndOriginatingConsent
