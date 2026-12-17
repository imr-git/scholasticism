import Scholasticism.Aquinas.JusticeSharedEndsAndTheOrderingOfFallenSpirits

namespace Aquinas.Prima

/-- ST I. 109.3, arg. 1 What greater acuteness can explain. -/
theorem a_more_acute_speaker_can_disclose_a_truth_without_satisfying_the_condition_for_illumination
    (Act Agent : Type)
    (teaching report : Act)
    (higher lower : Agent)
    (speaker : Act → Agent)
    (manifests firstTruth enlightens : Act → Prop)
    (acuteness : Agent → Nat)
    (common : manifests teaching ∧ manifests report)
    (grounds : firstTruth teaching ∧ ¬ firstTruth report)
    (rule : ∀ x, enlightens x → firstTruth x)
    (superior : acuteness lower < acuteness higher)
    (byWhom : speaker report = higher)
    : (manifests report ∧ ¬ enlightens report) ∧ acuteness lower < acuteness (speaker report) ∧ ¬ (∀ x, manifests x → enlightens x) := by
  have h := a_feature_shared_by_illumination_and_speech_does_not_suffice_to_identify_their_extensions Act teaching report manifests firstTruth enlightens common grounds rule
  exact ⟨h.1,byWhom.symm ▸ superior,h.2⟩

/-- ST I. 109.3, arg. 2 The sun, the moon and an intellect. -/
theorem an_inequality_of_light_alone_does_not_supply_a_missing_natural_object_to_the_recipient
    (Receiver Object : Type)
    (moon lower higher : Receiver)
    (brightness : Receiver → Nat)
    (natural knows : Receiver → Object → Prop)
    (lacksLight : Receiver → Prop)
    (physical : lacksLight moon)
    (comparative : brightness lower < brightness higher)
    (possessed : ∀ x, natural lower x → knows lower x)
    : (lacksLight moon ∧ brightness lower < brightness higher) ∧ ¬ (∃ x, natural lower x ∧ ¬ knows lower x) := by
  exact ⟨⟨physical,comparative⟩,fun ⟨x,n,h⟩ => h (possessed _ n)⟩

/-- ST I. 109.3, s. c. The premise supplied by the hierarchy. -/
theorem where_illumination_includes_purification_an_impure_source_cannot_confer_it_even_if_it_conveys_a_truth
    (Agent : Type)
    (fallen : Agent)
    (impure purifies perfects enlightens reportsTrue : Agent → Prop)
    (impurity : impure fallen)
    (exclusion : ∀ x, impure x → ¬ purifies x)
    (hierarchy : ∀ x, enlightens x → purifies x ∧ perfects x)
    (disclosure : reportsTrue fallen)
    : (reportsTrue fallen ∧ ¬ enlightens fallen) ∧ ¬ (∀ x, reportsTrue x → enlightens x) := by
  have n := fun h => exclusion _ impurity (hierarchy _ h).1
  exact ⟨⟨disclosure,n⟩,fun f => n (f _ disclosure)⟩

/-- ST I. 109.3, s. c. The argument surrounding the quotation. -/
theorem sirachs_warning_about_dreams_requires_a_divine_visitation_for_trust_and_does_not_identify_appearance_with_authority
    (Vision : Type)
    (dream visitation : Vision)
    (appears fromGod trust : Vision → Prop)
    (appearance : appears dream ∧ appears visitation)
    (origin : ¬ fromGod dream ∧ fromGod visitation)
    (caution : ∀ x, trust x → fromGod x)
    : (appears dream ∧ ¬ trust dream) ∧ dream ≠ visitation ∧ ¬ (∀ x, appears x → trust x) := by
  have n := fun h => origin.1 (caution _ h)
  exact ⟨⟨appearance.1,n⟩,fun e => origin.1 (e ▸ origin.2),fun f => n (f _ appearance.1)⟩

/-- ST I. 109.3, co. The intention in a genuine communication. -/
theorem disclosing_a_private_conception_to_a_peer_can_be_speech_even_when_the_speakers_end_excludes_proper_illumination
    (Act : Type)
    (report : Act)
    (manifests speaks directed lights trueReport : Act → Prop)
    (utterance : manifests report)
    (speech : ∀ x, manifests x → speaks x)
    (perverse : ¬ directed report)
    (criterion : ∀ x, lights x → directed x)
    (content : trueReport report)
    : (speaks report ∧ trueReport report ∧ ¬ lights report) ∧ ¬ (∀ x, speaks x → trueReport x → lights x) := by
  have h := demons_can_communicate_without_illuminating_one_another Act report manifests speaks directed lights utterance speech perverse criterion
  exact ⟨⟨h.1,content,h.2⟩,fun f => h.2 (f _ h.1 content)⟩

/-- ST I. 109.3, ad 1 The truth and the end of its manifestation. -/
theorem a_single_true_content_can_be_disclosed_in_two_acts_with_different_ends_and_different_claims_to_illumination
    (Act Content : Type)
    (teaching telling : Act)
    (expressed : Act → Content)
    (trueContent : Content → Prop)
    (manifests ordered illuminates : Act → Prop)
    (same : expressed teaching = expressed telling)
    (truth : trueContent (expressed teaching))
    (shared : manifests teaching ∧ manifests telling)
    (ends : ordered teaching ∧ ¬ ordered telling)
    (condition : ∀ x, illuminates x ↔ manifests x ∧ ordered x)
    : (trueContent (expressed telling) ∧ illuminates teaching ∧ ¬ illuminates telling) ∧ ¬ (∀ x y, expressed x = expressed y → illuminates x → illuminates y) := by
  have t := (condition _).2 ⟨shared.1,ends.1⟩
  have n := fun h => ends.2 ((condition _).1 h).2
  exact ⟨⟨same ▸ truth,t,n⟩,fun f => n (f _ _ same t)⟩

/-- ST I. 109.3, ad 2 Which knowledge might actually be supplied?. -/
theorem connatural_possession_blocks_initial_instruction_in_natural_objects_even_where_a_mystery_is_learned_later
    (Stage : Type)
    (early later : Stage)
    (existsAt naturalForm mystery : Stage → Prop)
    (nature : ∀ t, existsAt t → naturalForm t)
    (before : existsAt early ∧ ¬ mystery early)
    (after : existsAt later ∧ mystery later)
    : (naturalForm early ∧ naturalForm later) ∧ early ≠ later ∧ ¬ (∃ s t, existsAt s ∧ existsAt t ∧ ¬ naturalForm s ∧ naturalForm t) := by
  have h := a_connaturally_possessed_form_precludes_an_initial_lack_while_later_disclosure_can_supply_a_previously_unknown_mystery Stage early later existsAt naturalForm mystery nature before after
  exact ⟨⟨h.2.1.1,h.2.2.1⟩,fun e => h.2.1.2 (e ▸ h.2.2.2),h.1⟩

end Aquinas.Prima
