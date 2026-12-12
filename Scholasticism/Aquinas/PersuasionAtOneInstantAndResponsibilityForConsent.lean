import Scholasticism.Aquinas.TheNaturalRankOfTheRebelAndTheEvidenceForTwoOpinions

namespace Aquinas.Prima

/-- ST I. 63.8, arg. 1 The inference from simultaneity. -/
theorem a_common_time_excludes_another_acts_causality_only_if_causal_priority_is_always_a_strict_priority_in_time
    (Kind : Type)
    (exhort assent : Kind)
    (time : Kind → Nat)
    (causes : Kind → Kind → Prop)
    (simultaneous : time exhort = time assent)
    (temporal : ∀ a b, causes a b → time a < time b)
    : ¬ causes exhort assent := by
  intro h
  have before := temporal _ _ h
  omega

/-- ST I. 63.8, arg. 2 The apparent contradiction of a proud follower. -/
theorem pride_would_exclude_submitting_to_a_lesser_lord_if_preferring_the_higher_lord_held_regardless_of_the_promised_advantage
    (Person : Type)
    (god chief follower : Person)
    (higher : Person → Person → Prop)
    (assents : Person → Person → Prop)
    (proud : Person → Prop)
    (rank : higher god chief)
    (motive : proud follower)
    (unqualified : ∀ p a b, proud p → higher a b → ¬ assents p b)
    : ¬ assents follower chief ∧ (proud follower ∧ higher god chief) := by
  exact ⟨unqualified _ _ _ motive rank,motive,rank⟩

/-- ST I. 63.8, arg. 3 The psalm gloss and the objector’s estimate of guilt. -/
theorem ranking_the_followers_above_the_instigator_in_malice_contradicts_the_received_ranking_if_consent_to_submission_always_has_the_weaker_motive
    (Person : Type)
    (leader follower : Person)
    (malice : Person → Nat)
    (weakMotive : Person → Prop)
    (joins : Person → Person → Prop)
    (gloss : malice follower < malice leader)
    (explanation : joins follower leader → weakMotive follower)
    (judgment : weakMotive follower → malice leader < malice follower)
    : ¬ joins follower leader := by
  intro j
  have h := judgment (explanation j)
  omega

/-- ST I. 63.8, s. c. The dragon and the stars in Revelation. -/
theorem the_single_dragon_and_the_distinct_stars_he_draws_provide_an_image_of_a_leader_and_of_others_who_join_him
    (Person Kind : Type)
    (leader follower : Person)
    (claimedPower imitation : Kind)
    (aim : Person → Kind)
    (falls : Person → Prop)
    (assents : Person → Person → Prop)
    (distinct : follower ≠ leader)
    (chief : falls leader)
    (consent : assents follower leader)
    (followers : ∀ p, assents p leader → falls p)
    (ambition : aim leader = claimedPower)
    (difference : claimedPower ≠ imitation)
    : (∃ p, p ≠ leader ∧ falls p ∧ assents p leader) ∧ ¬ (∀ p, falls p → p = leader) := by
  have h := Lombard.a_single_leading_spirit_in_the_dragon_image_does_not_make_the_fall_solitary leader follower claimedPower imitation aim falls assents distinct chief consent followers ambition difference
  exact h.2

/-- ST I. 63.8, co. Exhortation and penal subjection. -/
theorem a_suggestion_received_by_free_consent_can_make_the_follower_culpable_and_explain_his_subsequent_subjection
    (Person : Type)
    (leader follower : Person)
    (urges agrees subjectTo forced : Person → Person → Prop)
    (culpable : Person → Prop)
    (suggestion : urges leader follower)
    (consent : agrees follower leader)
    (freely : ¬ forced leader follower)
    (responsibility : ∀ p q, urges p q → agrees q p → culpable q)
    (judgment : ∀ p q, culpable p → agrees p q → subjectTo p q)
    : (culpable follower ∧ subjectTo follower leader) ∧ ¬ forced leader follower := by
  have h := suggestion_and_free_consent_in_the_fall Person leader follower urges agrees subjectTo culpable suggestion consent responsibility judgment
  exact ⟨h,freely⟩

/-- ST I. 63.8, co. What the sign can establish. -/
theorem penal_subjection_is_a_consequence_of_consent_under_the_stated_rule_and_does_not_alone_reconstruct_every_cause_of_that_subjection
    (Person : Type)
    (consenting other : Person)
    (accepts punishedUnder : Person → Prop)
    (caseOne : accepts consenting)
    (judgment : ∀ p, accepts p → punishedUnder p)
    (noConverse : punishedUnder other ∧ ¬ accepts other)
    : (punishedUnder consenting ∧ punishedUnder other) ∧ ¬ (∀ p, punishedUnder p → accepts p) := by
  exact ⟨⟨judgment _ caseOne,noConverse.1⟩,fun all => noConverse.2 (all _ noConverse.1)⟩

/-- ST I. 63.8, ad 1 Two boundaries of human speech. -/
theorem a_hearer_can_assent_at_the_completion_of_speech_and_an_intelligible_exhortation_can_therefore_be_modelled_without_a_second_time_of_consent
    (conception speechStart speechEnd humanAssent angelSpeech angelAssent : Nat)
    (influence : Prop)
    (speaker : conception = speechStart)
    (hearing : speechEnd = humanAssent)
    (immateriality : angelSpeech = angelAssent)
    (causality : influence)
    : (conception = speechStart ∧ speechEnd = humanAssent) ∧ (influence ∧ ¬ (angelSpeech < angelAssent)) := by
  refine ⟨⟨speaker,hearing⟩,causality,?_⟩
  omega

/-- ST I. 63.8, ad 2 The advantage sought in subjection. -/
theorem a_subordinate_can_choose_a_lower_lord_for_a_greater_claimed_benefit_under_that_lord
    (Person : Type)
    (god leader : Person)
    (rank gain : Person → Nat)
    (preferred : Person → Person → Prop)
    (hierarchy : rank leader < rank god)
    (promise : gain god < gain leader)
    (choice : ∀ x y, gain y < gain x → preferred x y)
    : (rank leader < rank god ∧ preferred leader god) ∧ ¬ (∀ x y, preferred x y → rank y ≤ rank x) := by
  have p := choice _ _ promise
  exact ⟨⟨hierarchy,p⟩,fun all => (Nat.not_le_of_lt hierarchy) (all _ _ p)⟩

/-- ST I. 63.8, ad 3 What measures the movement into sin?. -/
theorem when_each_angel_acts_with_its_whole_natural_power_a_stronger_instigator_can_exceed_the_followers_in_the_intensity_of_fault
    (Person : Type)
    (leader follower : Person)
    (power intensity malice : Person → Nat)
    (strength : power follower < power leader)
    (whole : ∀ p, intensity p = power p)
    (evaluation : ∀ p q, intensity p < intensity q → malice p < malice q)
    : intensity follower < intensity leader ∧ malice follower < malice leader := by
  have i : intensity follower < intensity leader := by simpa only [whole] using strength
  exact ⟨i,evaluation _ _ i⟩

end Aquinas.Prima
