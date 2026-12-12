import Scholasticism.Aquinas.TheRipenessOfFruitAndTheLimitsOfAngelicMinistry

namespace Aquinas.Prima

/-- ST I. 90.4, arg. 1 Placing an act among the six days. -/
theorem the_order_of_creation_and_adornment_dates_the_soul_earlier_only_if_every_instance_of_creation_is_assigned_to_the_first_stage
    (Thing : Type)
    (soul body : Thing)
    (time : Thing → Nat)
    (first last : Nat)
    (created : Thing → Prop)
    (series : first < last)
    (bodyDate : time body = last)
    (mode : created soul)
    : (time soul = first → time soul < time body) ∧ (time soul = time body → ¬ (∀ x, created x → time x = first)) := by
  constructor
  · intro h
    omega
  · intro h every
    have earlier := every _ mode
    omega

/-- ST I. 90.4, arg. 2 Competing principles of classification. -/
theorem intellectual_likeness_to_an_angel_does_not_settle_whether_the_souls_production_belongs_to_the_date_of_the_angels
    (Thing : Type)
    (soul angel livingBody : Thing)
    (date : Thing → Nat)
    (likeIntellect likeLiving : Thing → Thing → Prop)
    (one : likeIntellect soul angel)
    (two : likeLiving soul livingBody)
    (dates : date angel ≠ date livingBody)
    : ¬ ((∀ x y, likeIntellect x y → date x = date y) ∧ (∀ x y, likeLiving x y → date x = date y)) := by
  rintro ⟨left,right⟩
  exact dates ((left _ _ one).symm.trans (right _ _ two))

/-- ST I. 90.4, arg. 3 A test of the analogy between beginning and end. -/
theorem a_soul_and_body_can_begin_together_although_the_soul_outlasts_the_body
    (Thing : Type)
    (soul body : Thing)
    (starts lastsThrough : Thing → Nat)
    (union : starts soul = starts body)
    (survives : lastsThrough body < lastsThrough soul)
    : ¬ starts soul < starts body ∧ ¬ (∀ x y, lastsThrough y < lastsThrough x → starts x < starts y) := by
  have no : ¬ starts soul < starts body := by omega
  exact ⟨no,fun law => no (law _ _ survives)⟩

/-- ST I. 90.4, s. c. Act and the proper potential subject. -/
theorem the_first_actuality_of_this_organic_body_requires_an_appropriate_subject_if_the_soul_is_introduced_as_its_form
    (Stage Body : Type)
    (beginning : Stage)
    (living : Body)
    (introducedAsForm present : Stage → Body → Prop)
    (formal : introducedAsForm beginning living)
    (properAct : ∀ t b, introducedAsForm t b → present t b)
    : present beginning living ∧ ¬ (∀ b, ¬ present beginning b) := by
  have h := properAct _ _ formal
  exact ⟨h,fun none => none _ h⟩

/-- ST I. 90.4, co. The different questions raised by Origen and Augustine. -/
theorem a_merit_based_distribution_of_later_offices_and_an_exegetical_order_of_creation_supply_independent_reasons_for_the_two_prior_creation_proposals
    (Reading : Type)
    (origen augustine : Reading)
    (earlier appealsToDesert appealsToGenesis : Reading → Prop)
    (timing : earlier origen ∧ earlier augustine)
    (reasons : appealsToDesert origen ∧ ¬ appealsToDesert augustine)
    (text : appealsToGenesis augustine)
    : (earlier origen ∧ earlier augustine) ∧ (appealsToGenesis augustine ∧ origen ≠ augustine) ∧ ¬ (∀ r, earlier r → appealsToDesert r) := by
  exact ⟨timing,⟨text,fun eq => reasons.2 (eq ▸ reasons.1)⟩,fun law => reasons.2 (law _ timing.2)⟩

/-- ST I. 90.4, co. The qualification in Literal Genesis VII.24.35. -/
theorem agreement_on_the_creation_of_later_souls_does_not_convert_augustines_reserved_conjecture_about_adam_into_a_universal_assertion
    (Reading Soul : Type)
    (prior atUnion : Reading)
    (adam : Soul)
    (later : Soul → Prop)
    (inBody : Reading → Soul → Prop)
    (considered firmlyAsserted : Reading → Prop)
    (common : ∀ s, later s → inBody prior s ∧ inBody atUnion s)
    (early : ¬ inBody prior adam)
    (embodied : inBody atUnion adam)
    (conjecture : considered prior)
    (reservation : ¬ firmlyAsserted prior)
    : (∀ s, later s → (inBody prior s ↔ inBody atUnion s)) ∧ prior ≠ atUnion ∧ ¬ (∀ r, considered r → firmlyAsserted r) := by
  have h := Lombard.the_prior_creation_of_adams_soul_is_a_conditional_reading_even_where_the_rule_for_other_souls_is_settled prior atUnion adam later inBody considered firmlyAsserted common early embodied conjecture reservation
  exact ⟨h.1,fun eq => early (eq.symm ▸ embodied),h.2.2⟩

/-- ST I. 90.4, co. The metaphysical qualification Aquinas adds. -/
theorem a_part_that_is_naturally_perfected_in_union_cannot_be_instituted_alone_under_the_rule_of_original_integrity
    (Thing : Type)
    (soul : Thing)
    (initiallyPerfect naturallyEmbodied madeApart part : Thing → Prop)
    (institution : initiallyPerfect soul)
    (realPart : part soul)
    (form : ∀ x, part x → naturallyEmbodied x)
    (lacks : ∀ x, naturallyEmbodied x → madeApart x → ¬ initiallyPerfect x)
    : (part soul ∧ ¬ madeApart soul) ∧ ¬ (∀ x, part x → madeApart x) := by
  have no := initial_integrity_excludes_the_souls_creation_in_isolation Thing soul initiallyPerfect naturallyEmbodied madeApart institution (form _ realPart) lacks
  exact ⟨⟨realPart,no⟩,fun first => no (first _ realPart)⟩

/-- ST I. 90.4, co. The two readings of the six days retained by Aquinas. -/
theorem the_prior_institution_of_an_intellectual_kind_through_the_angels_does_not_require_the_prior_existence_of_adams_individual_soul
    (Reading Thing : Type)
    (causal chronological : Reading)
    (soul body angel : Thing)
    (date : Reading → Thing → Nat)
    (intellectual : Thing → Prop)
    (earlierType : date causal angel < date causal soul)
    (sameKind : intellectual soul ∧ intellectual angel)
    (together : date causal soul = date causal body ∧ date chronological soul = date chronological body)
    (contrast : date causal soul ≠ date chronological soul)
    : (intellectual angel ∧ date causal angel < date causal body) ∧ (date causal soul = date causal body ∧ date chronological soul = date chronological body) ∧ causal ≠ chronological := by
  exact ⟨⟨sameKind.2,together.1 ▸ earlierType⟩,together,fun eq => contrast (eq ▸ rfl)⟩

/-- ST I. 90.4, ad 1 Which premise would date the soul first. -/
theorem a_souls_being_created_without_matter_and_its_being_created_as_an_independent_species_are_distinct_conditions
    (Thing : Type)
    (soul : Thing)
    (created form completeApart : Thing → Prop)
    (production : created soul)
    (part : form soul)
    (nature : ∀ x, form x → ¬ completeApart x)
    : (created soul ∧ ¬ completeApart soul) ∧ ¬ (∀ x, created x → completeApart x) := by
  have no := nature _ part
  exact ⟨⟨production,no⟩,fun law => no (law _ production)⟩

/-- ST I. 90.4, ad 2 What the soul shares with an angel and with an animal. -/
theorem shared_intellectual_nature_and_being_the_formal_principle_of_an_animal_classify_the_soul_under_different_aspects
    (Thing : Type)
    (soul angel : Thing)
    (intellectual animalForm institutionApart : Thing → Prop)
    (shared : intellectual soul ∧ intellectual angel)
    (part : animalForm soul)
    (angelic : institutionApart angel)
    (formal : ∀ x, animalForm x → ¬ institutionApart x)
    : (intellectual soul ∧ ¬ institutionApart soul) ∧ (intellectual angel ∧ institutionApart angel) ∧ ¬ (∀ x, intellectual x → institutionApart x) := by
  have no := formal _ part
  exact ⟨⟨shared.1,no⟩,⟨shared.2,angelic⟩,fun law => no (law _ shared.1)⟩

/-- ST I. 90.4, ad 3 The asymmetry introduced by death. -/
theorem the_defect_of_death_explains_later_separation_without_supplying_a_reason_for_separate_creation
    (Stage : Type)
    (beginning endStage : Stage)
    (defective apart : Stage → Prop)
    (integrity : ¬ defective beginning)
    (death : defective endStage)
    (finalState : defective endStage → apart endStage)
    (original : apart beginning → defective beginning)
    : (apart endStage ∧ ¬ apart beginning) ∧ beginning ≠ endStage ∧ ¬ (∀ x y, apart x → apart y) := by
  have no := fun h => integrity (original h)
  have yes := finalState death
  exact ⟨⟨yes,no⟩,fun eq => integrity (eq.symm ▸ death),fun law => no (law _ _ yes)⟩

end Aquinas.Prima
