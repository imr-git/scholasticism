import Scholasticism.Aquinas.SupplementExaminationAndRecompense

namespace Aquinas.Supplement

/-- ST Suppl. 90.1, arg. 1 The authority required in a judge. -/
theorem the_creators_title_to_jurisdiction_excludes_judgment_in_human_form_only_if_it_exhausts_all_titles
    (Kind : Type)
    (humanity divinity : Kind)
    (creates judges : Kind → Prop)
    (creator : creates divinity)
    (humanLimit : ¬ creates humanity)
    (exclusivity : ∀ k, judges k → creates k)
    : creates divinity ∧ ¬ judges humanity := ⟨creator,fun h => humanLimit (exclusivity _ h)⟩

/-- ST Suppl. 90.1, arg. 2 Sirach 7.6 on resisting injustice. -/
theorem sirachs_requirement_of_invincible_judicial_power_rules_out_human_judgment_only_if_the_required_power_must_be_intrinsic
    (naturalPower receivedPower judgesAsHuman : Prop)
    (humanLimit : ¬ naturalPower)
    (requirement : judgesAsHuman → naturalPower ∨ receivedPower)
    (noGift : ¬ receivedPower)
    : ¬ judgesAsHuman := fun h => (requirement h).elim humanLimit noGift

/-- ST Suppl. 90.1, arg. 3 John’s equality of honour. -/
theorem equal_honour_from_judicial_power_excludes_human_form_only_if_the_nature_of_its_exercise_exhausts_its_ground
    (humanExercise humanAloneGroundsHonour equalHonour : Prop)
    (john : equalHonour)
    (limit : ¬ humanAloneGroundsHonour)
    (conflation : humanExercise → equalHonour → humanAloneGroundsHonour)
    : ¬ humanExercise := fun h => limit (conflation h john)

/-- ST Suppl. 90.1, arg. 4 The thrones in Daniel 7. -/
theorem daniels_ancient_of_days_supports_eternal_jurisdiction_but_excludes_temporal_exercise_only_under_an_exclusive_reading
    (eternalAuthority humanExercise : Prop)
    (daniel : eternalAuthority)
    (scope : eternalAuthority → ¬ humanExercise)
    : eternalAuthority ∧ ¬ humanExercise := ⟨daniel,scope daniel⟩

/-- ST Suppl. 90.1, arg. 5 Augustine on the resurrection of souls and bodies. -/
theorem a_partition_of_bodily_and_spiritual_effects_would_privilege_the_divine_mode_only_if_the_partition_were_exclusive
    (Kind : Type)
    (soul : Kind)
    (atIssue bodilyInstrument : Kind → Prop)
    (spiritual : atIssue soul)
    (division : ∀ x, atIssue x → ¬ bodilyInstrument x)
    : ¬ bodilyInstrument soul := division _ spiritual

/-- ST Suppl. 90.1, s. c. 1 The reason supplied in John 5.27. -/
theorem john_connects_the_conferred_judicial_office_with_the_title_son_of_man
    (Person : Type)
    (christ : Person)
    (sonOfMan entrusted humanOffice : Person → Prop)
    (john : sonOfMan christ ∧ entrusted christ)
    (titleReading : ∀ p, sonOfMan p → entrusted p → humanOffice p)
    : humanOffice christ := titleReading _ john.1 john.2

/-- ST Suppl. 90.1, s. c. 2 The cause tried before Pilate. -/
theorem the_gloss_on_job_connects_the_unjustly_tried_humanity_with_the_office_of_judging_justly
    (Kind : Type)
    (human : Kind)
    (triedByPilate receivesOffice judgesJustly : Kind → Prop)
    (history : triedByPilate human)
    (gloss1 : ∀ n, triedByPilate n → receivesOffice n)
    (gloss2 : ∀ n, receivesOffice n → judgesJustly n)
    : judgesJustly human := gloss2 _ (gloss1 _ history)

/-- ST Suppl. 90.1, s. c. 3 The law of the Gospel. -/
theorem the_public_lawgiver_has_judicial_competence_under_the_contrarys_principle_linking_law_and_judgment
    (Kind : Type)
    (human : Kind)
    (gaveLaw judgesUnderLaw : Kind → Prop)
    (gospel : gaveLaw human)
    (jurisdiction : ∀ n, gaveLaw n → judgesUnderLaw n)
    : judgesUnderLaw human := jurisdiction _ gospel

/-- ST Suppl. 90.1, co. The scope of jurisdiction and redemption. -/
theorem creation_and_redemption_ground_distinct_judicial_titles_and_redemption_supplies_the_title_relevant_to_admission
    (Person : Type)
    (christ : Person)
    (creates redeems naturalLord redemptiveLord judgesAdmission : Person → Prop)
    (works : creates christ ∧ redeems christ)
    (firstTitle : ∀ p, creates p → naturalLord p)
    (acquiredTitle : ∀ p, redeems p → redemptiveLord p)
    (scope : ∀ p, redemptiveLord p → judgesAdmission p)
    : naturalLord christ ∧ redemptiveLord christ ∧ judgesAdmission christ := ⟨firstTitle _ works.1,acquiredTitle _ works.2,scope _ (acquiredTitle _ works.2)⟩

/-- ST Suppl. 90.1, co. Reconciliation of creation. -/
theorem the_scope_of_the_redemptive_title_extends_to_what_shares_in_the_repair_of_humanity_under_the_texts_rule
    (Kind : Type)
    (humanRestored : Prop)
    (sharesRepair subjectToTitle : Kind → Prop)
    (extension : ∀ k, humanRestored → sharesRepair k)
    (redemption : humanRestored)
    (title : ∀ k, sharesRepair k → subjectToTitle k)
    : ∀ k, subjectToTitle k := fun k => title k (extension k redemption)

/-- ST Suppl. 90.1, ad 1 Natural and acquired lordship. -/
theorem an_acquired_title_to_judge_can_coexist_with_an_authority_possessed_on_a_prior_ground
    (Person : Type)
    (christ : Person)
    (priorTitle meritsOffice holdsOffice : Person → Prop)
    (prior : priorTitle christ)
    (merit : meritsOffice christ)
    (award : ∀ p, meritsOffice p → holdsOffice p)
    : priorTitle christ ∧ holdsOffice christ := Aquinas.Tertia.justice_can_award_judicial_power_by_merit_in_addition_to_a_prior_title Person christ priorTitle meritsOffice holdsOffice prior merit award

/-- ST Suppl. 90.1, ad 2 Power by divine gift. -/
theorem power_received_in_the_human_nature_meets_the_judicial_requirement_without_arising_from_the_species_alone
    (Kind : Type)
    (human : Kind)
    (intrinsic received adequate : Kind → Prop)
    (nature : ¬ intrinsic human)
    (gift : received human)
    (effective : ∀ n, received n → adequate n)
    : adequate human ∧ ¬ (∀ n, adequate n → intrinsic n) := ⟨effective _ gift,fun h => nature (h _ (effective _ gift))⟩

/-- ST Suppl. 90.1, ad 3 A sign of the Son’s divinity. -/
theorem a_redemptive_act_in_humanity_can_indicate_divinity_under_the_claim_that_a_mere_human_could_not_suffice
    (Person : Type)
    (christ : Person)
    (redeemsHumanly divine receivesEqualHonour : Person → Prop)
    (redemption : redeemsHumanly christ)
    (beyondMereHuman : ∀ p, redeemsHumanly p → divine p)
    (honour : ∀ p, divine p → receivesEqualHonour p)
    : divine christ ∧ receivesEqualHonour christ := ⟨beyondMereHuman _ redemption,honour _ (beyondMereHuman _ redemption)⟩

/-- ST Suppl. 90.1, ad 4 The Ancient of Days and the Son of Man. -/
theorem two_figures_in_daniels_vision_allow_the_eternal_origin_and_the_conferred_human_office_to_be_read_together
    (Kind : Type)
    (ancient human : Kind)
    (represented hasTemporalOffice : Kind → Prop)
    (first : represented ancient ∧ ¬ hasTemporalOffice ancient)
    (second : represented human ∧ hasTemporalOffice human)
    : ancient ≠ human ∧ ¬ (∀ n, represented n → ¬ hasTemporalOffice n) := ⟨fun h => first.2 (h ▸ second.2),fun h => h _ second.1 second.2⟩

/-- ST Suppl. 90.1, ad 5 Augustine read by appropriation. -/
theorem a_spiritual_effect_of_the_passion_excludes_an_exhaustive_division_of_flesh_from_spiritual_effects
    (Kind : Type)
    (conscience : Kind)
    (spiritual viaPassion : Kind → Prop)
    (hebrews : spiritual conscience ∧ viaPassion conscience)
    : ¬ (∀ e, spiritual e → ¬ viaPassion e) := fun h => h _ hebrews.1 hebrews.2

end Aquinas.Supplement
