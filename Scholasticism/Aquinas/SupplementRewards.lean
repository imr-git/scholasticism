import Scholasticism.Aquinas.SupplementJudgment

namespace Aquinas.Supplement

/-- ST Suppl. 94.1. The stated reason for knowledge of punishment. -/
theorem a_known_contrast_can_supply_an_occasion_for_gratitude
    (E : Type)
    (witness : E)
    (knowsContrast appreciatesDeliverance givesThanks : E → Prop)
    (contrast : knowsContrast witness)
    (comparison : ∀ x, knowsContrast x → appreciatesDeliverance x)
    (gratitude : ∀ x, appreciatesDeliverance x → givesThanks x)
    : givesThanks witness := gratitude witness (comparison witness contrast)

/-- ST Suppl. 94.2. Compassion as passion and as choice. -/
theorem the_sources_elective_compassion_presupposes_an_end_open_to_choice
    (E : Type)
    (caseOfLoss : E)
    (reliefMayBeWilled electiveCompassion fixedByJustice : E → Prop)
    (finality : fixedByJustice caseOfLoss)
    (fixedRule : ∀ x, fixedByJustice x → ¬ reliefMayBeWilled x)
    (choice : ∀ x, electiveCompassion x → reliefMayBeWilled x)
    : ¬ electiveCompassion caseOfLoss := fun h => fixedRule caseOfLoss finality (choice caseOfLoss h)

/-- ST Suppl. 94.3. The formal object of joy. -/
theorem joy_in_deliverance_is_distinct_from_joy_in_suffering_as_such
    (E : Type)
    (blessed : E)
    (rejoicesInJustice rejoicesInDeliverance rejoicesInPainAsSuch : E → Prop)
    (justice : rejoicesInJustice blessed)
    (rescue : rejoicesInDeliverance blessed)
    (distinction : ¬ rejoicesInPainAsSuch blessed)
    : (rejoicesInJustice blessed ∨ rejoicesInDeliverance blessed) ∧ ¬ rejoicesInPainAsSuch blessed ∧ rejoicesInDeliverance blessed := ⟨Or.inl justice, distinction, rescue⟩

/-- ST Suppl. 95.1. The dowry metaphor. -/
theorem a_gift_preparing_a_soul_for_union_bears_the_dowry_analogy
    (E : Type)
    (gift : E)
    (bestowedForUnion adornsSoul dotalByAnalogy : E → Prop)
    (endRule : bestowedForUnion gift)
    (adornment : adornsSoul gift)
    (comparison : ∀ x, bestowedForUnion x → adornsSoul x → dotalByAnalogy x)
    : dotalByAnalogy gift := comparison gift endRule adornment

/-- ST Suppl. 95.2. Dowry and beatitude. -/
theorem a_disposition_for_an_operation_can_be_distinguished_from_its_exercise
    (E : Type)
    (gift operation : E)
    (disposesTo : E → E → Prop)
    (disposition exercise : E → Prop)
    (preparation : disposesTo gift operation)
    (distinction : ∀ x y, disposesTo x y → disposition x ∧ exercise y)
    : disposition gift ∧ exercise operation := distinction gift operation preparation

/-- ST Suppl. 95.3. Christ and the name of dowry. -/
theorem a_perfection_can_be_present_preeminently_without_the_bridal_title
    (E : Type)
    (christ : E)
    (hasPerfection bearsBridalTitle : E → Prop)
    (excellence : hasPerfection christ)
    (bridegroom : ¬ bearsBridalTitle christ)
    : ¬ (∀ x, hasPerfection x → bearsBridalTitle x) := fun h => bridegroom (h christ excellence)

/-- ST Suppl. 95.4. The gifts of angels. -/
theorem an_analogy_may_extend_a_gift_while_remaining_less_proper
    (E : Type)
    (angel : E)
    (hasDotalPerfection sharesHumanNature : E → Prop)
    (perfection : hasDotalPerfection angel)
    (difference : ¬ sharesHumanNature angel)
    : ¬ (∀ x, hasDotalPerfection x → sharesHumanNature x) := fun h => difference (h angel perfection)

/-- ST Suppl. 95.5. Three gifts ordered to an operation. -/
theorem vision_attainment_and_fruition_address_distinct_requirements
    (E : Type)
    (good : E)
    (seen possessed enjoyed : E → Prop)
    (vision : seen good)
    (attainment : possessed good)
    (fruition : enjoyed good)
    : ∃ x, seen x ∧ possessed x ∧ enjoyed x := ⟨good, vision, attainment, fruition⟩

/-- ST Suppl. 96.1. The essential crown and the aureole. -/
theorem a_reward_for_a_special_mode_of_action_can_exceed_the_common_award
    (E : Type)
    (saint : E)
    (unionWithGod distinctiveVictory specialJoy : E → Prop)
    (essential : unionWithGod saint)
    (victory : distinctiveVictory saint)
    (modeRule : ∀ x, distinctiveVictory x → specialJoy x)
    : unionWithGod saint ∧ specialJoy saint := ⟨essential, modeRule saint victory⟩

/-- ST Suppl. 96.2. Fruit, crown and aureole. -/
theorem fruit_and_aureole_have_different_extensions_in_the_source
    (E : Type)
    (person : E)
    (hasFruit hasAureole : E → Prop)
    (fruit : hasFruit person)
    (withoutAureole : ¬ hasAureole person)
    : ¬ (∀ x, hasFruit x ↔ hasAureole x) := fun h => withoutAureole ((h person).mp fruit)

/-- ST Suppl. 96.3. Why fruit is especially associated with continence. -/
theorem a_premium_on_spiritual_life_strengthens_the_case_for_continence
    (E : Type)
    (abstinence : E)
    (restrainsDominantPleasure favorsSpiritualLife fitsFruit : E → Prop)
    (restraint : restrainsDominantPleasure abstinence)
    (anthropology : ∀ x, restrainsDominantPleasure x → favorsSpiritualLife x)
    (image : ∀ x, favorsSpiritualLife x → fitsFruit x)
    : fitsFruit abstinence := image abstinence (anthropology abstinence restraint)

/-- ST Suppl. 96.4. Thirtyfold, sixtyfold and hundredfold. -/
theorem the_numbers_attached_to_the_three_states_are_strictly_ordered
    (first second third : Nat)
    (marriage : first = 30)
    (widowhood : second = 60)
    (virginity : third = 100)
    : first < second ∧ second < third := by
  rw [marriage, widowhood, virginity]
  decide

/-- ST Suppl. 96.5. Chosen virginity and the material condition. -/
theorem a_material_condition_alone_does_not_supply_the_merit_of_a_chosen_victory
    (E : Type)
    (person : E)
    (bodilyIntegrity chosenVictory aureoleStrictly : E → Prop)
    (condition : bodilyIntegrity person)
    (noAct : ¬ chosenVictory person)
    (merit : ∀ x, aureoleStrictly x → chosenVictory x)
    : bodilyIntegrity person ∧ ¬ aureoleStrictly person := ⟨condition, fun h => noAct (merit person h)⟩

/-- ST Suppl. 96.6. The cause of martyrdom. -/
theorem suffering_death_without_the_relevant_cause_does_not_suffice_for_martyrdom
    (E : Type)
    (death : E)
    (suffered forChrist martyrdom : E → Prop)
    (penalty : suffered death)
    (differentCause : ¬ forChrist death)
    (criterion : ∀ x, martyrdom x → forChrist x)
    : suffered death ∧ ¬ martyrdom death := ⟨penalty, fun h => differentCause (criterion death h)⟩

/-- ST Suppl. 96.7. The teaching office and its exercise. -/
theorem an_office_of_preaching_does_not_alone_supply_an_actual_victory_of_teaching
    (E : Type)
    (officeholder : E)
    (hasOffice preaches receivesTeachersCrown : E → Prop)
    (office : hasOffice officeholder)
    (noExercise : ¬ preaches officeholder)
    (actualWork : ∀ x, receivesTeachersCrown x → preaches x)
    : hasOffice officeholder ∧ ¬ receivesTeachersCrown officeholder := ⟨office, fun h => noExercise (actualWork officeholder h)⟩

/-- ST Suppl. 96.8. The victory of Christ and the derivative crown. -/
theorem a_primary_victory_can_exceed_the_rewards_of_participating_victors
    (E : Type)
    (christ : E)
    (sourceOfVictory derivativeAureole hasSupremeVictory : E → Prop)
    (principle : sourceOfVictory christ)
    (excellence : ∀ x, sourceOfVictory x → hasSupremeVictory x)
    (qualification : ∀ x, sourceOfVictory x → ¬ derivativeAureole x)
    : hasSupremeVictory christ ∧ ¬ derivativeAureole christ := ⟨excellence christ principle, qualification christ principle⟩

/-- ST Suppl. 96.9. Angelic perfections and special human merits. -/
theorem a_perfection_common_to_angelic_nature_fails_the_special_victory_test
    (E : Type)
    (perfection : E)
    (commonToAngels exceptionalForAngels groundsAngelicAureole : E → Prop)
    (native : commonToAngels perfection)
    (contrast : ∀ x, commonToAngels x → ¬ exceptionalForAngels x)
    (reward : ∀ x, groundsAngelicAureole x → exceptionalForAngels x)
    : ¬ groundsAngelicAureole perfection := fun h => contrast perfection native (reward perfection h)

/-- ST Suppl. 96.10. The subject of an aureole. -/
theorem a_bodily_effect_can_follow_from_joy_whose_primary_subject_is_the_mind
    (E : Type)
    (saint : E)
    (mentalJoy bodilyAdornment : E → Prop)
    (victory : mentalJoy saint)
    (overflow : ∀ x, mentalJoy x → bodilyAdornment x)
    : mentalJoy saint ∧ bodilyAdornment saint := ⟨victory, overflow saint victory⟩

/-- ST Suppl. 96.11. The threefold enumeration of aureoles. -/
theorem three_distinct_forms_of_victory_meet_one_rule_of_special_reward
    (E : Type)
    (teacher martyr virgin : E)
    (victorious crown : E → Prop)
    (teaching : victorious teacher)
    (suffering : victorious martyr)
    (selfGovernment : victorious virgin)
    (rule : ∀ x, victorious x → crown x)
    : crown teacher ∧ crown martyr ∧ crown virgin := ⟨rule teacher teaching, rule martyr suffering, rule virgin selfGovernment⟩

/-- ST Suppl. 96.12. Comparison under different measures. -/
theorem one_precedence_overall_does_not_exclude_a_different_precedence_in_a_respect
    (E : Type)
    (martyr teacher : E)
    (superiorInTrial superiorInInstruction : E → E → Prop)
    (trial : superiorInTrial martyr teacher)
    (instruction : superiorInInstruction teacher martyr)
    (asymmetry : ∀ x y, superiorInInstruction x y → ¬ superiorInInstruction y x)
    : superiorInTrial martyr teacher ∧ ¬ superiorInInstruction martyr teacher := ⟨trial, asymmetry teacher martyr instruction⟩

/-- ST Suppl. 96.13. Intensity within the same class of crown. -/
theorem greater_special_reward_does_not_entail_greater_essential_reward
    (E : Type)
    (first second : E)
    (specialDegree essentialDegree : E → Nat)
    (specialRank : specialDegree first < specialDegree second)
    (essentialRank : essentialDegree second < essentialDegree first)
    : ¬ (∀ x y, specialDegree x < specialDegree y → essentialDegree x < essentialDegree y) := fun h => Nat.lt_asymm (h first second specialRank) essentialRank

end Aquinas.Supplement
