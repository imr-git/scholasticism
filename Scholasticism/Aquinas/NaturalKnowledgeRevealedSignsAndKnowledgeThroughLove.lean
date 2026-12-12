import Scholasticism.Aquinas.FrequencyIndividualsAndOrdersInTheAngelicFall

namespace Aquinas.Prima

/-- ST I. 64.1, arg. 1 Knowing a separate substance. -/
theorem denying_all_recognition_of_truth_from_misery_requires_self_knowledge_to_confer_happiness_on_the_knower
    (Kind : Type)
    (selfObject : Kind)
    (known : Kind → Prop)
    (happy : Prop)
    (access : ∀ f, known f → known selfObject)
    (felicity : known selfObject → happy)
    (misery : ¬ happy)
    : ¬ known selfObject ∧ ¬ (∃ f, known f) := by
  have h := fun k => misery (felicity k)
  exact ⟨h,fun ⟨f,k⟩ => h (access f k)⟩

/-- ST I. 64.1, arg. 2 The owl and the sun. -/
theorem universal_ignorance_would_follow_only_if_knowledge_of_any_truth_required_the_pure_hearts_vision_of_the_most_manifest_object
    (Kind : Type)
    (god : Kind)
    (known : Kind → Prop)
    (seesGod pure : Prop)
    (maximum : ∀ x, known x → known god)
    (reading : known god → seesGod)
    (beatitude : seesGod → pure)
    (impure : ¬ pure)
    : ¬ seesGod ∧ (∀ x, ¬ known x) := by
  exact ⟨fun s => impure (beatitude s),fun x k => impure (beatitude (reading (maximum x k)))⟩

/-- ST I. 64.1, arg. 3 Are morning and evening exhaustive?. -/
theorem excluding_morning_and_evening_rules_out_knowledge_of_creatures_only_under_an_exhaustive_twofold_classification
    (Kind : Type)
    (known morning evening seesInWord praises : Kind → Prop)
    (division : ∀ x, known x → morning x ∨ evening x)
    (first : ∀ x, morning x → seesInWord x)
    (second : ∀ x, evening x → praises x)
    (excludes : ∀ x, ¬ seesInWord x ∧ ¬ praises x)
    : ∀ x, ¬ known x := by
  intro x k
  rcases division x k with h|h
  · exact (excludes x).1 (first x h)
  · exact (excludes x).2 (second x h)

/-- ST I. 64.1, arg. 4 The rulers who crucified the Lord of glory. -/
theorem participation_in_the_crucifixion_can_exclude_a_specified_knowledge_without_excluding_other_knowledge_unless_the_loss_is_uniform
    (Kind : Type)
    (mystery : Kind)
    (known : Kind → Prop)
    (instigated : Prop)
    (paul : known mystery → ¬ instigated)
    (event : instigated)
    (uniform : ∀ x, ¬ known mystery → ¬ known x)
    : ¬ known mystery ∧ (∀ x, ¬ known x) := by
  have h := fun k => paul k event
  exact ⟨h,fun x => uniform x h⟩

/-- ST I. 64.1, arg. 5 The proposed exclusion of all three routes. -/
theorem a_threefold_exclusion_of_nature_teaching_and_experience_depends_on_equating_intellectual_light_with_grace_and_experience_with_sensation
    (Kind : Type)
    (knows natural taught experienced : Kind → Prop)
    (light concord senses : Prop)
    (cases : ∀ x, knows x → natural x ∨ taught x ∨ experienced x)
    (shines : ∀ x, natural x → light)
    (shares : ∀ x, taught x → concord)
    (sensory : ∀ x, experienced x → senses)
    (losses : ¬ light ∧ ¬ concord ∧ ¬ senses)
    : ∀ x, ¬ knows x := by
  intro x k
  rcases cases x k with h|h|h
  · exact losses.1 (shines x h)
  · exact losses.2.1 (shares x h)
  · exact losses.2.2 (sensory x h)

/-- ST I. 64.1, s. c. The gifts retained in the fallen. -/
theorem a_retained_natural_intellectual_gift_gives_an_instance_of_truth_even_when_the_will_no_longer_attends_to_its_good
    (Person Kind : Type)
    (fallen : Person)
    (gift fact : Kind)
    (received retains : Person → Kind → Prop)
    (knows : Person → Kind → Prop)
    (attends : Person → Prop)
    (original : received fallen gift)
    (preservation : ∀ p g, received p g → retains p g)
    (act : ∀ p, retains p gift → knows p fact)
    (neglect : ¬ attends fallen)
    : (∃ f, knows fallen f) ∧ ¬ (∀ p f, knows p f → attends p) := by
  have k := act _ (preservation _ _ original)
  exact ⟨⟨fact,k⟩,fun all => neglect (all _ _ k)⟩

/-- ST I. 64.1, co. Three ways of knowing truth. -/
theorem natural_intellection_restricted_speculative_revelation_and_the_loss_of_affective_wisdom_can_differ_in_one_spirit
    (Person Kind : Type)
    (demon : Person)
    (disclosed withheld : Kind)
    (fallen capacity natural charity affective : Person → Prop)
    (revealed : Person → Kind → Prop)
    (subject : fallen demon)
    (retained : ∀ p, fallen p → capacity p)
    (intellect : ∀ p, capacity p → natural p)
    (lost : ∀ p, fallen p → ¬ charity p)
    (love : ∀ p, affective p → charity p)
    (signs : revealed demon disclosed ∧ ¬ revealed demon withheld)
    : (natural demon ∧ ¬ affective demon) ∧ (∃ f, revealed demon f) ∧ ¬ (∀ f, revealed demon f) := by
  have k := loss_of_charity_and_retention_of_natural_science Person fallen capacity natural charity affective retained intellect lost love demon subject
  exact ⟨k,⟨disclosed,signs.1⟩,fun all => signs.2 (all _)⟩

/-- ST I. 64.1, co. A hand, a foot, and an intellectual nature. -/
theorem the_loss_of_a_detachable_member_does_not_supply_a_model_for_diminishing_the_constitutive_intellect_of_a_simple_spirit
    (Person : Type)
    (human demon : Person)
    (losesPart losesPower simple : Person → Prop)
    (bodily : losesPart human ∧ losesPower human)
    (immaterial : simple demon)
    (simplicity : ∀ p, simple p → ¬ losesPart p)
    (essential : losesPower demon → losesPart demon)
    : (losesPower human ∧ ¬ losesPower demon) ∧ human ≠ demon := by
  have noPart := simplicity _ immaterial
  have h := fun loss => noPart (essential loss)
  exact ⟨⟨bodily.2,h⟩,fun e => h (e ▸ bodily.2)⟩

/-- ST I. 64.1, ad 1 Relative height of the known nature. -/
theorem the_same_separate_nature_can_exceed_a_human_power_without_exceeding_the_angels_own_connatural_object
    (human angel separate first : Nat)
    (confers : Nat → Nat → Prop)
    (order : human < separate ∧ angel = separate ∧ separate < first)
    (elevation : ∀ p x, confers p x → p < x)
    : (human < separate ∧ ¬ confers angel separate) ∧ human < first := by
  obtain ⟨a,b,c⟩ := order
  exact ⟨⟨a,fun h => by have t := elevation _ _ h; omega⟩,Nat.lt_trans a c⟩

/-- ST I. 64.1, ad 2 The two purities. -/
theorem natural_purity_can_ground_knowledge_of_god_in_a_spirit_lacking_the_purity_required_for_the_vision_of_essence
    (Person Kind : Type)
    (demon : Person)
    (god natural vision : Kind)
    (knows : Person → Kind → Kind → Prop)
    (pureNature pureGrace : Person → Prop)
    (constitution : pureNature demon)
    (naturalRule : ∀ m, pureNature m → knows m god natural)
    (fallen : ¬ pureGrace demon)
    (beatitude : ∀ m, knows m god vision → pureGrace m)
    : (knows demon god natural ∧ ¬ knows demon god vision) ∧ natural ≠ vision := by
  have k := naturalRule _ constitution
  have h := the_same_divine_object_can_be_known_naturally_by_an_impure_person_without_granting_that_person_essential_vision Person Kind demon god natural vision knows pureGrace k fallen beatitude
  exact ⟨⟨k,h.2.1⟩,h.1⟩

/-- ST I. 64.1, ad 3 Evening, darkness, and praise. -/
theorem a_common_created_object_can_be_called_evening_knowledge_in_praise_and_night_knowledge_without_the_return_to_the_creator
    (Person Kind : Type)
    (holy fallen : Person)
    (creature : Kind)
    (knows : Person → Kind → Prop)
    (praises evening night : Person → Prop)
    (object : knows holy creature ∧ knows fallen creature)
    (orientation : praises holy ∧ ¬ praises fallen)
    (dusk : ∀ p, evening p ↔ knows p creature ∧ praises p)
    (dark : ∀ p, night p ↔ knows p creature ∧ ¬ praises p)
    : (evening holy ∧ night fallen) ∧ ¬ evening fallen ∧ ¬ (∀ p, knows p creature → evening p) := by
  have l := (dusk _).2 ⟨object.1,orientation.1⟩
  have n := (dark _).2 ⟨object.2,orientation.2⟩
  have h := fun e => orientation.2 ((dusk _).1 e).2
  exact ⟨⟨l,n⟩,h,fun all => h (all _ object.2)⟩

/-- ST I. 64.1, ad 4 Two objects of certainty. -/
theorem instigating_the_passion_excludes_joint_certainty_about_the_identity_of_the_son_and_the_effect_of_his_death
    (identity effect instigated signs : Prop)
    (condition : identity ∧ effect → ¬ instigated)
    (event : instigated)
    (recognition : signs)
    : (signs ∧ ¬ (identity ∧ effect)) ∧ (identity → ¬ effect) ∧ (effect → ¬ identity) := by
  have h := fun both => condition both event
  exact ⟨⟨recognition,h⟩,fun i e => h ⟨i,e⟩,fun e i => h ⟨i,e⟩⟩

/-- ST I. 64.1, ad 4 The beginning and the later manifestations. -/
theorem what_is_disclosed_in_created_signs_can_be_known_to_some_degree_without_the_equality_of_knowledge_or_fruition_of_the_word
    (Person : Type)
    (good fallen : Person)
    (degree : Person → Nat)
    (enjoysWord : Person → Prop)
    (someKnowledge : 0 < degree fallen)
    (fuller : degree fallen < degree good)
    (holy : enjoysWord good)
    (excluded : ¬ enjoysWord fallen)
    : (enjoysWord good ∧ 0 < degree good ∧ degree fallen ≠ degree good) ∧ ¬ (∀ p, 0 < degree p → enjoysWord p) := by
  exact ⟨⟨holy,Nat.lt_trans someKnowledge fuller,Nat.ne_of_lt fuller⟩,fun all => excluded (all _ someKnowledge)⟩

/-- ST I. 64.1, ad 5 Instruction and experience. -/
theorem moral_disagreement_with_the_teacher_does_not_prevent_intellectual_reception_and_experience_need_not_be_a_disclosure_from_that_teacher
    (Person Kind : Type)
    (holy fallen : Person)
    (observed reported : Kind)
    (experienced knows taughtByGod : Person → Kind → Prop)
    (goodWill : Person → Prop)
    (discloses : Person → Person → Kind → Prop)
    (experience : experienced fallen observed)
    (learning : ∀ s f, experienced s f → knows s f)
    (loss : ¬ goodWill fallen)
    (charity : goodWill holy)
    (source : taughtByGod holy reported)
    (teaching : discloses holy fallen reported)
    (transmission : ∀ h s f, taughtByGod h f → discloses h s f → knows s f)
    (independent : ¬ discloses holy fallen observed)
    : (knows fallen observed ∧ knows fallen reported ∧ observed ≠ reported) ∧ (holy ≠ fallen ∧ ¬ (∀ f, knows fallen f → discloses holy fallen f)) := by
  have h := Lombard.a_truth_known_by_experience_and_a_truth_disclosed_by_a_holy_angel_need_not_be_known_in_the_same_way holy fallen observed reported experienced knows taughtByGod goodWill discloses experience learning loss charity source teaching transmission independent
  exact ⟨⟨h.1.1,h.1.2.1,h.1.2.2.2⟩,h.1.2.2.1,h.2.1⟩

/-- ST I. 64.1, ad 5 Experience without sensory abstraction. -/
theorem a_preexisting_intelligible_species_can_disclose_which_contingent_event_is_now_actual_without_having_decided_between_the_possible_futures
    (Kind : Type)
    (happens alternative : Kind)
    (underSpecies present recognized : Kind → Prop)
    (form : underSpecies happens ∧ underSpecies alternative)
    (realization : present happens ∧ ¬ present alternative)
    (cognition : ∀ f, underSpecies f → present f → recognized f)
    : recognized happens ∧ happens ≠ alternative ∧ ¬ (∀ f, underSpecies f → present f) := by
  exact ⟨cognition _ form.1 realization.1,fun e => realization.2 (e ▸ realization.1),fun all => realization.2 (all _ form.2)⟩

end Aquinas.Prima
