import Scholasticism.Aquinas.LoveAsAnActOfIntellectualAppetite

namespace Aquinas.Prima

/-- ST I. 20.2, arg. 1 Does the lover go outside himself?. -/
theorem taking_dionysian_ecstasy_as_a_literal_change_of_place_would_exclude_love_of_a_creature
    (Kind : Type)
    (god beloved : Kind)
    (loves transferredInto : Kind → Kind → Prop)
    (other : beloved ≠ god)
    (literal : ∀ a b, b ≠ a → loves a b → transferredInto a b)
    (immutable : ∀ b, b ≠ god → ¬ transferredInto god b)
    : ¬ loves god beloved := fun h => immutable _ other (literal _ _ other h)

/-- ST I. 20.2, arg. 2 What did the creature’s eternity consist in?. -/
theorem eternal_intention_could_reach_only_eternally_existing_natures_if_loving_required_coexistence
    (Kind : Type)
    (creature : Kind)
    (eternallyLoved eternallyExistsInNature : Kind → Prop)
    (restriction : ∀ x, eternallyLoved x → eternallyExistsInNature x)
    (temporal : ¬ eternallyExistsInNature creature)
    : ¬ eternallyLoved creature := fun h => temporal (restriction _ h)

/-- ST I. 20.2, arg. 3 Love of friendship and love of desire. -/
theorem denying_friendship_and_acquisitive_need_excludes_love_of_an_irrational_creature_only_if_those_modes_exhaust_it
    (Kind : Type)
    (animal : Kind)
    (loved reciprocal needed : Kind → Prop)
    (division : ∀ x, loved x → reciprocal x ∨ needed x)
    (nonrational : ¬ reciprocal animal)
    (sufficiency : ¬ needed animal)
    : ¬ loved animal := fun h => (division _ h).elim nonrational sufficiency

/-- ST I. 20.2, arg. 4 The psalm on workers of iniquity. -/
theorem an_unqualified_reading_of_hatred_for_workers_of_iniquity_would_supply_a_counterexample_to_universal_love
    (Kind : Type)
    (offender : Kind)
    (doesWrong hated loved : Kind → Prop)
    (deed : doesWrong offender)
    (psalm : ∀ p, doesWrong p → hated p)
    (unqualified : ∀ p, hated p → ¬ loved p)
    : ¬ (∀ p, loved p) := fun h => unqualified _ (psalm _ deed) (h _)

/-- ST I. 20.2, s. c. Wisdom on the things God has made. -/
theorem wisdoms_description_of_the_maker_excludes_hatred_for_any_work_as_his_work
    (Kind : Type)
    (made existsAsCreature lovedAsWork hatedAsWork : Kind → Prop)
    (provenance : ∀ x, existsAsCreature x → made x)
    (wisdom : ∀ x, made x → lovedAsWork x ∧ ¬ hatedAsWork x)
    : ∀ x, existsAsCreature x → lovedAsWork x ∧ ¬ hatedAsWork x := fun x h => wisdom _ (provenance _ h)

/-- ST I. 20.2, co. The gift of being. -/
theorem the_good_of_existing_itself_supplies_every_actual_creature_with_a_good_willed_for_it
    (Person Kind : Type)
    (existence : Person → Kind)
    (occurs loved : Person → Prop)
    (goodFor willedFor : Kind → Person → Prop)
    (goodBeing : ∀ x, occurs x → goodFor (existence x) x)
    (causation : ∀ x, occurs x → willedFor (existence x) x)
    (loveRule : ∀ p, (∃ g, goodFor g p ∧ willedFor g p) → loved p)
    : ∀ x, occurs x → loved x := by
  intro x h
  exact loveRule x (creative_love_of_existing_things Person Kind existence occurs goodFor willedFor goodBeing causation x h)

/-- ST I. 20.2, co. Two directions of explanation. -/
theorem human_affection_can_follow_an_appraisal_while_divine_love_explains_the_created_goodness_it_bestows
    (Kind : Type)
    (humanAppraisal humanAffection divineGiving createdGood : Kind)
    (explains : Kind → Kind → Prop)
    (response : explains humanAppraisal humanAffection)
    (creation : explains divineGiving createdGood)
    (asymmetry : ∀ a b, explains a b → ¬ explains b a)
    : explains humanAppraisal humanAffection ∧ explains divineGiving createdGood ∧ ¬ explains createdGood divineGiving := ⟨response,creation,asymmetry _ _ creation⟩

/-- ST I. 20.2, ad 1 Dionysius on providential ecstasy. -/
theorem providential_action_for_the_beloved_is_the_relevant_sense_of_going_outside_oneself
    (Kind : Type)
    (god other : Kind)
    (willsGoodFor givesCareTo changesPlaceFor reachesAnother : Kind → Kind → Prop)
    (love : willsGoodFor god other)
    (providence : ∀ a b, willsGoodFor a b → givesCareTo a b)
    (reading : ∀ a b, givesCareTo a b → reachesAnother a b)
    (stability : ¬ changesPlaceFor god other)
    : reachesAnother god other ∧ ¬ changesPlaceFor god other := ⟨reading _ _ (providence _ _ love),stability⟩

/-- ST I. 20.2, ad 2 The proper object of an eternal love. -/
theorem an_eternal_exemplar_can_ground_an_intention_for_a_creature_in_its_own_nature_before_it_exists
    (Kind : Type)
    (work : Kind)
    (planned known natural presentToWisdom lovedAsCreature : Kind → Prop)
    (intention : planned work)
    (art : ∀ w, planned w → known w)
    (before : ∀ w, planned w → ¬ natural w)
    (presence : ∀ w, known w ↔ presentToWisdom w)
    (love : ∀ w, planned w → presentToWisdom w → lovedAsCreature w)
    : lovedAsCreature work ∧ ¬ natural work := by
  have h := lombards_distinction_of_precreation_knowledge_from_natural_existence_applies_to_the_box_in_the_artisans_plan Kind work planned known natural presentToWisdom intention art before presence
  exact ⟨love _ intention h.1,h.2⟩

/-- ST I. 20.2, ad 3 Love for the sake of another. -/
theorem a_nonrational_being_can_be_willed_for_a_rational_recipient_without_supplanting_friendship_or_supplying_a_divine_need
    (Kind : Type)
    (animal rationalBeneficiary : Kind)
    (reciprocal isFriend neededByGod lovedForAnother : Kind → Prop)
    (willedFor : Kind → Kind → Prop)
    (friendship : ∀ x, isFriend x → reciprocal x)
    (nonrational : ¬ reciprocal animal)
    (service : willedFor animal rationalBeneficiary)
    (extension : ∀ x y, willedFor x y → lovedForAnother x)
    (sufficient : ¬ neededByGod animal)
    : ¬ isFriend animal ∧ lovedForAnother animal ∧ ¬ neededByGod animal := ⟨fun h => nonrational (friendship _ h),extension _ _ service,sufficient⟩

/-- ST I. 20.2, ad 4 What God loves and what God hates in one sinner. -/
theorem lombards_creation_goodness_argument_distinguishes_the_sinners_created_nature_from_the_fault_condemned
    (Kind : Type)
    (person fault : Kind)
    (created good loved hated : Kind → Prop)
    (creation : created person)
    (works : ∀ x, created x → good x)
    (goodness : ∀ x, good x → loved x)
    (culpability : hated fault)
    (opposed : ∀ x, hated x → ¬ loved x)
    : (loved person ∧ hated fault) ∧ person ≠ fault := (Lombard.love_of_every_created_good_can_coexist_with_hatred_of_the_fault_committed person fault created good loved hated creation works goodness culpability opposed).2

end Aquinas.Prima
