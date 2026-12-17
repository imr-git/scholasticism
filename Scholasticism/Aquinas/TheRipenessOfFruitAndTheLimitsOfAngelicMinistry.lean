import Scholasticism.Aquinas.TheWhitenessOfAThingAndTheComingToBeOfASubsistentSoul

namespace Aquinas.Prima

/-- ST I. 90.3, arg. 1 The sun’s activity and the hierarchy of spirits. -/
theorem the_suns_action_on_a_receiving_body_does_not_make_causal_mediation_uniform_across_every_order
    (Process : Type)
    (growth origination : Process)
    (ordered needsSubject : Process → Prop)
    (ranks : ordered growth ∧ ordered origination)
    (difference : needsSubject growth ∧ ¬ needsSubject origination)
    : (ordered growth ∧ needsSubject growth) ∧ (ordered origination ∧ ¬ needsSubject origination) ∧ ¬ (∀ x, ordered x → needsSubject x) := by
  exact ⟨⟨ranks.1,difference.1⟩,⟨ranks.2,difference.2⟩,fun all => difference.2 (all _ ranks.2)⟩

/-- ST I. 90.3, arg. 2 The direction of angelic guidance. -/
theorem the_good_can_be_the_same_origin_and_end_while_the_messenger_leading_a_soul_to_it_has_no_part_in_giving_that_soul_its_being
    (Agent Soul : Type)
    (angel god : Agent)
    (soul : Soul)
    (directsTo : Agent → Soul → Agent → Prop)
    (givesBeing : Agent → Soul → Prop)
    (guide : directsTo angel soul god)
    (source : givesBeing god soul)
    (exclusive : ∀ x, givesBeing x soul → x = god)
    (creature : angel ≠ god)
    : (directsTo angel soul god ∧ ¬ givesBeing angel soul) ∧ givesBeing god soul ∧ ¬ (∀ x, directsTo x soul god → givesBeing x soul) := by
  have no := fun h => creature (exclusive _ h)
  exact ⟨⟨guide,no⟩,source,fun all => no (all _ guide)⟩

/-- ST I. 90.3, arg. 3 Aristotle’s criterion of ripe fruit. -/
theorem the_mature_fruits_power_to_reproduce_its_own_kind_does_not_make_rank_sufficient_for_creating_an_inferior_kind
    (Kind : Type)
    (fruit angel humanSoul : Kind)
    (rank : Kind → Nat)
    (reproduces creates : Kind → Kind → Prop)
    (ripe : reproduces fruit fruit)
    (order : rank humanSoul < rank angel)
    (creature : ¬ creates angel humanSoul)
    : reproduces fruit fruit ∧ angel ≠ humanSoul ∧ ¬ (∀ x y, rank y < rank x → creates x y) := by
  refine ⟨ripe,fun eq => (Nat.lt_irrefl _) (eq ▸ order),fun law => creature (law _ _ order)⟩

/-- ST I. 90.3, s. c. The agent named in Genesis 2:7. -/
theorem the_breath_clause_names_god_as_giver_of_life_while_excluding_a_created_maker_requires_an_additional_causal_premise
    (Agent : Type)
    (god angel : Agent)
    (named givesLife creates : Agent → Prop)
    (text : named god ∧ givesLife god)
    (separate : angel ≠ god)
    (thisEffect : ∀ x, givesLife x → creates x)
    (first : ∀ x, creates x → x = god)
    : (named god ∧ creates god) ∧ ¬ givesLife angel ∧ (∀ x, givesLife x → x = god) := by
  have only := fun x h => first x (thisEffect x h)
  exact ⟨⟨text.1,thisEffect _ text.2⟩,fun h => separate (only _ h),only⟩

/-- ST I. 90.3, co. The proposed instrument acting in divine power. -/
theorem a_secondary_agent_that_needs_a_prior_subject_cannot_be_the_creative_instrument_of_the_souls_origin
    (Agent Matter : Type)
    (god angel : Agent)
    (creates principal instrumental : Agent → Prop)
    (usesSubject : Agent → Matter → Prop)
    (modes : ∀ x, creates x → principal x ∨ instrumental x)
    (primary : ∀ x, principal x → creates x → x = god)
    (tool : ∀ x, instrumental x → (∃ m, usesSubject x m))
    (noMaterial : ∀ x m, creates x → ¬ usesSubject x m)
    (distinct : angel ≠ god)
    : (∀ x, creates x → x = god) ∧ ¬ creates angel := by
  have only := creation_excludes_an_independently_creating_instrument Agent Matter god creates principal instrumental usesSubject modes primary tool noMaterial
  exact ⟨only,fun h => distinct (only _ h)⟩

/-- ST I. 90.3, co. From the manner of production to the actual producer. -/
theorem the_actual_production_of_the_soul_and_the_exclusion_of_every_other_creator_jointly_identify_its_immediate_cause
    (Agent Soul : Type)
    (god angel : Agent)
    (soul : Soul)
    (produces creates : Agent → Soul → Prop)
    (actual : ∃ x, produces x soul)
    (mode : ∀ x, produces x soul → creates x soul)
    (first : ∀ x y, creates x y → x = god)
    (distinct : angel ≠ god)
    : (produces god soul ∧ creates god soul) ∧ ¬ produces angel soul := by
  have h := the_soul_has_no_created_maker_as_intermediate_creator Agent Soul god soul produces creates actual mode first
  exact ⟨⟨h.1,mode _ h.1⟩,fun a => distinct (h.2 _ a)⟩

/-- ST I. 90.3, ad 1 The reply shared by three objections. -/
theorem the_single_reply_classifies_producing_a_peer_producing_a_lesser_body_and_guiding_an_inferior_as_subject_presupposing_actions
    (Act : Type)
    (peer lower guidance creation : Act)
    (changes needsSubject : Act → Prop)
    (examples : changes peer ∧ changes lower ∧ changes guidance)
    (subject : ∀ x, changes x → needsSubject x)
    (noneGiven : ¬ needsSubject creation)
    : (needsSubject peer ∧ needsSubject lower ∧ needsSubject guidance) ∧ (creation ≠ peer ∧ creation ≠ lower ∧ creation ≠ guidance) := by
  have a := subject _ examples.1
  have b := subject _ examples.2.1
  have c := subject _ examples.2.2
  exact ⟨⟨a,b,c⟩,fun eq => noneGiven (eq.symm ▸ a),fun eq => noneGiven (eq.symm ▸ b),fun eq => noneGiven (eq.symm ▸ c)⟩

end Aquinas.Prima
