import Scholasticism.Aquinas.TheUniversalGoodFriendshipAndTheTwoCities

namespace Aquinas.Prima

/-- ST I. 61.1, arg. 1 An inference from silence. -/
theorem an_omitted_name_excludes_angelic_creation_only_if_the_genesis_account_names_every_creature_expressly
    (Kind : Type)
    (angel : Kind)
    (made named : Kind → Prop)
    (silence : ¬ named angel)
    (exhaust : ∀ k, made k → named k)
    : ¬ made angel := by
  exact fun h => silence (exhaust _ h)

/-- ST I. 61.1, arg. 2 The closing argument of Metaphysics VIII. -/
theorem excluding_a_cause_of_composite_unity_excludes_every_cause_of_angelic_existence_only_if_the_two_classes_of_cause_are_coextensive
    (Person : Type)
    (angel : Person)
    (immaterial : Person → Prop)
    (produces unifiesPartsOf : Person → Person → Prop)
    (form : immaterial angel)
    (simple : ∀ x, immaterial x → (∀ c, ¬ unifiesPartsOf c x))
    (generalization : ∀ c x, produces c x → unifiesPartsOf c x)
    : ¬ (∃ c, produces c angel) := by
  rintro ⟨c,p⟩
  exact simple _ form _ (generalization _ _ p)

/-- ST I. 61.1, arg. 3 Does the agent always give a form?. -/
theorem the_restriction_of_all_efficient_production_to_giving_form_to_a_recipient_would_exclude_production_of_a_subsistent_form
    (Person Kind : Type)
    (angel : Person)
    (produces : Person → Person → Prop)
    (receives : Person → Kind → Prop)
    (subsistence : ∀ f, ¬ receives angel f)
    (pattern : ∀ c x, produces c x → (∃ f, receives x f))
    : ¬ (∃ c, produces c angel) := by
  rintro ⟨c,p⟩
  obtain ⟨f,h⟩ := pattern _ _ p
  exact subsistence _ h

/-- ST I. 61.1, s. c. The scope of the pronoun in Psalm 148. -/
theorem the_creative_predicate_at_the_close_of_the_psalms_heavenly_list_applies_to_the_angels_already_addressed
    (Person : Type)
    (angel : Person)
    (namedInList inPlural made addressed : Person → Prop)
    (listed : namedInList angel)
    (range : ∀ x, namedInList x → inPlural x)
    (praise : ∀ x, namedInList x → addressed x)
    (commanded : ∀ x, inPlural x → made x)
    : (addressed angel ∧ made angel) ∧ ¬ (∀ x, namedInList x → ¬ made x) := by
  have m := commanded _ (range _ listed)
  exact ⟨⟨praise _ listed,m⟩,fun all => all _ listed m⟩

/-- ST I. 61.1, co. Subsistence and participation. -/
theorem subsisting_as_a_form_does_not_make_an_angel_subsistent_existence_itself
    (Person : Type)
    (angel god : Person)
    (isAngel beingItself participates subsistingForm : Person → Prop)
    (receivedFrom : Person → Person → Prop)
    (a : isAngel angel)
    (form : subsistingForm angel)
    (creature : ∀ x, isAngel x → x ≠ god)
    (unique : ∀ x, beingItself x → x = god)
    (division : ∀ x, beingItself x ∨ participates x)
    (source : ∀ x, participates x → receivedFrom x god)
    : (subsistingForm angel ∧ ¬ beingItself angel) ∧ (participates angel ∧ receivedFrom angel god) := by
  have e : ¬ beingItself angel := fun h => creature _ a (unique _ h)
  have d := angelic_being_is_received_from_god Person god isAngel beingItself participates receivedFrom creature unique division source angel a
  exact ⟨⟨form,e⟩,(division angel).resolve_left e,d⟩

/-- ST I. 61.1, ad 1 Heaven, light and the completed works. -/
theorem the_created_angels_fall_within_the_finished_works_even_if_the_opening_narrative_only_signifies_them_indirectly
    (Person : Type)
    (angel : Person)
    (made finished expresslyNamed : Person → Prop)
    (work : made angel)
    (completion : ∀ x, made x → finished x)
    (wording : ¬ expresslyNamed angel)
    : (finished angel ∧ ¬ expresslyNamed angel) ∧ ¬ (∀ x, finished x → expresslyNamed x) := by
  have f := completion _ work
  exact ⟨⟨f,wording⟩,fun all => wording (all _ f)⟩

/-- ST I. 61.1, ad 1 Why the teacher might withhold the name. -/
theorem a_pedagogical_reason_to_withhold_an_explicit_name_can_coexist_with_a_true_indirect_sign_for_its_referent
    (Person Kind : Type)
    (audience : Person)
    (angel : Kind)
    (leadsToIdolatry withholds signifies : Person → Kind → Prop)
    (risk : leadsToIdolatry audience angel)
    (prudence : ∀ a k, leadsToIdolatry a k → withholds a k)
    (sign : signifies audience angel)
    : (withholds audience angel ∧ signifies audience angel) ∧ ¬ (∀ a k, withholds a k → ¬ signifies a k) := by
  have w := prudence _ _ risk
  exact ⟨⟨w,sign⟩,fun f => f _ _ w sign⟩

/-- ST I. 61.1, ad 2 Three different causal questions. -/
theorem production_of_an_entire_immaterial_substance_supplies_an_efficient_cause_without_a_cause_that_unites_parts_or_changes_matter
    (Person : Type)
    (angel god : Person)
    (made fromMaterial hasUnifyingCause : Person → Prop)
    (priorMaterialFor produces : Person → Person → Prop)
    (creation : made angel)
    (whole : produces god angel)
    (simple : ¬ hasUnifyingCause angel)
    (change : ∀ x, fromMaterial x → (∃ m, priorMaterialFor m x))
    (scope : ∀ m x, made x → ¬ priorMaterialFor m x)
    : (produces god angel ∧ ¬ fromMaterial angel ∧ ¬ hasUnifyingCause angel) ∧ ¬ (∀ c x, produces c x → fromMaterial x ∨ hasUnifyingCause x) := by
  have n := making_from_matter_cannot_exhaust_universal_production Person made fromMaterial priorMaterialFor change scope angel creation
  exact ⟨⟨whole,n,simple⟩, fun all => (all _ _ whole).elim n simple⟩

/-- ST I. 61.1, ad 3 Application to the third objection. -/
theorem the_angel_produced_as_a_whole_supplies_a_counterexample_to_every_agents_imparting_a_further_form_to_its_product
    (Person Kind : Type)
    (angel god : Person)
    (produces : Person → Person → Prop)
    (receivesForm : Person → Kind → Prop)
    (whole : produces god angel)
    (subsistence : ∀ f, ¬ receivesForm angel f)
    : (∃ c, produces c angel) ∧ ¬ (∀ c x, produces c x → (∃ f, receivesForm x f)) := by
  refine ⟨⟨god,whole⟩,?_⟩
  intro all
  obtain ⟨f,r⟩ := all _ _ whole
  exact subsistence _ r

end Aquinas.Prima
