import Scholasticism.Aquinas.TheOxAndTheMoralPrecept

namespace Aquinas.Prima

/-- ST I. 23.1, arg. 1 How much the Damascene’s exclusion establishes. -/
theorem excluding_determination_of_free_merit_excludes_predestination_only_if_the_plan_requires_compulsion
    (Person Kind : Type)
    (agent : Person)
    (work : Kind)
    (free compelled : Kind → Prop)
    (planned : Person → Prop)
    (accountable : free work)
    (liberty : ∀ e, free e → ¬ compelled e)
    (inference : planned agent → compelled work)
    : ¬ planned agent := fun p => liberty _ accountable (inference p)

/-- ST I. 23.1, arg. 2 Can all ends receive one name?. -/
theorem the_comparison_to_other_creatures_requires_uniform_naming_under_providence
    (Kind : Type)
    (human beast : Kind)
    (governed predestined : Kind → Prop)
    (both : governed human ∧ governed beast)
    (naming : ¬ predestined beast)
    (uniformity : ∀ x y, governed x → governed y → (predestined x ↔ predestined y))
    : ¬ predestined human := fun p => naming ((uniformity _ _ both.1 both.2).mp p)

/-- ST I. 23.1, arg. 3 An angel who never suffered misery. -/
theorem restricting_mercy_to_prior_misery_would_exclude_a_blessed_angel_and_any_subject_transferred_by_the_analogy
    (Kind : Type)
    (angel human : Kind)
    (predestined miserable capable : Kind → Prop)
    (blessed : ¬ miserable angel)
    (narrow : ∀ x, predestined x → miserable x)
    (both : capable human ∧ capable angel)
    (analogy : ∀ x y, capable x → capable y → predestined x → predestined y)
    : ¬ predestined angel ∧ ¬ predestined human := ⟨fun p => blessed (narrow _ p),fun p => blessed (narrow _ (analogy _ _ both.1 both.2 p))⟩

/-- ST I. 23.1, arg. 4 What has been revealed to the saints?. -/
theorem a_hidden_benefit_rules_out_universal_disclosure_and_only_conditionally_excludes_predestination
    (Kind : Type)
    (person : Kind)
    (predestined given disclosed known : Kind → Prop)
    (gift : ∀ x, predestined x → given x)
    (distribute : ∀ x, given x → disclosed x)
    (awareness : ∀ x, disclosed x → known x)
    (ignorance : ¬ known person)
    : ¬ predestined person := fun p => ignorance (awareness _ (distribute _ (gift _ p)))

/-- ST I. 23.1, s. c. From Romans 8:29 to 8:30. -/
theorem pauls_chain_places_the_foreknown_person_among_the_predestined_and_the_called
    (Kind : Type)
    (recipient : Kind)
    (foreknown predestined called : Kind → Prop)
    (people : foreknown recipient)
    (precedingVerse : ∀ x, foreknown x → predestined x)
    (citedVerse : ∀ x, predestined x → called x)
    : ∃ x, predestined x ∧ called x := ⟨recipient,precedingVerse _ people,citedVerse _ (precedingVerse _ people)⟩

/-- ST I. 23.1, co. Two ends within a single order. -/
theorem direction_to_glory_is_a_proper_part_of_providential_direction_when_a_proportionate_end_is_also_present
    (Person Kind : Type)
    (glory naturalEnd : Kind)
    (rational other : Person)
    (destined attainable directed inPlan : Person → Kind → Prop)
    (excess : ∀ x, ¬ attainable x glory)
    (elevation : ∀ x f, destined x f → ¬ attainable x f → directed x f)
    (providence : ∀ x f, directed x f → inPlan x f)
    (supernatural : destined rational glory)
    (ordinary : inPlan other naturalEnd)
    (difference : naturalEnd ≠ glory)
    : (directed rational glory ∧ inPlan rational glory) ∧ ¬ (∀ x f, inPlan x f → f = glory) := by
  have h := direction_to_a_supernatural_end Person Kind glory destined attainable directed inPlan excess elevation providence rational supernatural
  exact ⟨h, fun general => difference (general _ _ ordinary)⟩

/-- ST I. 23.1, ad 1 The sense of predetermination in context. -/
theorem direction_through_a_freely_chosen_good_does_not_impose_the_necessity_rejected_by_damascene
    (Person Kind : Type)
    (agent : Person)
    (work : Kind)
    (predestined : Person → Prop)
    (known free compelled : Kind → Prop)
    (executes : Person → Kind → Prop)
    (plan : predestined agent)
    (execution : executes agent work)
    (voluntary : ∀ x e, predestined x → executes x e → free e)
    (foresight : ∀ x e, executes x e → known e)
    (damascene : ∀ e, free e → ¬ compelled e)
    : known work ∧ ¬ compelled work ∧ ¬ (∀ x e, predestined x → executes x e → compelled e) := by
  have h := damascene _ (voluntary _ _ plan execution)
  exact ⟨foresight _ _ execution,h,fun r => h (r _ _ plan execution)⟩

/-- ST I. 23.1, ad 2 Proper and extended use. -/
theorem an_irrational_creature_with_a_natural_end_falls_outside_the_proper_sense_of_predestination
    (Kind : Type)
    (beast : Kind)
    (governed capable proper extended : Kind → Prop)
    (care : governed beast)
    (natural : ¬ capable beast)
    (definitionOfProper : ∀ x, proper x → capable x)
    (extendedUse : ∀ x, governed x → extended x)
    : extended beast ∧ ¬ proper beast ∧ ¬ (∀ x, extended x → proper x) := by
  have e := extendedUse _ care
  have p : ¬ proper beast := fun h => natural (definitionOfProper _ h)
  exact ⟨e,p,fun r => p (r _ e)⟩

/-- ST I. 23.1, ad 3 The terminus of whitening. -/
theorem different_initial_colors_can_share_a_single_species_of_whitening
    (Person Kind : Type)
    (first second : Person)
    (white : Kind)
    (start finish species : Person → Kind)
    (classification : Kind → Kind)
    (initials : start first ≠ start second)
    (results : finish first = white ∧ finish second = white)
    (terminus : ∀ x, species x = classification (finish x))
    : species first = species second ∧ start first ≠ start second := ⟨(terminus _).trans ((congrArg classification (results.1.trans results.2.symm)).trans (terminus _).symm),initials⟩

/-- ST I. 23.1, ad 3 An unowed gift to the blessed angel. -/
theorem a_blessed_angel_can_receive_an_unowed_good_and_so_exemplify_the_broader_sense_of_mercy
    (Kind : Type)
    (angel : Kind)
    (benefit miserable relieved governed excess broadMercy : Kind → Prop)
    (given : benefit angel)
    (blessed : ¬ miserable angel)
    (strict : ∀ p, relieved p → miserable p)
    (government : governed angel)
    (unowed : excess angel)
    (wide : ∀ x, benefit x → excess x → broadMercy x)
    : broadMercy angel ∧ ¬ (∀ x, benefit x → relieved x) := by
  have h := the_wide_use_of_mercy_in_every_work_cannot_be_replaced_by_the_relief_of_preexisting_misery Kind angel benefit miserable relieved governed given blessed strict government
  exact ⟨wide _ given unowed,h.2⟩

/-- ST I. 23.1, ad 4 Privilege and the risks of publicity. -/
theorem an_exceptional_disclosure_does_not_make_universal_disclosure_prudent
    (Kind : Type)
    (privileged excluded chosen : Kind)
    (special general wouldDespair wouldNeglect : Kind → Prop)
    (exceptional : special privileged)
    (despair : general excluded → wouldDespair excluded)
    (negligence : general chosen → wouldNeglect chosen)
    (prudence : ¬ (wouldDespair excluded ∨ wouldNeglect chosen))
    : (∃ x, special x) ∧ ¬ general excluded ∧ ¬ general chosen ∧ ¬ (∀ x, general x) := ⟨⟨privileged,exceptional⟩,(fun h => prudence (Or.inl (despair h))),(fun h => prudence (Or.inr (negligence h))),fun all => prudence (Or.inl (despair (all _)))⟩

end Aquinas.Prima
