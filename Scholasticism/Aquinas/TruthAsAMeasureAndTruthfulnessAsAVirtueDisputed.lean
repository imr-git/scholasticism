import Scholasticism.Aquinas.PersonalFaultCommunalConsequencesAndTheLimitsOfJudgmentDisputed
import Scholasticism.Aquinas.TruthAndManifestation
import Scholasticism.Aquinas.Truth

namespace Aquinas.TruthAsAMeasureAndTruthfulnessAsAVirtueDisputed

/-- II-II.109.1, arg. 1. The objection starts from the priority of faith’s object. Applying its conclusion to truthfulness as a virtue also requires taking the object and the disposition to speak truly under the same description. -/
theorem the_priority_of_truth_as_faiths_object_excludes_it_from_being_the_habit_only_under_that_same_description
    {X : Type}
    (priorTo distinctFrom : X → X → Prop)
    (truth faith : X)
    (objectPriority : priorTo truth faith)
    (distinction : ∀ a b, priorTo a b → distinctFrom a b) :
    distinctFrom truth faith := distinction truth faith objectPriority

/-- II-II.109.1, arg. 2. The objection cites Proverbs 27 and Isaiah 3. Its cases concern praising oneself without cause or boasting about wrongdoing, and so challenge an inference from mere true content to a good act of speaking. -/
theorem the_criticism_of_self_praise_shows_that_true_content_alone_is_insufficient_for_a_virtuous_utterance
    {A : Type}
    (trueContent virtuousAct : A → Prop)
    (selfPraise : A)
    (accuracy : trueContent selfPraise)
    (inopportune : ¬ virtuousAct selfPraise) :
    ¬ (∀ a, trueContent a → virtuousAct a) := fun h => inopportune (h selfPraise accuracy)

/-- II-II.109.1, arg. 3. The objector enumerates theological, intellectual, and moral virtue and denies each classification. Its conclusion depends especially on the further claim that saying more truth can never exceed a fitting measure. -/
theorem the_third_objection_eliminates_each_available_class_only_if_its_denial_of_a_moral_mean_holds
    {V : Type}
    (virtue theological intellectual moral : V → Prop)
    (truthfulness : V)
    (division : ∀ v, virtue v → theological v ∨ intellectual v ∨ moral v)
    (notTheological : ¬ theological truthfulness)
    (notIntellectual : ¬ intellectual truthfulness)
    (allegedNoMean : ¬ moral truthfulness) :
    ¬ virtue truthfulness := fun h => (division truthfulness h).elim notTheological (fun rest => rest.elim notIntellectual allegedNoMean)

/-- II-II.109.1, s. c.. The contrary appeals to the entries in Ethics 2 and 4. Its claim about a listed virtue is distinct from the metaphysical issue concerning truth as an object of the intellect. -/
theorem aristotles_listing_in_the_ethics_provides_a_textual_basis_for_the_virtue_classification
    {V : Type}
    (listedAmongVirtues classedAsVirtue : V → Prop)
    (truthfulness : V)
    (ethics : listedAmongVirtues truthfulness)
    (classification : ∀ v, listedAmongVirtues v → classedAsVirtue v) :
    classedAsVirtue truthfulness := classification truthfulness ethics

/-- II-II.109.1, ad 1. Aquinas restricts the first objection to truth in the first sense. The answer explicitly refers to the First Part. That discussion gives the case of a work called true in relation to the intellect that measures it, independently of an accidental observer. -/
theorem the_first_part_supplies_a_case_of_truth_as_conformity_of_a_work_to_its_measure
    {E F : Type}
    (work : E)
    (maker spectator : F)
    (originates conforms trueRelative : E → F → Prop)
    (art : originates work maker)
    (measure : ∀ x i, originates x i → conforms x i → trueRelative x i)
    (achieved : conforms work maker)
    (observer : ¬ originates work spectator) :
    trueRelative work maker ∧ ¬ originates work spectator := Aquinas.Prima.truth_of_a_work_through_its_principal_intellect E F work maker spectator originates conforms trueRelative art measure achieved observer

/-- II-II.109.1, ad 2. Aquinas gives the case of groundless self-praise. The earlier moral theorem applies with true self-expression as the fitting object and a missing proper occasion as the circumstance. -/
theorem a_factually_accurate_self_report_can_lack_the_circumstances_required_for_a_good_act
    {A C : Type}
    (fittingObject entirelyGood : A → Prop)
    (required observed : A → C → Prop)
    (speech : A)
    (occasion : C)
    (accurate : fittingObject speech)
    (needed : required speech occasion)
    (omitted : ¬ observed speech occasion)
    (fullness : ∀ x c, entirelyGood x → required x c → observed x c) :
    fittingObject speech ∧ ¬ entirelyGood speech := Aquinas.MoralGoodness.circumstance_can_spoil_an_objectively_fitting_act fittingObject entirelyGood required observed speech occasion accurate needed omitted fullness

/-- II-II.109.1, ad 3. The reply distinguishes equality to what is present from the fitting manner and time of saying it. A true statement made at the wrong time can satisfy one of these two requirements while failing the other. -/
theorem truthful_self_description_has_a_mean_of_quantity_and_a_distinct_mean_of_occasion
    {A : Type}
    (amountAccurate fittingOccasion completeVirtuousAct : A → Prop)
    (untimely : A)
    (exact : amountAccurate untimely)
    (outOfTime : ¬ fittingOccasion untimely)
    (moralCondition : ∀ a, completeVirtuousAct a → fittingOccasion a) :
    amountAccurate untimely ∧ ¬ completeVirtuousAct untimely := ⟨exact, fun h => outOfTime (moralCondition untimely h)⟩

/-- II-II.109.2, arg. 1. The objector reasons from the true and the good being convertible to the same generality of truthfulness and goodness. Coextension is the premise. The inference about the character of virtues requires a separate step. -/
theorem the_objection_takes_convertibility_in_subject_as_identity_of_every_formal_description
    {T : Type}
    (trueOf goodOf : T → Prop)
    (convertible : ∀ t, trueOf t ↔ goodOf t) :
    (∀ t, trueOf t → goodOf t) ∧ ∀ t, goodOf t → trueOf t := ⟨fun t => (convertible t).mp, fun t => (convertible t).mpr⟩

/-- II-II.109.2, arg. 2. The objector observes that each virtue manifests itself through action. One can distinguish this evidential consequence from the intention that would classify the act as one of truthfulness. -/
theorem an_act_of_courage_can_manifest_a_habit_without_disclosure_being_its_intended_good
    {A : Type}
    (manifestsHabit aimsAtDisclosure : A → Prop)
    (braveAct : A)
    (display : manifestsHabit braveAct)
    (differentEnd : ¬ aimsAtDisclosure braveAct) :
    ¬ (∀ a, manifestsHabit a → aimsAtDisclosure a) := fun h => differentEnd (h braveAct display)

/-- II-II.109.2, arg. 3. The objection cites Isaiah 38 about an upright life. Reading truth in that sense yields a broad extension without deciding the scope of the virtue governing signs about oneself. -/
theorem the_appeal_to_isaiahs_walking_in_truth_would_extend_the_language_of_right_living_to_every_act_of_virtue
    {A : Type}
    (virtuousAct uprightLiving truthOfLife : A → Prop)
    (rectitude : ∀ a, virtuousAct a → uprightLiving a)
    (isaiahReading : ∀ a, uprightLiving a → truthOfLife a) :
    ∀ a, virtuousAct a → truthOfLife a := fun a h => isaiahReading a (rectitude a h)

/-- II-II.109.2, arg. 4. The objector compares truthfulness and simplicity through their opposition to simulation. A shared contrary does not by that fact specify every extension of the terms. -/
theorem a_shared_opposition_to_pretence_identifies_simplicity_with_truthfulness_only_if_every_other_feature_matches
    {V F : Type}
    (opposedTo : V → F → Prop)
    (truthfulness simplicity : V)
    (pretense : F)
    (first : opposedTo truthfulness pretense)
    (other : opposedTo simplicity pretense)
    (criterion : ∀ v w f, opposedTo v f → opposedTo w f → v = w) :
    truthfulness = simplicity := criterion truthfulness simplicity pretense first other

/-- II-II.109.2, s. c.. The contrary uses the placement of truthfulness alongside other virtues. This supports a claim of classification subject to how a separate place in the enumeration is understood. -/
theorem the_enumeration_in_ethics_two_treats_truthfulness_as_a_distinct_entry
    {V : Type}
    (separatelyEnumerated classedAsSpecial : V → Prop)
    (truthfulness : V)
    (ethics : separatelyEnumerated truthfulness)
    (division : ∀ v, separatelyEnumerated v → classedAsSpecial v) :
    classedAsSpecial truthfulness := division truthfulness ethics

/-- II-II.109.2, ad 1. Aquinas grants convertibility in subject while distinguishing the perfection of intellect from the aspect of appetibility. The two First Part arguments share being as their middle term. Their combination yields coextension without an assumption identifying intellect with appetite. -/
theorem the_first_parts_results_on_being_truth_and_goodness_yield_their_convertibility_in_subject
    {E : Type}
    (being knowable trueOfThing actual perfect appetible good : E → Prop)
    (intelligibility : ∀ x, being x ↔ knowable x)
    (truthAccount : ∀ x, trueOfThing x ↔ knowable x)
    (esse : ∀ x, being x ↔ actual x)
    (act : ∀ x, actual x ↔ perfect x)
    (appetite : ∀ x, perfect x ↔ appetible x)
    (goodAccount : ∀ x, appetible x ↔ good x) :
    ∀ x, trueOfThing x ↔ good x := fun x => (Aquinas.Prima.truth_and_being_are_convertible E being knowable trueOfThing intelligibility truthAccount x).symm.trans (Aquinas.Prima.convertibility_of_good_and_being E being actual perfect appetible good esse act appetite goodAccount x)

/-- II-II.109.2, ad 2. Aquinas uses the brave person as his example. The intended good is acting courageously, while the act can reveal the habit to others even where such disclosure was no part of the principal aim. -/
theorem signifying_courage_in_action_can_be_a_consequence_distinct_from_what_is_intended_for_its_own_sake
    {A G : Type}
    (primaryEnd : A → G)
    (manifests : A → G → Prop)
    (bravery disclosure : G)
    (act : A)
    (purpose : primaryEnd act = bravery)
    (observed : manifests act disclosure)
    (distinct : bravery ≠ disclosure) :
    manifests act disclosure ∧ primaryEnd act ≠ disclosure := ⟨observed, fun h => distinct (purpose.symm.trans h)⟩

/-- II-II.109.2, ad 3. The reply reads upright life through its rule, divine law. A righteous act with an independent intended good can conform to that rule without having manifestation as its particular end. -/
theorem the_truth_of_a_life_concerns_conformity_to_its_rule_while_truthfulness_intends_a_sign_to_another
    {A : Type}
    (conformsToDivineLaw intendsManifestation : A → Prop)
    (righteousAct : A)
    (measure : conformsToDivineLaw righteousAct)
    (distinctIntent : ¬ intendsManifestation righteousAct) :
    ¬ (∀ a, conformsToDivineLaw a → intendsManifestation a) := fun h => distinctIntent (h righteousAct measure)

/-- II-II.109.2, ad 4. Aquinas assigns simplicity a circumscribed role in rectifying intention. When what is professed coincides with the intended end, the particular duplicity described by a mismatch is excluded. -/
theorem simplicity_excludes_a_mismatch_between_the_intended_and_professed_end
    {A G : Type}
    (professes intends : A → G)
    (duplicity : A → Prop)
    (candid : A)
    (simple : professes candid = intends candid)
    (mismatch : ∀ a, duplicity a → professes a ≠ intends a) :
    ¬ duplicity candid := fun h => mismatch candid h simple

end Aquinas.TruthAsAMeasureAndTruthfulnessAsAVirtueDisputed
