import Scholasticism.Aquinas.FittingnessOfIncarnation
import Scholasticism.Aquinas.AdoptionAndPredestination

namespace Aquinas.ThePredestinationOfChrist

/-- III.24.1 arg. 1, s.c., and ad 1. Ephesians speaks of our adoption. Romans as read by Aquinas speaks of Christ. The personal unity established in III.23.4 gives a counterexample to making every predestined person an adoptive child. -/
theorem the_predestination_of_a_natural_son_refutes_the_unrestricted_adoption_reading {Person : Type}
    (word man disciple : Person)
    (natural participated adopted predestined : Person → Prop)
    (same : word = man)
    (sonship : natural word)
    (proper : ∀ x, natural x → ¬ participated x)
    (likeness : ∀ x, adopted x → participated x)
    (romans : predestined man)
    (ephesians : adopted disciple) :
    natural man ∧ man ≠ disciple ∧ ¬ (∀ x, predestined x → adopted x) := by
  obtain ⟨son, no⟩ := Aquinas.AdoptionAndPredestination.one_natural_son_cannot_be_adopted_under_another_designation word man natural participated adopted same sonship proper likeness
  exact ⟨son, fun h => no (h ▸ ephesians), fun h => no (h _ romans)⟩

/-- III.24.1 arg. 2 and ad 2. Aquinas admits a paraphrase about the ordination of a union of the human nature. In his preferred reading the subject directed to an end is the acting person. The paraphrase cannot make the nature itself a personal son. -/
theorem the_recipient_of_union_and_the_person_directed_to_an_end_have_different_logical_roles {Subject : Type}
    (nature person : Subject)
    (united directed naturalSon belongsToPerson : Subject → Prop)
    (recipient : united nature)
    (nonpersonal : ¬ belongsToPerson nature)
    (agent : directed person)
    (identity : naturalSon person)
    (directedAgents : ∀ x, directed x → belongsToPerson x)
    (filiation : ∀ x, naturalSon x → belongsToPerson x) :
    naturalSon person ∧ nature ≠ person ∧ (united nature ∧ ¬ directed nature ∧ ¬ naturalSon nature) ∧ ¬ (∀ x, united x → directed x) := by
  have no := fun h => nonpersonal (directedAgents _ h)
  exact ⟨identity, fun h => nonpersonal (h ▸ directedAgents _ agent), ⟨recipient, no, fun h => nonpersonal (filiation _ h)⟩, fun h => no (h _ recipient)⟩

/-- III.24.1 co. and ad 3. Prior ordination attaches to the union. Unlike a new acquisition of sonship, it is compatible with sonship antecedent to the human mode of existence. -/
theorem the_temporal_union_can_be_ordained_without_giving_the_sons_person_a_beginning {Effect : Type}
    (union : Effect)
    (ordered : Bool → Effect → Prop)
    (gracious predestined : Effect → Prop)
    (sonAt humanAt : Bool → Prop)
    (presentOrder : ordered true union)
    (immutable : ∀ e, ordered true e → ordered false e)
    (gift : gracious union)
    (definitionOf : ∀ e, ordered false e → gracious e → predestined e)
    (eternalSon : ∀ t, sonAt t)
    (earlier : ¬ humanAt false)
    (later : humanAt true) :
    predestined union ∧ ordered false union ∧ (¬ (sonAt false ∧ humanAt false) ∧ (sonAt true ∧ humanAt true)) ∧ ¬ (¬ sonAt false ∧ sonAt true) := by
  obtain ⟨prior, ordained⟩ := Aquinas.AdoptionAndPredestination.the_temporal_grace_of_union_falls_under_prior_ordination union ordered gracious predestined presentOrder immutable gift definitionOf
  exact ⟨ordained, prior, ⟨fun h => earlier h.2, eternalSon _, later⟩, fun h => h.1 (eternalSon _)⟩

/-- III.24.1 ad 3. One reading reported by Aquinas places the newness in manifestation. Recognition can begin between two occasions while the beatitude that is the proper end of predestination is present on both. -/
theorem a_change_in_human_recognition_need_not_be_a_change_in_christs_beatitude {Occasion : Type}
    (earlier later : Occasion)
    (recognized blessed : Occasion → Prop)
    (hidden : ¬ recognized earlier)
    (manifest : recognized later)
    (independent : ∀ t, blessed t) :
    earlier ≠ later ∧ blessed earlier ∧ blessed later ∧ ¬ (∀ t, blessed t ↔ recognized t) := by
  exact ⟨fun h => hidden (h ▸ manifest), independent _, independent _, fun h => hidden ((h _).mp (independent _))⟩

/-- III.24.2 arg. 1 and ad 1. The human respect can modify what makes the ordination gratuitous and prior. It can instead be placed inside the content as the reason for sonship. These readings disagree in a case satisfying the first alone. -/
theorem restricting_the_reason_for_ordination_differs_from_restricting_the_predicated_filiation {Respect : Type}
    (human divine : Respect)
    (giftBegins sonBy : Respect → Prop)
    (ordains : (Respect → Prop) → Prop)
    (humanGift : giftBegins human)
    (noDivineGift : ¬ giftBegins divine)
    (byNature : sonBy divine)
    (notByHumanity : ¬ sonBy human)
    (reliable : ∀ P, ordains P → P human) :
    human ≠ divine ∧ (giftBegins human ∧ sonBy divine) ∧ ¬ ordains sonBy ∧ ¬ (∀ r, giftBegins r → sonBy r) := by
  exact ⟨fun eq => noDivineGift (eq ▸ humanGift), ⟨humanGift, byNature⟩, fun h => notByHumanity (reliable _ h), fun h => notByHumanity (h _ humanGift)⟩

/-- III.24.2 arg. 2 and ad 2. Socrates can laugh by a power belonging to his species. A nature’s receptivity to a particular elevation does not confer it on all members. -/
theorem one_human_nature_can_receive_a_gift_which_the_species_does_not_confer {Person : Type}
    (christ socrates : Person)
    (human canLaugh receptive hasUnion : Person → Prop)
    (one : human christ)
    (other : human socrates)
    (specific : ∀ p, human p → canLaugh p)
    (capable : receptive christ)
    (given : hasUnion christ)
    (without : ¬ hasUnion socrates) :
    christ ≠ socrates ∧ (canLaugh christ ∧ canLaugh socrates) ∧ (receptive christ ∧ hasUnion christ) ∧ ¬ (∀ p, human p → hasUnion p) := by
  exact ⟨fun eq => without (eq ▸ given), ⟨specific _ one, specific _ other⟩, ⟨capable, given⟩, fun all => without (all _ other)⟩

/-- III.24.2 s.c., co. and ad 3. Augustine’s formulation speaks of the same incarnate person under both titles. The free gift elevates the nature received. Interchanging titles does not interchange the giver and the recipient of elevation. -/
theorem one_assumption_grounds_two_concrete_titles_and_has_one_recipient_of_exaltation {Nature Person : Type}
    (sonOfGod sonOfMan : Person)
    (human divine : Nature)
    (subsistsIn : Person → Nature → Prop)
    (elevated : Nature → Prop)
    (same : sonOfGod = sonOfMan)
    (assumed : subsistsIn sonOfMan human)
    (eternally : subsistsIn sonOfGod divine)
    (gift : elevated human)
    (immutable : ¬ elevated divine) :
    subsistsIn sonOfGod human ∧ subsistsIn sonOfMan divine ∧ human ≠ divine ∧ ¬ (∀ n, subsistsIn sonOfGod n → elevated n) := by
  exact ⟨same ▸ assumed, same ▸ eternally, fun eq => immutable (eq ▸ gift), fun all => immutable (all _ eternally)⟩

/-- III.24.3 arg. 1–2, co. and ad 1–2. A prior pattern and a route to acquiring knowledge cannot be conditions on the one eternal divine act. They must be assessed at the level where imitation is asserted. -/
theorem an_exemplar_among_effects_implies_no_prior_decree_or_acquisition_of_divine_knowledge {Decree Effect : Type}
    (christ ours : Effect)
    (decree : Effect → Decree)
    (images : Effect → Effect → Prop)
    (gracious : Effect → Prop)
    (precedes instructs : Decree → Decree → Prop)
    (one : decree christ = decree ours)
    (pattern : images ours christ)
    (proper : ∀ x, ¬ images x x)
    (union : gracious christ)
    (adoption : gracious ours)
    (noPrior : ∀ d, ¬ precedes d d)
    (noLearning : ∀ d, ¬ instructs d d) :
    christ ≠ ours ∧ (gracious christ ∧ gracious ours) ∧ ¬ precedes (decree christ) (decree ours) ∧ ¬ instructs (decree christ) (decree ours) := by
  obtain ⟨same, distinct, _, g, h⟩ := Aquinas.AdoptionAndPredestination.one_divine_act_can_order_distinct_exemplar_and_image christ ours decree one images gracious pattern proper union adoption
  exact ⟨distinct, ⟨g, h⟩, fun k => noPrior _ (same ▸ k), fun k => noLearning _ (same ▸ k)⟩

/-- III.24.3 arg. 3, s.c., co. and ad 3. Romans 8 assigns imitation of the Son; John 1 supplies reception from his fullness. Participation resembles its exemplar in a determinate respect while preserving different modes of filiation. -/
theorem participated_filiation_can_imitate_natural_sonship_without_reproducing_every_feature {Person : Type}
    (son child : Person)
    (filial gracious adoption priorMerit : Person → Prop)
    (resembles : Person → Person → Prop)
    (sonship : filial son)
    (heir : adoption child)
    (share : ∀ p, adoption p → filial p ∧ resembles p son)
    (natural : ¬ adoption son)
    (giftUnion : gracious son)
    (giftAdoption : gracious child)
    (unmerited : ¬ priorMerit son) :
    resembles child son ∧ (filial child ∧ filial son) ∧ (gracious son ∧ gracious child) ∧ ¬ priorMerit son ∧ ¬ (∀ P : Person → Prop, P child ↔ P son) := by
  obtain ⟨f, like⟩ := share _ heir
  exact ⟨like, ⟨f, sonship⟩, ⟨giftUnion, giftAdoption⟩, unmerited, fun all => natural ((all adoption).mp heir)⟩

/-- III.24.4 arg. 1 and 2, s.c., co. and the common reply. Ephesians assigns the decree to divine will and adoption through Christ to execution. An order between the means and end cannot be transferred to their identical decrees. -/
theorem a_cause_in_execution_does_not_divide_the_one_divine_decision_into_two_ordered_acts {Decree Effect : Type}
    (incarnation salvation : Effect)
    (decree : Effect → Decree)
    (causes : Effect → Effect → Prop)
    (grounds : Decree → Decree → Prop)
    (actual : causes incarnation salvation)
    (one : decree incarnation = decree salvation)
    (nonCircular : ∀ d, ¬ grounds d d)
    (orderedEffects : ∀ e, ¬ causes e e) :
    incarnation ≠ salvation ∧ causes incarnation salvation ∧ ¬ (∀ a b, causes a b → grounds (decree a) (decree b)) := by
  obtain ⟨way, no⟩ := Aquinas.AdoptionAndPredestination.temporal_means_can_cause_an_effect_under_one_decree incarnation salvation decree causes grounds actual one nonCircular
  exact ⟨fun eq => orderedEffects _ (eq ▸ way), way, fun trans => no (trans _ _ way)⟩

/-- III.24.4 arg. 3 and ad 3. Augustine allows another possible way of saving. Two orders each achieve the end by their own appointed means. Counterfactual availability in a different order leaves the appointed cause in the actual order intact. -/
theorem alternative_possible_means_do_not_cancel_the_actual_causality_of_the_incarnation {Means Order : Type}
    (actual alternative : Order)
    (incarnation another : Means)
    (appointed : Order → Means → Prop)
    (saved : Order → Prop)
    (byMeans : Order → Means → Prop)
    (chosen : appointed actual incarnation)
    (other : appointed alternative another)
    (absent : ¬ appointed alternative incarnation)
    (execution : ∀ w m, appointed w m → byMeans w m)
    (effective : ∀ w m, byMeans w m → saved w) :
    actual ≠ alternative ∧ incarnation ≠ another ∧ byMeans actual incarnation ∧ (saved actual ∧ saved alternative) ∧ ¬ (∀ w, saved w → appointed w incarnation) := by
  have thisWay := execution _ _ chosen
  have otherWay := execution _ _ other
  exact ⟨fun e => absent (e ▸ chosen), fun e => absent (e ▸ other), thisWay, ⟨effective _ _ thisWay, effective _ _ otherWay⟩, fun all => absent (all _ (effective _ _ otherWay))⟩

/-- III.1.2 and III.24.4 ad 3. Augustine’s distinction between fittingness and exclusive possibility is used twice in these articles. Appointing the best remedy fixes what occurs in this order while leaving another effective way possible. -/
theorem the_fittest_restorative_means_can_be_appointed_without_exhausting_the_divine_power_to_save {Way : Type}
    (incarnation other : Way)
    (restores appointed actualCause : Way → Prop)
    (atLeast : Way → Way → Prop)
    (efficacious : restores incarnation)
    (alsoWorks : restores other)
    (distinct : other ≠ incarnation)
    (fitting : ∀ w, restores w → atLeast incarnation w)
    (chosen : appointed incarnation)
    (actual : ∀ w, appointed w → restores w → actualCause w)
    (uniqueAppointment : ∀ w, appointed w → w = incarnation) :
    actualCause incarnation ∧ (∀ w, restores w → atLeast incarnation w) ∧ ¬ (∀ w, restores w → appointed w) := by
  obtain ⟨⟨effect, best⟩, more⟩ := Aquinas.Incarnation.best_remedy_can_have_an_alternative incarnation other restores atLeast efficacious alsoWorks distinct fitting
  exact ⟨actual _ chosen effect, best, fun h => more (fun w hw => uniqueAppointment _ (h w hw))⟩

/-- III.24.1 ad 3. In the reading Aquinas attributes to Origen, destinatus does not itself state antecedence. An unqualified destination can hold for two objects while only one exhibits a new temporal realization. Aquinas retains praedestinatus by attaching priority to the union in humanity. -/
theorem identical_destination_is_compatible_with_different_claims_of_temporal_antecedence {Object : Type}
    (sonship union : Object)
    (designated newlyRealized : Object → Prop)
    (eternal : designated sonship)
    (temporal : designated union)
    (unchanged : ¬ newlyRealized sonship)
    (begins : newlyRealized union) :
    sonship ≠ union ∧ ¬ (∀ x, designated x → newlyRealized x) ∧ ¬ (∃ f : Prop → Prop, ∀ x, newlyRealized x ↔ f (designated x)) := by
  refine ⟨fun eq => unchanged (eq ▸ begins), fun all => unchanged (all _ eternal), ?_⟩
  rintro ⟨f,h⟩
  have same : designated sonship = designated union := propext ⟨fun _ => temporal, fun _ => eternal⟩
  exact unchanged ((h _).mpr (same ▸ (h _).mp begins))

end Aquinas.ThePredestinationOfChrist
