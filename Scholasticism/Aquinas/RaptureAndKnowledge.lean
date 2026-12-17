import Scholasticism.Aquinas.DegreesOfProphecy

namespace Aquinas.RaptureAndKnowledge

/-- II-II.175.1, co.. Rapture concerns movement by an extrinsic cause beyond the subject’s own power and ordinary mode of knowing. -/
theorem an_external_elevation_can_exceed_the_subjects_natural_mode
    {E : Type}
    (extrinsicallyRaised exceedsNaturalMode ordinarySelfMotion : E → Prop)
    (ascent : E)
    (divineMotion : extrinsicallyRaised ascent)
    (height : exceedsNaturalMode ascent)
    (proportion : ∀ e, ordinarySelfMotion e → ¬ exceedsNaturalMode e) :
    ∃ e, extrinsicallyRaised e ∧ ¬ ordinarySelfMotion e := ⟨ascent, divineMotion, fun h => proportion ascent h height⟩

/-- II-II.175.2, co.. Aquinas distinguishes the intellectual terminus of rapture from the delight of the appetite that can follow upon it. -/
theorem delight_in_what_is_seen_need_not_be_the_power_in_which_rapture_terminates
    {E : Type}
    (intellectualVision delighted followsVision : E → Prop)
    (ascent : E)
    (terminus : intellectualVision ascent)
    (consequence : ∀ e, intellectualVision e → followsVision e)
    (delight : ∀ e, followsVision e → delighted e) :
    intellectualVision ascent ∧ delighted ascent := ⟨terminus, delight ascent (consequence ascent terminus)⟩

/-- II-II.175.3, co.. Aquinas treats the Pauline words as a sign of what belongs to the blessed and follows Augustine in identifying the object of the exceptional vision. -/
theorem pauls_ineffable_hearing_supports_an_exceptional_vision_given_the_augustinian_reading
    {E : Type}
    (hearsIneffable sharesBlessedVision seesDivineEssence : E → Prop)
    (paul : E)
    (testimony : hearsIneffable paul)
    (exegesis : ∀ e, hearsIneffable e → sharesBlessedVision e)
    (objectOfVision : ∀ e, sharesBlessedVision e → seesDivineEssence e) :
    seesDivineEssence paul := objectOfVision paul (exegesis paul testimony)

/-- II-II.175.4, co.. The intellectual act entirely absorbed in the divine essence cannot at that moment attend to sensible objects through images. -/
theorem vision_without_images_excludes_simultaneous_attention_to_sensed_objects
    {E : Type}
    (seesEssence usesImages attendsToSenses : E → Prop)
    (episode : E)
    (vision : seesEssence episode)
    (absorption : ∀ e, seesEssence e → ¬ usesImages e)
    (mediation : ∀ e, attendsToSenses e → usesImages e) :
    ¬ attendsToSenses episode := fun h => absorption episode vision (mediation episode h)

/-- II-II.175.5, co.. Aquinas’s distinction between animation and sensory operation permits a soul united as form to a body whose senses are suspended. -/
theorem suspension_of_sensory_operation_need_not_mean_cessation_of_bodily_life
    {E : Type}
    (sensesSuspended soulInformsBody dead : E → Prop)
    (episode : E)
    (withdrawal : sensesSuspended episode)
    (unionWithBody : soulInformsBody episode)
    (lossOfForm : ∀ e, dead e → ¬ soulInformsBody e) :
    ¬ (∀ e, sensesSuspended e → dead e) := fun h => lossOfForm episode (h episode withdrawal) unionWithBody

/-- II-II.175.6, co. Paul declares his rapture while suspending judgment about bodily separation. Two possibilities agree on the report and disagree on the bodily state. -/
theorem the_same_report_of_rapture_can_leave_the_bodily_state_undetermined :
    ¬ Aquinas.SignsAndForeknowledge.determinedBy (fun _ : Bool => true) id :=
  Aquinas.SignsAndForeknowledge.one_unchanged_observation_cannot_determine_two_opposite_futures
    (fun _ : Bool => true) id true false rfl (by decide)

end Aquinas.RaptureAndKnowledge
