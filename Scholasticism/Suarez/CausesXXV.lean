import Aesop

namespace Suarez.Causes

/-- DM XXV.1, §§10, 26–32. An external image can prompt a maker to conceive what to make. The
    exemplar that directly guides production is the maker’s own conception of the work. The maker
    can use the design without making that conception itself the object of a second act of
    reflection. -/
theorem dm_25_01_intellectual_exemplar {α : Type u}
    (promptsFormationOfDesign guidingConceptionOf directsProduction exemplarFor explicitlyThinksAbout : α → α → Prop)
    (maker image plan work : α)
    (external : promptsFormationOfDesign image plan)
    (plan_rule : guidingConceptionOf plan maker ∧ directsProduction plan work)
    (criterion : exemplarFor plan work ↔ guidingConceptionOf plan maker ∧ directsProduction plan work)
    (reflection : ¬ explicitlyThinksAbout maker plan) :
    exemplarFor plan work ∧ promptsFormationOfDesign image plan ∧ ¬ explicitlyThinksAbout maker plan := by
  aesop

/-- DM XXV.1, §§10, 26–32. An external model can teach the maker how the work should be made. The
    conception that directly guides making must be present in the maker. This distinguishes the
    object from which the maker learns from the design the maker uses. -/
theorem dm_25_01_distinct_external_model {α : Type u}
    (intrinsicallyIn conceptionPresentIn occasionsKnowledgeFor : α → α → Prop)
    (intrinsicExemplarFor : α → α → α → Prop)
    (externalModel maker work : α)
    (outside : ¬ intrinsicallyIn externalModel maker)
    (exemplarity : intrinsicExemplarFor externalModel maker work → conceptionPresentIn externalModel maker)
    (inherence : conceptionPresentIn externalModel maker → intrinsicallyIn externalModel maker)
    (model : occasionsKnowledgeFor externalModel maker) :
    occasionsKnowledgeFor externalModel maker ∧ ¬ intrinsicExemplarFor externalModel maker work := by
  aesop

/-- DM XXV.2, §§3, 9–15. The maker’s design specifies what the maker produces. It therefore
    contributes through the maker’s productive activity. The very object represented in the
    design can also be an end if wanting that object explains why the maker acts. Specifying the
    product and motivating the maker are distinct contributions. -/
theorem dm_25_02_exemplar_and_efficiency {α : Type u}
    (determinesExecution : α → α → α → Prop)
    (constitutesProductivePrinciple belongsToEfficientOrder intrinsicConstituent physicallyInforms : α → α → Prop)
    (plan art work : α)
    (direction : determinesExecution plan art work)
    (constitution : determinesExecution plan art work → constitutesProductivePrinciple plan art)
    (efficiency : constitutesProductivePrinciple plan art → belongsToEfficientOrder plan work)
    (external : ¬ intrinsicConstituent plan work)
    (formal : physicallyInforms plan work → intrinsicConstituent plan work) :
    belongsToEfficientOrder plan work ∧ ¬ physicallyInforms plan work := by
  aesop

end Suarez.Causes
