import Scholasticism.Aquinas.BodilyInfirmity
import Scholasticism.Aquinas.InfusedAndAcquiredKnowledge

namespace Aquinas.PassionsInChrist

/-- III.15.1 carries over the three ends of III.14.1. Sin obstructs satisfaction,
    fails as a mark of true humanity, and is contrary to the example of virtue. -/
theorem fault_fulfils_none_of_the_three_ends {C : Type}
    (sin : C) (helpsSatisfaction manifestsHumanity exemplifiesVirtue : C → Prop)
    (efficacious properToNature virtuous : C → Prop)
    (satisfaction : ∀ x, helpsSatisfaction x → efficacious x)
    (witness : ∀ x, manifestsHumanity x → properToNature x)
    (exampleOfVirtue : ∀ x, exemplifiesVirtue x → virtuous x)
    (obstructs : ¬ efficacious sin) (disorder : ¬ properToNature sin) (vice : ¬ virtuous sin) :
    ¬ (helpsSatisfaction sin ∨ manifestsHumanity sin ∨ exemplifiesVirtue sin) :=
  fun h => h.elim (fun x => obstructs (satisfaction sin x))
    (fun d => d.elim (fun x => disorder (witness sin x)) (fun x => vice (exampleOfVirtue sin x)))

/-- III.15.2. The fomes is an inclination against reason. Natural sensitive
    movement remains possible where every such movement conforms to reason. -/
theorem sensitive_inclination_can_be_present_without_the_fomes {M : Type}
    (sensitive ordered : M → Prop) (movement : ∃ m, sensitive m)
    (virtue : ∀ m, sensitive m → ordered m) :
    (∃ m, sensitive m ∧ ordered m) ∧ ¬ (∃ m, sensitive m ∧ ¬ ordered m) := by
  obtain ⟨m, hm⟩ := movement
  exact ⟨⟨m,hm,virtue m hm⟩, fun ⟨n,s,contra⟩ => contra (virtue n s)⟩

/-- III.15.3. Ignorance is privation of knowledge that is due. III.11.1
    supplies knowledge over the two receptive ranges. Divine comprehension
    is not silently counted among the things a created soul ought to know. -/
theorem fullness_excludes_privative_ignorance {O F : Type}
    (natural revealed due known : O → Prop) (impressed : F → Prop) (represents : F → O → Prop)
    (range : ∀ x, due x → natural x ∨ revealed x)
    (forms : ∀ x, natural x ∨ revealed x → ∃ f, impressed f ∧ represents f x)
    (actualizes : ∀ f x, impressed f → represents f x → known x) :
    ¬ ∃ x, due x ∧ ¬ known x := by
  obtain ⟨n,r⟩ := Aquinas.InfusedAndAcquiredKnowledge.natural_and_revealed_objects_of_infused_knowledge
    natural revealed known impressed represents forms actualizes
  exact fun ⟨x,obligation,absence⟩ => absence ((range x obligation).elim (n x) (r x))

/-- III.15.3 ad 2. Simple cognition of a fault and knowing it through
    committing it have different conditions. -/
theorem one_can_know_a_fault_without_knowing_it_by_committing_it :
    ∃ (understood committed experienced : Bool → Prop), understood true ∧ ¬ experienced true ∧
      (∀ f, experienced f ↔ committed f) :=
  ⟨fun _ => True, fun _ => False, fun _ => False, True.intro,id,fun _ => Iff.rfl⟩

/-- III.15.4. The affect is real. Its object, its origin under rational
    judgment and its effect on the exercise of reason are distinct tests. -/
theorem a_real_passion_can_remain_subject_to_judgment {M : Type}
    (sensitive licit directed dominates : M → Prop) (actual : ∃ m, sensitive m)
    (object : ∀ m, sensitive m → licit m) (origin : ∀ m, sensitive m → directed m)
    (effect : ∀ m, directed m → ¬ dominates m) :
    ∃ m, sensitive m ∧ licit m ∧ directed m ∧ ¬ dominates m := by
  obtain ⟨m, move⟩ := actual
  exact ⟨m,move,object m move,origin m move,effect m (origin m move)⟩

/-- III.15.5. The intact power of sensing detects the actual bodily injury;
    a perceived present injury supplies the positive direction required for
    pain. I–II.35.1 supplies the complementary case of an unnoticed event. -/
theorem actual_sensation_distinguishes_pain_from_unnoticed_injury {P E : Type}
    (christ : P) (felt hidden : E) (pain perceived injury : P → E → Prop)
    (wound : injury christ felt) (senses : perceived christ felt) (unnoticed : ¬ perceived christ hidden)
    (occasion : ∀ p e, perceived p e → injury p e → pain p e)
    (requiresSense : ∀ p e, pain p e → perceived p e ∧ injury p e) :
    pain christ felt ∧ ¬ pain christ hidden :=
  ⟨occasion christ felt senses wound, Aquinas.MoralSorrow.pain_requires_apprehended_injury
    pain perceived injury christ hidden requiresSense unnoticed⟩

/-- III.15.6. A present evil affecting someone else can be apprehended
    inwardly. It can therefore cause sorrow without being an injury felt
    at the sufferer's own organ of touch. -/
theorem anothers_loss_can_be_an_object_of_sorrow {E : Type}
    (loss : E) (inward evil touched sad touchPain : E → Prop)
    (recognized : inward loss) (harm : evil loss) (untouched : ¬ touched loss)
    (grief : ∀ e, inward e → evil e → sad e) (sense : ∀ e, touchPain e → touched e) :
    sad loss ∧ ¬ touchPain loss :=
  ⟨grief loss recognized harm,fun painful => untouched (sense loss painful)⟩

/-- III.15.7. Sensory recoil before an impending harm differs from fear
    which depends on doubt about what is approaching. Only the latter
    directly contradicts certain foreknowledge. -/
theorem foreknowledge_allows_recoil_without_fear_from_uncertainty {E : Type}
    (e : E) (futureHarm sensitiveRecoil fearOfUnknown certain : E → Prop)
    (future : futureHarm e) (foreknown : certain e)
    (appetite : ∀ x, futureHarm x → sensitiveRecoil x)
    (doubt : ∀ x, fearOfUnknown x → ¬ certain x) :
    sensitiveRecoil e ∧ ¬ fearOfUnknown e := ⟨appetite e future,fun h => doubt e h foreknown⟩

/-- III.15.8. Use the acquired-habit example of III.12.2. A new experience
    supplies a novel object under one mode while no object becomes infused
    for the first time. This is the precise sense in which the proof models
    novelty in the article on wonder. -/
theorem novelty_can_be_confined_to_experience :
    ∃ (acquired infused : Bool → Bool → Prop) (object : Bool),
      acquired true object ∧ ¬ acquired false object ∧
      ¬ (∃ x, infused true x ∧ ¬ infused false x) := by
  obtain ⟨a,i,_,⟨x,new,prior⟩,fixed⟩ :=
    Aquinas.InfusedAndAcquiredKnowledge.later_abstraction_can_enlarge_the_acquired_habit
  exact ⟨a,i,x,new,prior,fun ⟨y,late,early⟩ => early ((fixed y).2 late)⟩

/-- III.15.8 ad 2. A faith judged remarkable among its human peers can
    fall below the standard from which Christ judges the case. -/
theorem the_centurions_case_requires_a_comparison_class :
    ∃ (peer centurion observer : Nat), peer < centurion ∧ centurion < observer :=
  ⟨0,1,2,by decide,by decide⟩

/-- III.15.9. Aquinas classifies morally ordered concern for righting a
    wrong as zeal. The inference turns on conformity to justice. -/
theorem anger_ordered_to_justice_can_coexist_with_meekness {M : Type}
    (m : M) (sorrow seeksRedress ordered zealous vicious meek : M → Prop)
    (distress : sorrow m) (concern : seeksRedress m) (just : ordered m)
    (zeal : ∀ x, sorrow x → seeksRedress x → ordered x → zealous x)
    (excess : ∀ x, vicious x → ¬ ordered x) (measure : ∀ x, seeksRedress x → ordered x → meek x) :
    zealous m ∧ ¬ vicious m ∧ meek m :=
  ⟨zeal m distress concern just,fun h => excess m h just,measure m concern just⟩

/-- III.15.10. A person can already enjoy one constituent of beatitude
    and still be on the way to another. The two goods must be distinct. -/
theorem attained_vision_and_bodily_glory_still_to_come {G : Type}
    (vision glory : G) (enjoys possesses tends : G → Prop) (beatitude : enjoys vision)
    (attainment : ∀ g, enjoys g → possesses g) (way : tends glory)
    (outstanding : ∀ g, tends g → ¬ possesses g) :
    possesses vision ∧ tends glory ∧ vision ≠ glory := by
  have possessed := attainment vision beatitude
  exact ⟨possessed,way,fun same => outstanding glory way (same ▸ possessed)⟩

end Aquinas.PassionsInChrist
