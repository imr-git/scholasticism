import Scholasticism.Aquinas.TheReachOfGovernmentAndTheAssignmentOfBodiesToMinisters

namespace Aquinas.Prima

/-- ST I. 110.2, arg. 1 The body of the person imagining. -/
theorem a_conception_affecting_the_living_body_to_which_the_soul_is_united_does_not_establish_unrestricted_effects_in_external_matter
    (Agent Body : Type)
    (soul angel : Agent)
    (flesh : Body)
    (joined alters : Agent → Body → Prop)
    (strength : Agent → Nat)
    (unionCase : joined soul flesh ∧ alters soul flesh)
    (angelCase : ¬ joined angel flesh)
    (route : ∀ x y, alters x y → joined x y)
    (rank : strength soul < strength angel)
    : (alters soul flesh ∧ ¬ alters angel flesh) ∧ ¬ (∀ x y, strength x < strength y → alters x flesh → alters y flesh) := by
  have n := fun h => angelCase (route _ _ h)
  exact ⟨⟨unionCase.2,n⟩,fun f => n (f _ _ rank unionCase.2)⟩

/-- ST I. 110.2, arg. 2 A stronger power and a particular mode of generation. -/
theorem the_argument_from_the_lower_power_requires_a_comparison_of_active_capacities_and_transfer_of_the_mode_of_action
    (Agent : Type)
    (fire angel : Agent)
    (activePower : Agent → Nat)
    (bodily generatesByContact : Agent → Prop)
    (rank : activePower fire < activePower angel)
    (univocal : generatesByContact fire)
    (immaterial : ¬ bodily angel)
    (mode : ∀ x, generatesByContact x → bodily x)
    : (generatesByContact fire ∧ ¬ generatesByContact angel) ∧ ¬ (∀ x y, activePower x < activePower y → generatesByContact x → generatesByContact y) := by
  have n := fun h => immaterial (mode _ h)
  exact ⟨⟨univocal,n⟩,fun f => n (f _ _ rank univocal)⟩

/-- ST I. 110.2, arg. 3 Two instruments and their principal causes. -/
theorem the_living_flesh_and_the_bed_require_a_principle_beyond_undirected_heat_or_cutting_without_identifying_that_principle_as_an_angel
    (Work Agent : Type)
    (flesh bed : Work)
    (nutrition art angel : Agent)
    (namedPrincipal : Work → Agent)
    (examples : namedPrincipal flesh = nutrition ∧ namedPrincipal bed = art)
    (different : nutrition ≠ art)
    (distinct : angel ≠ nutrition ∧ angel ≠ art)
    : (namedPrincipal flesh ≠ namedPrincipal bed ∧ flesh ≠ bed) ∧ ¬ (angel = namedPrincipal flesh ∨ angel = namedPrincipal bed) := by
  have d : namedPrincipal flesh ≠ namedPrincipal bed := fun e => different (examples.1.symm.trans (e.trans examples.2))
  exact ⟨⟨d,fun e => d (congrArg namedPrincipal e)⟩,fun h => h.elim (fun x => distinct.1 (x.trans examples.1)) (fun x => distinct.2 (x.trans examples.2))⟩

/-- ST I. 110.2, s. c. The serpents and the gnats. -/
theorem the_failed_command_in_egypt_distinguishes_the_limited_employment_of_visible_matter_from_obedience_to_every_request
    (Sign : Type)
    (serpent gnats : Sign)
    (attempted accomplished : Sign → Prop)
    (unrestricted : Prop)
    (success : accomplished serpent)
    (failure : ¬ accomplished gnats)
    (request : attempted gnats)
    (obedience : unrestricted → (∀ x, attempted x → accomplished x))
    : (accomplished serpent ∧ attempted gnats ∧ ¬ accomplished gnats) ∧ ¬ unrestricted ∧ serpent ≠ gnats := by
  have h := Lombard.the_failure_at_the_gnats_excludes_matter_obeying_the_magicians_at_every_command serpent gnats attempted accomplished unrestricted success failure request obedience
  exact ⟨⟨success,request,failure⟩,h.1.2.2,h.1.1⟩

/-- ST I. 110.2, co. What is made in making a sphere?. -/
theorem making_the_bronze_sphere_makes_a_composite_and_gives_no_separate_generation_of_the_spherical_form_or_the_preexisting_bronze
    (Item : Type)
    (bronze sphere shape : Item)
    (presupposed formalPrincipleOnly generated : Item → Prop)
    (matter : presupposed bronze)
    (antecedent : ∀ x, presupposed x → ¬ generated x)
    (produced : generated sphere)
    (formal : formalPrincipleOnly shape)
    (account : ∀ x, formalPrincipleOnly x → ¬ generated x)
    : (generated sphere ∧ ¬ generated bronze ∧ ¬ generated shape) ∧ sphere ≠ shape ∧ sphere ≠ bronze := by
  have m := antecedent _ matter
  have f := account _ formal
  exact ⟨⟨produced,m,f⟩,fun e => f (e ▸ produced),fun e => m (e ▸ produced)⟩

/-- ST I. 110.2, co. The two grounds of causal likeness. -/
theorem a_bodily_generator_and_the_creator_can_produce_a_composite_on_distinct_grounds_which_do_not_belong_to_a_created_immaterial_agent
    (Agent : Type)
    (fire god angel : Agent)
    (sameSpecies containsPower canGiveForm bodily : Agent → Prop)
    (ordinary : sameSpecies fire)
    (transcends : ¬ sameSpecies god)
    (divine : containsPower god)
    (specific : ∀ x, sameSpecies x → canGiveForm x)
    (virtual : ∀ x, containsPower x → canGiveForm x)
    (exhaustion : ∀ x, canGiveForm x → x = god ∨ bodily x)
    (created : angel ≠ god)
    (immaterial : ¬ bodily angel)
    : (canGiveForm fire ∧ canGiveForm god ∧ ¬ canGiveForm angel) ∧ ¬ (∀ x, canGiveForm x → sameSpecies x) := by
  have p := power_over_a_form_and_matter_and_likeness_in_species_supply_distinct_grounds_for_a_cause_to_produce_a_composite Agent fire god sameSpecies containsPower canGiveForm ordinary transcends divine specific virtual
  have n := an_angel_cannot_immediately_impress_a_substantial_bodily_form Agent angel god bodily canGiveForm exhaustion created immaterial
  exact ⟨⟨p.1.1,p.1.2,n⟩,p.2⟩

/-- ST I. 110.2, ad 1 The sensitive appetite’s two relations. -/
theorem a_reaction_of_the_sensitive_appetite_can_change_the_constitution_of_ones_own_body_by_reason_of_its_union_with_the_soul
    (Agent Body : Type)
    (soul angel : Agent)
    (humanBody : Body)
    (joined directsAppetite reacts : Agent → Body → Prop)
    (human : joined soul humanBody ∧ directsAppetite soul humanBody)
    (reaction : ∀ a b, joined a b → directsAppetite a b → reacts a b)
    (angelic : ¬ joined angel humanBody)
    (formRoute : ∀ a b, reacts a b → joined a b)
    : (reacts soul humanBody ∧ ¬ reacts angel humanBody) ∧ soul ≠ angel := by
  have r := reaction _ _ human.1 human.2
  have n := fun h => angelic (formRoute _ _ h)
  exact ⟨⟨r,n⟩,fun e => n (e ▸ r)⟩

/-- ST I. 110.2, ad 2 The higher cause and the manner of acting. -/
theorem a_spirit_can_direct_the_bodily_agent_to_an_effect_which_the_agent_produces_in_its_own_mode
    (Agent Effect : Type)
    (angel fire : Agent)
    (result : Effect)
    (moves : Agent → Agent → Prop)
    (produces mediates : Agent → Effect → Prop)
    (direction : moves angel fire)
    (generation : produces fire result)
    (orderLaw : ∀ a b e, moves a b → produces b e → mediates a e)
    (limit : ¬ produces angel result)
    : (produces fire result ∧ mediates angel result ∧ ¬ produces angel result) ∧ ¬ (∀ a e, mediates a e → produces a e) := by
  have h := orderLaw _ _ _ direction generation
  exact ⟨⟨generation,h,limit⟩,fun f => limit (f _ _ h)⟩

/-- ST I. 110.2, ad 3 The cook’s contribution. -/
theorem the_cooks_control_of_a_particular_preparation_depends_on_fire_and_does_not_amount_to_immediate_command_of_matter
    (Course : Type)
    (prepared alone : Course)
    (regulated heated requiresFire cookedAsIntended byWish : Course → Prop)
    (courses : regulated prepared ∧ ¬ regulated alone)
    (fire : heated prepared ∧ heated alone)
    (art : ∀ x, regulated x → heated x → cookedAsIntended x)
    (contrast : ¬ cookedAsIntended alone)
    (need : requiresFire prepared)
    (wish : ∀ x, byWish x → ¬ requiresFire x)
    : (cookedAsIntended prepared ∧ ¬ cookedAsIntended alone) ∧ ¬ byWish prepared ∧ ¬ (∀ x, heated x → cookedAsIntended x) := by
  have h := art _ courses.1 fire.1
  exact ⟨⟨h,contrast⟩,fun w => wish _ w need,fun f => contrast (f _ fire.2)⟩

end Aquinas.Prima
