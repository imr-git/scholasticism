theory Aquinas_TheGenerationOfTheAnimalAndThePowerOfItsInstrument
  imports Aquinas_TheMotorPowerOfTheSoulAndTheIdentityOfAReportedApparition
begin

lemma moving_a_living_body_does_not_by_itself_establish_the_subsistence_required_for_a_separate_act_of_creation:
  fixes sensitive :: "'principle"
    and moves subsists :: "'principle \<Rightarrow> bool"
  assumes "moves sensitive"
    "\<not> subsists sensitive"
  shows "(moves sensitive \<and> \<not> subsists sensitive) \<and> \<not> (\<forall> x. moves x \<longrightarrow> subsists x)"
  using assms by blast

lemma a_generative_power_can_serve_the_production_of_an_animal_when_working_with_a_power_received_from_the_whole_living_agent:
  fixes faculty :: "'power"
    and animal :: "'effect"
    and unaided instrumental :: "'power \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "\<not> unaided faculty animal"
    "instrumental faculty animal"
  shows "(instrumental faculty animal \<and> \<not> unaided faculty animal) \<and> \<not> (\<forall> p e. instrumental p e \<longrightarrow> unaided p e)"
  using assms by blast

lemma the_generators_likeness_to_its_offspring_does_not_require_the_instrument_to_contain_the_completed_organ:
  fixes parent tool :: "'bearer"
    and actual directs :: "'bearer \<Rightarrow> bool"
  assumes "actual parent"
    "directs tool \<and> \<not> actual tool"
  shows "(actual parent \<and> directs tool \<and> parent \<noteq> tool) \<and> \<not> (\<forall> x. directs x \<longrightarrow> actual x)"
  using assms by metis

lemma the_instrument_ceasing_after_generation_need_neither_turn_into_the_new_soul_nor_become_a_second_surviving_form:
  fixes early late :: "'stage"
    and forming organismActs :: "'stage \<Rightarrow> bool"
  assumes "forming early \<and> \<not> forming late"
    "organismActs late"
  shows "(early \<noteq> late \<and> organismActs late \<and> \<not> forming late) \<and> \<not> (\<forall> s. organismActs s \<longrightarrow> forming s)"
  using assms by metis

lemma the_analogy_from_the_waters_of_genesis_to_seminal_power_needs_a_premise_about_the_common_causal_relation:
  fixes water seed :: "'medium"
    and producesLife :: "'medium \<Rightarrow> bool"
    and analogous :: "'medium \<Rightarrow> 'medium \<Rightarrow> bool"
  assumes "producesLife water"
    "analogous water seed"
    "\<forall> x y. analogous x y \<longrightarrow> producesLife x \<longrightarrow> producesLife y"
  shows "producesLife seed \<and> (\<exists> x. analogous x seed \<and> producesLife x)"
  using assms by blast

lemma organ_dependent_operation_removes_the_subsistence_premise_of_the_proposal_to_create_a_brute_soul_separately:
  fixes soul :: "'subject"
    and subsists :: "'subject \<Rightarrow> bool"
    and performs requiresOrgan :: "'subject \<Rightarrow> 'function \<Rightarrow> bool"
    and independentCreation :: "'subject \<Rightarrow> bool"
  assumes "\<forall> p. subsists p \<longrightarrow> (\<exists> f. performs p f \<and> \<not> requiresOrgan p f)"
    "\<forall> f. performs soul f \<longrightarrow> requiresOrgan soul f"
    "\<forall> p. independentCreation p \<longrightarrow> subsists p"
  shows "\<not> subsists soul \<and> \<not> independentCreation soul"
  using if_every_operation_of_a_sensitive_soul_depends_on_an_organ_then_it_cannot_supply_the_independent_operation_required_for_subsistence[where soul=soul and subsists=subsists and performs=performs and needs=requiresOrgan, OF assms(1,2)] assms(3) by blast

lemma the_effect_of_a_generated_animal_can_be_attributed_to_its_parents_living_power_and_to_the_instrument_that_receives_it:
  fixes parent seed :: "'agent"
    and offspring :: "'effect"
    and imparts :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and produces principally :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "imparts parent seed"
    "produces seed offspring"
    "\<forall> x y e. imparts x y \<longrightarrow> produces y e \<longrightarrow> principally x e"
    "\<not> principally seed offspring"
  shows "(produces seed offspring \<and> principally parent offspring \<and> parent \<noteq> seed) \<and> \<not> (\<forall> x e. produces x e \<longrightarrow> principally x e)"
  using sensitive_generation_can_be_attributed_to_an_instrument_and_its_principal[where parent=parent and seed=seed and offspring=offspring and communicatesPower=imparts and produces=produces and principalCause=principally, OF assms(1-3)] assms(4) by metis

lemma the_operating_power_of_a_nonrational_animal_needs_no_independent_substance_that_remains_when_its_organs_cease:
  fixes sensation :: "'operation"
    and active organReady :: "'operation \<Rightarrow> bool"
  assumes "\<forall> op. active op \<longrightarrow> organReady op"
    "\<not> organReady sensation"
  shows "\<not> active sensation \<and> \<not> (\<forall> op. active op)"
  using assms by blast

lemma different_living_principals_can_direct_a_generative_faculty_toward_different_kinds_of_offspring:
  fixes plant animal :: "'faculty"
    and vegetative sensitive :: "'species"
    and result :: "'faculty \<Rightarrow> 'species"
    and generates :: "'faculty \<Rightarrow> bool"
  assumes "generates plant \<and> generates animal"
    "result plant = vegetative \<and> result animal = sensitive"
    "vegetative \<noteq> sensitive"
  shows "(generates plant \<and> generates animal \<and> result plant \<noteq> result animal) \<and> \<not> (\<forall> x y. generates x \<longrightarrow> generates y \<longrightarrow> result x = result y)"
  using assms by metis

lemma the_saw_directed_to_forming_a_bed_is_not_itself_an_actual_part_of_the_bed:
  fixes saw bed :: "'thing"
    and directed partOf :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "directed saw bed"
    "\<not> partOf saw bed"
  shows "(\<exists> x. directed x bed \<and> \<not> partOf x bed) \<and> \<not> (\<forall> x y. directed x y \<longrightarrow> partOf x y)"
  using assms by blast

lemma the_end_of_the_instruments_activity_and_the_beginning_of_the_offsprings_own_growth_are_distinct_from_the_loss_of_its_living_form:
  fixes initial finalStage :: "'stage"
    and alive nourishes instrument :: "'stage \<Rightarrow> bool"
  assumes "alive initial \<and> \<not> nourishes initial"
    "alive finalStage \<and> nourishes finalStage \<and> \<not> instrument finalStage"
  shows "(alive initial \<and> alive finalStage \<and> initial \<noteq> finalStage) \<and> \<not> (\<forall> s. alive s \<longrightarrow> nourishes s) \<and> \<not> (\<forall> s. nourishes s \<longrightarrow> instrument s)"
  using assms by metis

end
