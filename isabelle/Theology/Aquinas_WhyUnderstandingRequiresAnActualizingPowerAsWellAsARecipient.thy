theory Aquinas_WhyUnderstandingRequiresAnActualizingPowerAsWellAsARecipient
  imports Aquinas_ThreeSensesOfPassivityAndTheReceptivityOfHumanUnderstanding
begin

lemma the_absence_of_an_active_external_sense_would_transfer_to_intellect_if_their_objects_were_already_actual_in_the_same_respect:
  fixes sense thought :: "'kind"
    and receptive objectsReady needsAgent :: "'kind \<Rightarrow> bool"
  assumes "receptive sense \<and> receptive thought"
    "objectsReady sense \<and> \<not> needsAgent sense"
    "\<forall> x y. receptive x \<longrightarrow> receptive y \<longrightarrow> objectsReady x \<longrightarrow> \<not> needsAgent x \<longrightarrow> \<not> needsAgent y"
  shows "\<not> needsAgent thought \<and> receptive thought"
  using assms by blast

lemma removing_a_medium_removes_only_the_need_for_an_agent_whose_only_job_is_to_actualize_that_medium:
  fixes vision thought :: "'kind"
    and medium actualizer :: "'kind \<Rightarrow> bool"
  assumes "medium vision \<and> actualizer vision"
    "\<not> medium thought"
    "\<forall> x. actualizer x \<longrightarrow> medium x"
  shows "(\<not> actualizer thought \<and> actualizer vision) \<and> thought \<noteq> vision"
  using assms by metis

lemma the_disposition_of_an_immaterial_receiver_determines_the_mode_of_a_received_form_but_leaves_its_actual_availability_open:
  fixes ready :: "'kind"
    and immaterial available receivedImmaterially :: "'kind \<Rightarrow> bool"
  assumes "immaterial ready"
    "\<not> available ready"
    "\<forall> x. immaterial x \<longrightarrow> available x \<longrightarrow> receivedImmaterially x"
  shows "(immaterial ready \<and> (available ready \<longrightarrow> receivedImmaterially ready)) \<and> \<not> (\<forall> x. immaterial x \<longrightarrow> available x)"
  using assms by blast

lemma aristotles_distinction_of_becoming_and_making_intelligibles_assigns_different_roles_within_one_order_of_knowledge:
  fixes receiving making :: "'person"
    and receptive productive :: "'kind"
    and office :: "'person \<Rightarrow> 'kind"
  assumes "office receiving = receptive"
    "office making = productive"
    "receptive \<noteq> productive"
  shows "(receiving \<noteq> making \<and> office receiving \<noteq> office making) \<and> \<not> (\<forall> p q. office p = office q)"
  using assms by metis

lemma separate_forms_already_intelligible_would_remove_the_need_to_abstract_them_while_leaving_a_need_for_the_knowers_illumination_open:
  fixes teacher pupil :: "'person"
    and form :: "'kind"
    and conveys :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intelligible madeIntelligible :: "'kind \<Rightarrow> bool"
  assumes "conveys teacher pupil form"
    "intelligible form"
    "\<forall> x. intelligible x \<longrightarrow> \<not> madeIntelligible x"
  shows "(conveys teacher pupil form \<and> \<not> madeIntelligible form) \<and> \<not> (\<forall> x y f. conveys x y f \<longrightarrow> madeIntelligible f)"
  using assms by blast

lemma illuminating_a_knower_about_an_already_intelligible_form_need_not_be_abstraction_of_that_forms_object:
  fixes teacher pupil :: "'person"
    and form :: "'kind"
    and distinguishes apprehends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and fitted receives :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and intelligible potential :: "'kind \<Rightarrow> bool"
  assumes "distinguishes teacher form"
    "\<forall> f. distinguishes teacher f \<longrightarrow> fitted f pupil"
    "receives form pupil"
    "\<forall> f x. fitted f x \<longrightarrow> receives f x \<longrightarrow> apprehends x f"
    "intelligible form"
    "\<forall> f. intelligible f \<longrightarrow> \<not> potential f"
  shows "(apprehends pupil form \<and> intelligible form \<and> \<not> potential form) \<and> \<not> (\<forall> f. apprehends pupil f \<longrightarrow> potential f)"
  proof -
  have h: "(apprehends pupil form \<and> \<not> potential form) \<and> \<not> (\<forall> f. apprehends pupil f \<longrightarrow> potential f)" using communicating_an_already_intelligible_teaching_to_another_mind_does_not_make_the_teaching_newly_intelligible_in_itself[where higher=teacher and lower=pupil and teaching=form and distinguishes=distinguishes and canUnderstand=apprehends and adaptedTo=fitted and receives=receives and alreadyIntelligible=intelligible and merelyPotential=potential] assms by blast
  show ?thesis using h assms by blast
qed

lemma a_material_nature_understood_in_act_requires_a_principle_abstracting_from_its_individuating_conditions:
  fixes sensoryForm :: "'kind"
    and potential understood ready :: "'kind \<Rightarrow> bool"
    and abstracts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and productive :: "'person \<Rightarrow> bool"
  assumes "potential sensoryForm \<and> \<not> ready sensoryForm"
    "understood sensoryForm"
    "\<forall> f. potential f \<longrightarrow> understood f \<longrightarrow> (\<exists> x. abstracts x f)"
    "\<forall> x f. abstracts x f \<longrightarrow> productive x"
  shows "((\<exists> x. productive x \<and> abstracts x sensoryForm) \<and> \<not> ready sensoryForm) \<and> \<not> (\<forall> f. understood f \<longrightarrow> ready f)"
  proof -
  have h: "\<exists> x. productive x \<and> abstracts x sensoryForm" using an_actual_intelligible_requires_an_actualizing_principle[where sensed=sensoryForm and potentiallyIntelligible=potential and understood=understood and abstracts=abstracts and agentPower=productive] assms by blast
  show ?thesis using h assms by blast
qed

lemma the_actual_sensible_stimulus_and_the_potentially_intelligible_material_form_make_the_two_receptive_powers_asymmetrical:
  fixes sensible material :: "'kind"
    and perceptible intelligible needsAbstraction :: "'kind \<Rightarrow> bool"
  assumes "perceptible sensible \<and> \<not> needsAbstraction sensible"
    "\<not> intelligible material"
    "\<forall> x. \<not> intelligible x \<longrightarrow> needsAbstraction x"
  shows "(needsAbstraction material \<and> sensible \<noteq> material) \<and> \<not> (\<forall> x y. perceptible x \<longrightarrow> needsAbstraction y \<longrightarrow> needsAbstraction x)"
  using assms by metis

lemma the_two_accounts_of_light_preserve_its_necessity_for_vision_while_disagreeing_about_what_it_actualizes:
  fixes first second :: "'kind"
    and requiresLight colorTarget mediumTarget :: "'kind \<Rightarrow> bool"
  assumes "requiresLight first \<and> requiresLight second"
    "colorTarget first"
    "mediumTarget second \<and> \<not> colorTarget second"
  shows "(requiresLight first \<and> requiresLight second \<and> first \<noteq> second) \<and> \<not> (\<forall> r. requiresLight r \<longrightarrow> colorTarget r)"
  using assms by metis

lemma when_no_already_intelligible_external_source_is_available_an_acquisition_requires_an_actualizer_beyond_the_recipients_disposition:
  fixes received :: "'kind"
    and acquired prepared externalSource abstracted :: "'kind \<Rightarrow> bool"
  assumes "prepared received"
    "acquired received"
    "\<forall> x. prepared x \<longrightarrow> acquired x \<longrightarrow> externalSource x \<or> abstracted x"
    "\<not> externalSource received"
  shows "(abstracted received \<and> prepared received \<and> \<not> externalSource received) \<and> \<not> (\<forall> x. prepared x \<longrightarrow> acquired x \<longrightarrow> externalSource x)"
  using assms by blast

end
