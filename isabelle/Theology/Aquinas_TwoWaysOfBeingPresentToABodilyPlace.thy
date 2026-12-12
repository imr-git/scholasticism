theory Aquinas_TwoWaysOfBeingPresentToABodilyPlace
  imports Aquinas_HowAnOutwardActCanSignifyLife
begin

lemma boethiuss_maxim_excludes_circumscription_of_an_incorporeal_subject_but_an_unqualified_denial_requires_every_presence_to_be_circumscriptive:
  fixes angel :: "'kind"
    and corporeal circumscribed present :: "'kind \<Rightarrow> bool"
  assumes "\<not> corporeal angel"
    "\<forall> x. circumscribed x \<longrightarrow> corporeal x"
    "\<forall> x. present x \<longrightarrow> circumscribed x"
  shows "\<not> circumscribed angel \<and> \<not> present angel"
  using assms by blast

lemma from_position_in_a_continuum_to_quantitative_extension_the_objection_requires_every_located_subject_to_have_such_position:
  fixes angel :: "'kind"
    and localized situated extended :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. localized x \<longrightarrow> situated x"
    "\<forall> x. situated x \<longrightarrow> extended x"
    "\<not> extended angel"
  shows "\<not> situated angel \<and> \<not> localized angel"
  using assms by blast

lemma measurement_and_formal_containment_rule_out_the_angel_only_under_the_corporeal_account_of_being_in_a_place:
  fixes angel :: "'person"
    and place :: "'kind"
    and located measured enclosed moreFormal :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x p. located x p \<longrightarrow> measured x p \<and> enclosed x p"
    "\<forall> x p. enclosed x p \<longrightarrow> moreFormal x p"
    "\<not> moreFormal angel place"
  shows "\<not> enclosed angel place \<and> \<not> located angel place"
  using assms by blast

lemma a_petition_for_guardians_in_a_particular_house_presupposes_the_possibility_of_place_specific_guardianship_under_the_liturgical_principle:
  fixes house :: "'kind"
    and petition possibleGuard possiblePresence :: "'kind \<Rightarrow> bool"
  assumes "petition house"
    "\<forall> p. petition p \<longrightarrow> possibleGuard p"
    "\<forall> p. possibleGuard p \<longrightarrow> possiblePresence p"
  shows "possibleGuard house \<and> (\<exists> p. possiblePresence p)"
  using assms by blast

lemma the_contact_of_an_extended_body_and_the_reach_of_an_angelic_power_do_not_supply_the_same_measure:
  fixes angel body :: "'person"
    and place :: "'kind"
    and acts present measured :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and extended :: "'person \<Rightarrow> bool"
  assumes "acts angel place"
    "\<forall> x p. acts x p \<longrightarrow> present x p"
    "\<forall> x p. measured x p \<longrightarrow> extended x"
    "\<not> extended angel"
    "present body place \<and> measured body place"
  shows "(present angel place \<and> \<not> measured angel place) \<and> (angel \<noteq> body \<and> \<not> (\<forall> x. present x place \<longrightarrow> measured x place))"
  using presence_by_power_without_dimensional_contact[where angel=angel and place=place and applies=acts and presentAt=present and commensurate=measured and hasMagnitude=extended] assms by metis

lemma local_definition_where_the_messenger_acts_leaves_its_nature_dimensionless_in_lombards_distinction:
  fixes angel :: "'person"
    and here elsewhere :: "'kind"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and extended :: "'person \<Rightarrow> bool"
  assumes "present angel here"
    "\<not> present angel elsewhere"
    "\<not> extended angel"
  shows "((\<exists> p q. present angel p \<and> \<not> present angel q) \<and> \<not> extended angel) \<and> \<not> (\<forall> p. present angel p)"
  using a_created_spirit_can_be_locally_limited_without_bodily_dimensions[where angel=angel and here=here and elsewhere=elsewhere and present=present and extended=extended] assms by blast

lemma the_form_that_holds_a_body_together_and_the_surface_that_encloses_it_express_oppositely_directed_relations:
  fixes soul body :: "'kind"
    and holdsTogether bodilyEncloses :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and extended :: "'kind \<Rightarrow> bool"
  assumes "holdsTogether soul body"
    "\<forall> x y. bodilyEncloses x y \<longrightarrow> extended y"
    "\<not> extended soul"
  shows "(holdsTogether soul body \<and> \<not> bodilyEncloses body soul) \<and> \<not> (\<forall> x y. holdsTogether x y \<longrightarrow> bodilyEncloses y x)"
  using assms by blast

end
