theory Aquinas_TheFirstPrincipleOfLifeAndTheInstrumentsOfItsActs
  imports Aquinas_TheSpiritOfGodTheOrderOfSpeechAndTheMeasureOfADay Lombard_Simplicity_Arguments
begin

lemma the_variability_of_an_animals_motion_implies_a_bodily_mover_only_if_both_steps_about_motion_hold:
  fixes soul :: "'kind"
    and moves moved uniform bodily :: "'kind \<Rightarrow> bool"
  assumes "moves soul \<and> \<not> uniform soul"
    "\<forall> x. moves x \<longrightarrow> \<not> moved x \<longrightarrow> uniform x"
    "\<forall> x. moved x \<longrightarrow> bodily x"
  shows "moved soul \<and> bodily soul"
  using assms by blast

lemma knowledge_of_a_body_requires_a_bodily_knower_if_cognitive_likeness_can_belong_only_to_something_bodily:
  fixes knower :: "'person"
    and stone :: "'kind"
    and bodily :: "'person \<Rightarrow> bool"
    and material :: "'kind \<Rightarrow> bool"
    and knows resembles :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knows knower stone \<and> material stone"
    "\<forall> x y. knows x y \<longrightarrow> resembles x y"
    "\<forall> x y. material y \<longrightarrow> resembles x y \<longrightarrow> bodily x"
  shows "resembles knower stone \<and> bodily knower"
  using assms by blast

lemma the_objection_from_contact_requires_the_major_premise_that_every_moving_contact_is_bodily:
  fixes soul organ :: "'kind"
    and moves touches :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and body :: "'kind \<Rightarrow> bool"
  assumes "moves soul organ"
    "\<forall> x y. moves x y \<longrightarrow> touches x y"
    "\<forall> x y. touches x y \<longrightarrow> body x \<and> body y"
  shows "touches soul organ \<and> body soul \<and> body organ"
  using assms by blast

lemma augustines_comparative_simplicity_of_the_unextended_soul_is_compatible_with_varied_affections_and_change:
  fixes soul :: "'kind"
    and created mutable absolutelySimple unextended :: "'kind \<Rightarrow> bool"
  assumes "created soul"
    "unextended soul"
    "\<forall> x. created x \<longrightarrow> mutable x"
    "\<forall> x. absolutelySimple x \<longrightarrow> \<not> mutable x"
  shows "(unextended soul \<and> mutable soul \<and> \<not> absolutelySimple soul) \<and> \<not> (\<forall> x. unextended x \<longrightarrow> absolutelySimple x)"
  proof -
  note h = the_universal_mutability_of_creatures_excludes_absolute_simplicity_even_in_an_unextended_creature[where soul=soul and created=created and mutable=mutable and simple=absolutelySimple and unextended=unextended, OF assms]
  show ?thesis using h assms by blast
qed

lemma awareness_of_an_impression_in_one_part_can_belong_to_the_entire_soul_while_the_impression_remains_local:
  fixes point elsewhere :: "'kind"
    and impression :: "'person"
    and wholeHere :: "'kind \<Rightarrow> bool"
    and occurs :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and aware :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. wholeHere p"
    "occurs point impression"
    "\<not> occurs elsewhere impression"
    "\<forall> p x. wholeHere p \<longrightarrow> occurs p x \<longrightarrow> aware x"
  shows "(aware impression \<and> point \<noteq> elsewhere) \<and> \<not> (\<forall> x. aware x \<longrightarrow> (\<forall> p. occurs p x))"
  proof -
  note h = the_whole_souls_awareness_of_a_local_impression_need_not_extend_the_impression_to_every_bodily_part[where point=point and elsewhere=elsewhere and impression=impression and wholeSoulPresent=wholeHere and occurs=occurs and perceivedByWhole=aware, OF assms]
  show ?thesis using h by blast
qed

lemma the_eye_and_heart_can_be_principles_of_living_operations_without_either_being_the_first_principle_of_life:
  fixes eye heart soul :: "'kind"
    and instrument first :: "'kind \<Rightarrow> bool"
  assumes "instrument eye \<and> instrument heart"
    "\<forall> x. instrument x \<longrightarrow> \<not> first x"
    "first soul"
  shows "(eye \<noteq> soul \<and> heart \<noteq> soul) \<and> \<not> (\<forall> x. instrument x \<longrightarrow> first x)"
  using assms by metis

lemma an_inanimate_body_tests_the_claim_that_body_as_such_can_be_the_first_actuality_making_bodies_live:
  fixes soul stone livingBody :: "'kind"
    and bodily lives first actualizedBySoul :: "'kind \<Rightarrow> bool"
  assumes "first soul"
    "bodily stone \<and> \<not> lives stone"
    "\<forall> x. first x \<longrightarrow> bodily x \<longrightarrow> (\<forall> y. bodily y \<longrightarrow> lives y)"
    "bodily livingBody \<and> actualizedBySoul livingBody"
    "\<forall> x. actualizedBySoul x \<longrightarrow> lives x"
  shows "(\<not> bodily soul \<and> lives livingBody \<and> \<not> lives stone) \<and> \<not> (\<forall> x. bodily x \<longrightarrow> lives x)"
  proof -
  have b: "bodily stone" and n: "\<not> lives stone" using assms by auto
  note h = a_body_is_not_the_first_principle_of_life_as_body[where soul=soul and stone=stone and corporeal=bodily and lives=lives and firstPrinciple=first, OF assms(1) b n assms(3)]
  show ?thesis using h assms by blast
qed

lemma being_moved_incidentally_distinguishes_the_animal_soul_from_an_unmoved_source_and_a_body_moved_in_itself:
  fixes source soul body :: "'kind"
    and perSe incidentally :: "'kind \<Rightarrow> bool"
  assumes "\<not> perSe source \<and> \<not> incidentally source"
    "\<not> perSe soul \<and> incidentally soul"
    "perSe body"
  shows "(source \<noteq> soul \<and> soul \<noteq> body \<and> source \<noteq> body) \<and> \<not> (\<forall> x. incidentally x \<longrightarrow> perSe x)"
  using assms by metis

lemma the_pupil_can_receive_a_colour_with_no_such_colour_actual_in_it_before_seeing:
  fixes hue :: "'kind"
    and canReceive actualBefore perceived :: "'kind \<Rightarrow> bool"
  assumes "\<not> actualBefore hue"
    "canReceive hue"
    "perceived hue"
  shows "(canReceive hue \<and> perceived hue \<and> \<not> actualBefore hue) \<and> \<not> (\<forall> x. canReceive x \<longrightarrow> actualBefore x)"
  using assms by blast

lemma contact_by_a_power_moving_a_body_does_not_require_the_mover_to_share_its_dimensions:
  fixes organ :: "'kind"
    and moves effective geometric :: "'kind \<Rightarrow> bool"
  assumes "moves organ"
    "\<forall> x. moves x \<longrightarrow> effective x"
    "\<not> geometric organ"
  shows "(effective organ \<and> \<not> geometric organ) \<and> \<not> (\<forall> x. effective x \<longrightarrow> geometric x)"
  proof -
  have t: "effective organ" using assms by blast
  note h = effective_contact_with_a_place_can_obtain_without_dimensional_contact[where place=organ and effective=effective and dimensional=geometric, OF t assms(3)]
  show ?thesis using h t assms(3) by blast
qed

end
