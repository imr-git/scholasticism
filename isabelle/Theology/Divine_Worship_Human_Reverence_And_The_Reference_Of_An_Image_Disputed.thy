theory Divine_Worship_Human_Reverence_And_The_Reference_Of_An_Image_Disputed
  imports Signs_Of_Honor_And_Excellence_In_A_Particular_Respect_Disputed
begin

lemma two_names_for_service_ascribed_to_god_in_a_gloss_do_not_by_themselves_erase_a_distinction_among_recipient_relations:
  fixes appliedAt :: "'v \<Rightarrow> 'p \<Rightarrow> bool"
    and dulia latria :: "'v"
    and god :: "'p"
  assumes "appliedAt dulia god"
    "appliedAt latria god"
    "\<forall> a b p. appliedAt a p \<longrightarrow> appliedAt b p \<longrightarrow> a = b"
  shows "dulia = latria"
  using assms by blast

lemma the_analogy_with_one_charity_for_god_and_neighbor_needs_the_same_ground_for_each_act_of_honor:
  fixes loveGround serviceGround :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and god neighbor :: "'r"
  assumes "loveGround god neighbor"
    "\<forall> p q. loveGround p q \<longrightarrow> serviceGround p q"
  shows "serviceGround god neighbor"
  using assms by blast

lemma the_image_objection_depends_on_every_honor_to_a_person_being_intended_as_honor_to_the_divine_prototype:
  fixes honorsPerson regardsAsImage directedToPrototype :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. honorsPerson a \<longrightarrow> regardsAsImage a"
    "\<forall> a. regardsAsImage a \<longrightarrow> directedToPrototype a"
  shows "\<forall> a. honorsPerson a \<longrightarrow> directedToPrototype a"
  using assms by blast

lemma augustines_latin_and_greek_distinction_separates_human_service_from_the_worship_of_god:
  fixes humanDulia divineLatria :: "'a \<Rightarrow> bool"
    and instanceOfService :: "'a"
  assumes "humanDulia instanceOfService"
    "\<not> divineLatria instanceOfService"
  shows "\<not> (\<forall> a. humanDulia a \<longrightarrow> divineLatria a)"
  using assms by blast

lemma the_gloss_can_name_gods_lordship_by_preeminence_without_ascribing_creative_power_to_a_creature:
  fixes hasLordship creativePower :: "'p \<Rightarrow> bool"
    and creature :: "'p"
  assumes "hasLordship creature"
    "\<not> creativePower creature"
  shows "\<not> (\<forall> p. hasLordship p \<longrightarrow> creativePower p)"
  using assms by blast

lemma one_formal_reason_for_charity_toward_god_and_neighbor_does_not_imply_one_formal_reason_for_all_service:
  fixes groundOfCharity groundOfService :: "'p \<Rightarrow> 'g"
    and god neighbor :: "'p"
  assumes "groundOfCharity god = groundOfCharity neighbor"
    "groundOfService god \<noteq> groundOfService neighbor"
  shows "\<not> (\<forall> p q. groundOfCharity p = groundOfCharity q \<longrightarrow> groundOfService p = groundOfService q)"
  using assms by blast

lemma honoring_an_image_as_an_image_and_honoring_a_person_for_personal_dignity_can_have_different_references:
  fixes honorsHuman treatedAsImage refersToPrototype :: "'a \<Rightarrow> bool"
    and recognition :: "'a"
  assumes "honorsHuman recognition"
    "\<not> refersToPrototype recognition"
    "\<forall> a. treatedAsImage a \<longrightarrow> refersToPrototype a"
  shows "(\<not> treatedAsImage recognition) \<and> \<not> (\<forall> a. honorsHuman a \<longrightarrow> refersToPrototype a)"
  using assms by blast

lemma the_king_parent_and_teacher_examples_differentiate_broad_human_reverence_by_its_ground:
  fixes ground :: "'a \<Rightarrow> 'g"
    and kind :: "'a \<Rightarrow> 'k"
    and filial pedagogical :: "'a"
  assumes "ground filial \<noteq> ground pedagogical"
    "\<forall> a b. kind a = kind b \<longrightarrow> ground a = ground b"
  shows "kind filial \<noteq> kind pedagogical"
  using assms by blast

lemma treating_hyperdulia_as_a_middle_species_requires_more_than_its_preeminent_degree:
  fixes differsInRank differsInKind :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and ordinary preeminent :: "'a"
  assumes "differsInRank ordinary preeminent"
    "\<forall> a b. differsInRank a b \<longrightarrow> differsInKind a b"
  shows "differsInKind ordinary preeminent"
  using assms by blast

lemma the_objection_from_image_and_trace_requires_intrinsic_honor_for_the_irrational_object:
  fixes outwardlyRevered intrinsicTitle :: "'a \<Rightarrow> bool"
    and cross :: "'a"
  assumes "outwardlyRevered cross"
    "\<forall> a. outwardlyRevered a \<longrightarrow> intrinsicTitle a"
  shows "intrinsicTitle cross"
  using assms by blast

lemma the_inference_from_undivided_latria_to_undivided_dulia_presupposes_corresponding_internal_divisions:
  fixes subdivides :: "'v \<Rightarrow> bool"
    and latria dulia :: "'v"
  assumes "\<not> subdivides latria"
    "subdivides dulia \<longrightarrow> subdivides latria"
  shows "\<not> subdivides dulia"
  using assms by blast

lemma the_case_of_honor_to_a_teacher_belongs_to_the_broad_sense_of_dulia_without_exhausting_the_strict_one:
  fixes broadDulia strictDulia honorsTeacher :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "honorsTeacher act"
    "\<forall> a. honorsTeacher a \<longrightarrow> broadDulia a"
    "\<not> strictDulia act"
  shows "\<not> (\<forall> a. broadDulia a \<longrightarrow> strictDulia a)"
  by (rule broad_human_reverence_extends_beyond_the_strict_use_of_dulia[where honorsTeacher=honorsTeacher and act=act]) (use assms in auto)+

lemma marys_relation_to_god_can_ground_preeminent_human_reverence_while_latria_remains_reserved_to_god:
  fixes mary :: "'p"
    and divine latria mother hyperdulia :: "'p \<Rightarrow> bool"
  assumes "\<not> divine mary"
    "\<forall> p. latria p \<longrightarrow> divine p"
    "mother mary"
    "\<forall> p. mother p \<longrightarrow> hyperdulia p"
  shows "hyperdulia mary \<and> \<not> latria mary"
  by (rule preeminent_honour_for_mary_preserves_the_limit_of_latria[where divine=divine and mother=mother]) (use assms in auto)+

lemma honoring_the_cross_referentially_does_not_supply_its_material_with_an_intrinsic_title_to_divine_worship:
  fixes image :: "'i"
    and christ :: "'p"
    and represents :: "'i \<Rightarrow> 'p"
    and latria :: "'p \<Rightarrow> bool"
    and relative intrinsic :: "'i \<Rightarrow> bool"
  assumes "represents image = christ"
    "latria christ"
    "\<forall> i. relative i \<longleftrightarrow> latria (represents i)"
    "\<not> intrinsic image"
  shows "relative image \<and> \<not> intrinsic image"
  by (rule the_image_of_christ_receives_relative_honor_by_reference_to_the_person_it_represents[where christ=christ and represents=represents and latria=latria]) (use assms in auto)+

end
