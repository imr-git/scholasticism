theory The_Stain_Of_An_Act_And_The_Object_Of_Love
  imports Moral_Stain Material_Corruptibility_And_The_Good_Conserved_By_Nature
begin

lemma the_sunbeam_that_dries_the_filth_without_contracting_it_is_a_counterexample_to_defilement_by_contact_alone:
  fixes ray radiance :: "'n"
    and reaches cleans affected :: "'n \<Rightarrow> bool"
  assumes "reaches ray \<and> cleans ray \<and> \<not> affected ray"
    "\<not> affected ray \<longrightarrow> \<not> affected radiance"
  shows "(cleans ray \<and> \<not> affected radiance) \<and> \<not> (\<forall> x. reaches x \<longrightarrow> affected x)"
  using assms by blast

lemma a_lower_objects_lack_of_contaminating_power_is_compatible_with_the_agents_disordered_attachment_to_it:
  fixes person :: "'p"
    and object :: "'o"
    and choosesAgainstRule :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and contactDefiles :: "'o \<Rightarrow> 'p \<Rightarrow> bool"
    and injured :: "'p \<Rightarrow> bool"
  assumes "choosesAgainstRule person object"
    "\<forall> p x. choosesAgainstRule p x \<longrightarrow> injured p"
    "\<not> contactDefiles object person"
  shows "(injured person \<and> \<not> contactDefiles object person) \<and> \<not> (\<forall> p x. choosesAgainstRule p x \<longrightarrow> contactDefiles x p)"
  using assms by blast

lemma transferring_the_intellects_immunity_to_the_will_requires_the_two_operations_to_share_the_same_condition_of_perfection:
  fixes judging willing :: "'a"
    and rational unstained :: "'a \<Rightarrow> bool"
  assumes "rational judging \<and> rational willing"
    "unstained judging"
    "\<forall> a b. rational a \<longrightarrow> rational b \<longrightarrow> unstained a \<longrightarrow> unstained b"
  shows "unstained willing"
  using assms by blast

lemma knowing_an_evil_truthfully_and_attaching_oneself_to_what_is_evil_have_opposite_possible_effects_on_the_same_agent:
  fixes Israel :: "'p"
    and idol :: "'o"
    and understands clings :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and informed disfigured :: "'p \<Rightarrow> bool"
  assumes "understands Israel idol"
    "\<forall> p x. understands p x \<longrightarrow> informed p"
    "clings Israel idol"
    "\<forall> p x. clings p x \<longrightarrow> disfigured p"
  shows "(informed Israel \<and> disfigured Israel) \<and> \<not> (\<forall> p x. understands p x \<longrightarrow> \<not> disfigured p)"
  using assms by blast

lemma the_passage_from_prodigality_to_the_opposed_habit_separates_the_first_habits_existence_from_the_persistence_of_its_stain:
  fixes earlier later :: "'t"
    and prodigal contrary priorStain :: "'t \<Rightarrow> bool"
  assumes "prodigal earlier"
    "contrary later"
    "\<forall> t. contrary t \<longrightarrow> \<not> prodigal t"
    "priorStain later"
  shows "(contrary later \<and> priorStain later \<and> \<not> prodigal later) \<and> earlier \<noteq> later \<and> \<not> (\<forall> t. priorStain t \<longrightarrow> prodigal t)"
  using assms by blast

lemma indexing_a_privation_to_its_producing_fault_distinguishes_two_stains_even_when_the_same_good_is_absent:
  fixes prodigality avarice :: "'f"
    and grace :: "'g"
    and trace :: "'f \<Rightarrow> 's"
    and cause :: "'s \<Rightarrow> 'f"
    and missing :: "'s \<Rightarrow> 'g"
  assumes "prodigality \<noteq> avarice"
    "\<forall> f. cause (trace f) = f"
    "missing (trace prodigality) = grace \<and> missing (trace avarice) = grace"
  shows "(missing (trace prodigality) = missing (trace avarice) \<and> trace prodigality \<noteq> trace avarice) \<and> \<not> (\<forall> s t. missing s = missing t \<longrightarrow> s = t)"
  using assms by metis

lemma solomons_stained_glory_and_the_intended_spotlessness_of_the_church_exemplify_distinct_uses_of_the_same_moral_image:
  fixes Solomon church :: "'p"
    and stained intendedSpotless presentlySpotless :: "'p \<Rightarrow> bool"
  assumes "stained Solomon"
    "intendedSpotless church"
    "\<forall> p. stained p \<longrightarrow> \<not> presentlySpotless p"
  shows "(stained Solomon \<and> \<not> presentlySpotless Solomon) \<and> intendedSpotless church"
  using assms by blast

lemma disordered_attachment_explains_a_loss_relative_to_the_lights_of_reason_and_grace_without_requiring_every_sensible_contact_to_be_a_stain:
  fixes fault harmless :: "'a"
    and adheres losesSplendor stained sensible :: "'a \<Rightarrow> bool"
  assumes "adheres fault"
    "\<forall> x. adheres x \<longrightarrow> losesSplendor x"
    "\<forall> x. losesSplendor x \<longrightarrow> stained x"
    "sensible harmless"
    "\<not> stained harmless"
  shows "(losesSplendor fault \<and> stained fault) \<and> \<not> (\<forall> a. sensible a \<longrightarrow> stained a)"
proof -
 note s = disordered_attachment_explains_the_metaphor_of_stain[where adheresAgainstRule=adheres and losesSplendor=losesSplendor and stained=stained and a=fault, OF assms(1-3)]
 have d: "losesSplendor fault" using assms(1,2) by blast
 from s d assms(4,5) show ?thesis by blast
qed

end
