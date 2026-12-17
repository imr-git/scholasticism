theory Onias_And_The_Hatred_Of_Apparent_Evil
  imports Moral_Hatred Aquinas_Perfection
begin

lemma a_real_being_can_be_good_as_actual_and_repugnant_to_one_recipient:
  assumes here: "being thing" and harm: "harms recipient thing"
    and esse: "\<forall>x. being x \<longleftrightarrow> actual x" and act: "\<forall>x. actual x \<longleftrightarrow> perfect x"
    and appetite: "\<forall>x. perfect x \<longleftrightarrow> appetible x" and account: "\<forall>x. appetible x \<longleftrightarrow> good x"
    and adverse: "\<And>p x. harms p x \<Longrightarrow> \<not> fit p x"
  shows "(good thing \<and> \<not> fit recipient thing) \<and> \<not> (\<forall>x. good x \<longrightarrow> (\<forall>p. fit p x))"
  using convertibility_of_good_and_being[where being=being and actual=actual and perfect=perfect
    and appetible=appetible and good=good, OF esse act appetite account] here harm adverse by blast

lemma the_praise_of_onias_does_not_extend_to_a_hatred_that_mistakes_its_object:
  fixes hates repugnant appearsEvil praiseworthy :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes first: "hates onias wrong" and second: "hates other innocent"
    and aversion: "\<forall>p g. hates p g \<longrightarrow> repugnant p g" and appraisal: "\<forall>p g. repugnant p g \<longrightarrow> appearsEvil p g"
    and scripture: "praiseworthy onias wrong" and innocence: "\<not> reallyBad innocent"
    and rightObject: "\<And>p g. praiseworthy p g \<Longrightarrow> reallyBad g"
  shows "(appearsEvil onias wrong \<and> reallyBad wrong) \<and> (appearsEvil other innocent \<and> \<not> praiseworthy other innocent) \<and>
    \<not> (\<forall>p g. hates p g \<longrightarrow> praiseworthy p g)"
  using harm_as_object_of_hatred[where hates=hates and repugnant=repugnant and appearsEvil=appearsEvil
    and p=onias and g=wrong, OF aversion appraisal first]
    harm_as_object_of_hatred[where hates=hates and repugnant=repugnant and appearsEvil=appearsEvil
    and p=other and g=innocent, OF aversion appraisal second] scripture innocence rightObject second by blast

lemma heat_with_different_recipients_and_one_object_with_different_appraisals_allow_opposed_inclinations:
  assumes "fits fire heat" "naturallyRepels water heat" "\<And>p g. naturallyRepels p g \<Longrightarrow> \<not> fits p g"
    "seemsGood first object" "seemsBad second object" "\<And>p g. seemsBad p g \<Longrightarrow> \<not> seemsGood p g"
  shows "(fits fire heat \<and> \<not> fits water heat \<and> fire \<noteq> water) \<and>
    (seemsGood first object \<and> \<not> seemsGood second object \<and> first \<noteq> second)"
  using assms by blast

lemma the_opposite_formal_aspect_of_a_fitting_good_is_repugnance_for_the_same_appetite:
  assumes "loveAspect = suitable" "hateAspect = contrary loveAspect" "contrary suitable = harmful" "suitable \<noteq> harmful"
  shows "hateAspect = harmful \<and> hateAspect \<noteq> loveAspect"
  using assms by simp

end
