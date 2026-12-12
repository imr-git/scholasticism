theory The_Pupil_Of_The_Eye_And_The_Debts_Of_Kinship
  imports Circumstances_Harm_And_Foreseeability Persons_Wronged_And_Persons_Responsible
begin

lemma zechariahs_comparison_can_refer_a_wrong_to_god_without_entailing_a_bodily_injury_to_god:
  fixes harmsDivine sacred asTouching :: "'a \<Rightarrow> bool" and damage gravity :: "'a \<Rightarrow> nat"
  assumes analogy: "\<forall>a. sacred a \<longrightarrow> asTouching a" and wrong: "sacred profanation \<and> \<not> harmsDivine profanation"
    and loss: "damage profanation < damage injury" and ord: "gravity injury < gravity profanation"
  shows "(asTouching profanation \<and> \<not> harmsDivine profanation) \<and> \<not> (\<forall>a. asTouching a \<longrightarrow> harmsDivine a) \<and>
    \<not> (\<forall>a b. damage a < damage b \<longrightarrow> gravity a < gravity b)"
  using an_act_can_assail_something_dedicated_to_god_without_damaging_the_divine_substance_and_so_harm_alone_does_not_measure_its_disorder[where profanation=profanation and injury=injury and harmsDivineSubstance=harmsDivine and violatesSacred=sacred and physicalDamage=damage and disorder=gravity] assms by blast

lemma the_debt_to_a_relative_can_aggravate_a_wrong_while_leaving_disposition_of_the_relatives_goods_with_the_owner:
  fixes kin extraDebt :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and owns consents mayDispose :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes bond: "kin actor relative" and duty: "\<forall> p q. kin p q \<longrightarrow> extraDebt p q" and title: "owns relative item"
    and reserved: "\<not> consents relative item" and right: "\<forall> g. owns relative g \<longrightarrow> mayDispose actor g \<longrightarrow> consents relative g"
  shows "extraDebt actor relative \<and> \<not> mayDispose actor item \<and> \<not> (\<forall> p q. extraDebt p q \<longrightarrow> (\<forall> g. owns q g \<longrightarrow> mayDispose p g))"
  using kinship_does_not_transfer_the_power_to_dispose_of_anothers_possessions_in_the_absence_of_consent[where actor=actor and kinsman=relative and property=item and kin=kin and owns=owns and consents=consents and mayDispose=mayDispose] assms by blast

end
