theory The_Animal_The_Whole_And_The_Superfluous_Part
  imports Moral_Sorrow_Causes Aquinas_UndividedBeingAndNumber Moral_Delight_Causes
begin

lemma the_loss_of_constitutive_unity_can_destroy_the_whole_without_annihilating_every_part:
  assumes form: "\<forall>t. whole t \<longleftrightarrow> united t" and intact: "united initial" and dissolved: "\<not> united final"
    and parts: "materialRemains final"
  shows "(whole initial \<and> \<not> whole final \<and> materialRemains final) \<and> \<not> (\<forall>t. materialRemains t \<longrightarrow> whole t)"
  using dissolution_of_the_unity_of_a_composite_ends_the_being_of_the_whole_in_that_form[where united=united and existsAsWhole=whole and before=initial and after=final, OF form intact dissolved] parts by blast

lemma appetite_for_constitutive_unity_explains_pain_at_its_loss_without_making_every_union_desirable:
  assumes principle: "essential due" and addition: "joins incidental \<and> \<not> desired incidental"
    and constitutes: "\<forall>g. essential g \<longrightarrow> perfects g" and seeks: "\<forall>g. perfects g \<longrightarrow> desired g"
    and loss: "\<forall>g. desired g \<longrightarrow> lossPainful g"
  shows "(desired due \<and> lossPainful due) \<and> \<not> (\<forall>g. joins g \<longrightarrow> desired g)"
  using loss_of_unity_as_cause_of_sorrow[where unifies=essential and unity=due and perfects=perfects and desired=desired and lossPainful=lossPainful, OF principle constitutes seeks loss] addition principle constitutes seeks by blast

lemma an_animals_felt_resistance_to_division_supplies_a_sign_absent_from_mere_divisibility:
  assumes "division living \<and> feels living" "division inert \<and> \<not> feels inert"
    "\<And>b. division b \<Longrightarrow> feels b \<Longrightarrow> resists b" "\<And>b. resists b \<Longrightarrow> seeksCohesion b"
  shows "(resists living \<and> seeksCohesion living) \<and> \<not> (\<forall>b. division b \<longrightarrow> feels b)"
  using assms by blast

lemma nourishment_does_not_make_all_pleasure_repletion_or_every_repletion_pleasant:
  assumes "fills meal \<and> pleasant meal" "pleasant learning \<and> \<not> fromDeficiency learning" "fills extra \<and> \<not> pleasant extra"
  shows "(\<exists>a. fills a \<and> pleasant a) \<and> \<not> (\<forall>a. pleasant a \<longrightarrow> fromDeficiency a) \<and> \<not> (\<forall>a. fills a \<longrightarrow> pleasant a)"
  using assms by blast

lemma removing_a_surplus_and_sensing_a_separation_give_two_reasons_for_finding_it_welcome:
  fixes excess restores welcomes :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes first: "separates surplus \<and> excess p surplus" and order: "\<forall>x y. excess x y \<longrightarrow> restores x y"
    and good: "\<forall>x y. restores x y \<longrightarrow> welcomes x y" and second: "separates perceived \<and> joinsToSense perceived"
    and sense: "\<And>g. joinsToSense g \<Longrightarrow> welcomes p g"
  shows "(welcomes p surplus \<and> welcomes p perceived) \<and> \<not> (\<forall>g. separates g \<longrightarrow> \<not> welcomes p g)"
proof -
  have ex: "excess p surplus" using first by blast
  have welcomed: "welcomes p surplus" by (rule change_can_restore_due_measure[where excess=excess and removalRestores=restores and welcomesRemoval=welcomes and p=p and source=surplus, OF ex order good])
  from welcomed first second sense show ?thesis by blast
qed

lemma seeking_separation_from_a_corrupting_thing_can_depend_on_love_of_the_unity_preserved:
  fixes union removal :: "'a" and protects forSake priority :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes protect: "protects removal union" and motive: "\<And>x y. protects x y \<Longrightarrow> forSake x y"
    and order: "\<forall>x y. forSake x y \<longrightarrow> priority y x" and asymmetric: "\<forall>x y. priority x y \<longrightarrow> \<not> priority y x"
  shows "(protects removal union \<and> priority union removal) \<and> \<not> priority removal union"
proof -
  have h: "forSake removal union" using protect motive by blast
  from pursuit_of_good_prior_to_avoidance[where forSakeOf=forSake and primaryTo=priority and pursuit=union and flight=removal, OF h order asymmetric] protect show ?thesis by blast
qed

lemma thwarting_the_unity_in_which_a_wholes_good_consists_can_grieve_the_living_subject:
  fixes constitutive good wants :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and damages prevents :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and repugnant grieves :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes whole: "constitutive p unity" and perfection: "\<And>a g. constitutive a g \<Longrightarrow> good a g"
    and appetite: "\<And>a g. good a g \<Longrightarrow> wants a g" and wound: "damages injury unity"
    and division: "\<And>e g. damages e g \<Longrightarrow> prevents e g"
    and opposition: "\<forall>a g e. wants a g \<longrightarrow> prevents e g \<longrightarrow> repugnant a e" and felt: "\<forall>a e. repugnant a e \<longrightarrow> grieves a e"
  shows "wants p unity \<and> grieves p injury"
proof -
  have inclination: "wants p unity" using appetite perfection whole by blast
  have h: "prevents injury unity" using wound division by blast
  from thwarted_desire_can_cause_sorrow[where desires=wants and prevents=prevents and contrary=repugnant and grievesAt=grieves and p=p and g=unity and e=injury, OF inclination h opposition felt] inclination show ?thesis by blast
qed


end
