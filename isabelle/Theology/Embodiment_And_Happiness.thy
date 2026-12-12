theory Embodiment_And_Happiness
  imports Presence_And_Rectitude Aquinas_HumanSoul
begin

lemma the_condition_required_of_an_intellectual_subject_can_remain_after_separation:
  fixes s :: "'s" and separated informsBody intellect capable :: "'s \<Rightarrow> bool"
  assumes "separated s" "\<And>x. separated x \<Longrightarrow> \<not> informsBody x" "intellect s" "\<And>x. intellect x \<Longrightarrow> capable x"
  shows "\<not> informsBody s \<and> capable s \<and> \<not> (\<forall>x. capable x \<longrightarrow> informsBody x)" using assms by blast

lemma the_subsisting_soul_is_an_exception_to_the_proposal_that_every_part_loses_its_being:
  fixes soul :: "'e" and bodily organBound operatesApart subsists isPart :: "'e \<Rightarrow> bool" and knows :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes range: "\<forall>f. knows soul f" and limited: "\<forall>x. bodily x \<or> organBound x \<longrightarrow> (\<exists>f. \<not> knows x f)"
    and exercise: "\<forall>x. \<not> organBound x \<longrightarrow> operatesApart x" and being: "\<forall>x. operatesApart x \<longrightarrow> subsists x"
    and component: "isPart soul"
  shows "subsists soul \<and> \<not> (\<forall>x. isPart x \<longrightarrow> \<not> subsists x)"
  using unrestricted_intellection_and_subsistence[where bodily=bodily and organBound=organBound and knows=knows and soul=soul and operatesApart=operatesApart and subsists=subsists, OF range limited exercise being] component by blast

lemma a_perfection_predicated_through_a_part_can_persist_in_its_bearer:
  fixes constituent whole :: "'e" and belongsTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool" and bearsProperty retains hasAfter :: "'e \<Rightarrow> bool"
  assumes "belongsTo constituent whole" "bearsProperty constituent" "\<And>x y. belongsTo x y \<Longrightarrow> bearsProperty x \<Longrightarrow> bearsProperty y"
    "retains constituent" "\<And>x. bearsProperty x \<Longrightarrow> retains x \<Longrightarrow> hasAfter x" "constituent \<noteq> whole"
  shows "bearsProperty whole \<and> (\<exists>x. hasAfter x \<and> x \<noteq> whole)" using assms by blast

lemma an_unrealized_further_participation_does_not_have_the_effect_of_a_contrary:
  fixes s :: "'s" and enjoys bodyShares contrary complete :: "'s \<Rightarrow> bool"
  assumes "enjoys s" "\<not> bodyShares s" "\<And>x. contrary x \<Longrightarrow> \<not> enjoys x" "\<And>x. complete x \<Longrightarrow> bodyShares x"
  shows "\<not> contrary s \<and> \<not> complete s \<and> enjoys s \<and> \<not> (\<forall>x. \<not> bodyShares x \<longrightarrow> \<not> enjoys x)" using assms by blast

lemma bodily_participation_can_increase_the_extension_with_equal_intensity:
  shows "\<exists>degree :: bool \<Rightarrow> nat. \<exists>shares :: bool \<Rightarrow> bool \<Rightarrow> bool. degree False = degree True \<and> 0 < degree True \<and> shares False False \<and>
    \<not> shares False True \<and> shares True True \<and> (\<forall>b. shares False b \<longrightarrow> shares True b)"
  by (rule exI[of _ "\<lambda>_. 1"], rule exI[of _ "\<lambda>s b. \<not> b \<or> s"], simp)

lemma an_angel_can_have_its_entire_measure_while_a_soul_already_has_the_clearer_vision:
  shows "\<exists>clarity :: bool \<Rightarrow> nat. \<exists>current future :: bool \<Rightarrow> bool \<Rightarrow> bool.
    clarity False < clarity True \<and> (\<forall>m. future False m \<longrightarrow> current False m) \<and> (\<exists>m. future True m \<and> \<not> current True m)"
  by (rule exI[of _ "\<lambda>s. if s then 2 else 1"], rule exI[of _ "\<lambda>_ m. \<not> m"], rule exI[of _ "\<lambda>s m. \<not> m \<or> s"], auto)

lemma applying_the_apocalyptic_blessing_during_separation_excludes_universal_deferral:
  fixes p :: "'p" and diesInLord separated happy :: "'p \<Rightarrow> bool"
  assumes "diesInLord p" "separated p" "\<And>x. diesInLord x \<Longrightarrow> happy x"
  shows "happy p \<and> \<not> (\<forall>x. separated x \<longrightarrow> \<not> happy x)" using assms by blast

lemma contemplation_of_a_sensible_nature_in_this_life_requires_a_bodily_organ:
  fixes mind :: "'e" and nature :: "'f" and understands particular turnsToImage sensed :: "'e \<Rightarrow> 'f \<Rightarrow> bool" and hasOrgan :: "'e \<Rightarrow> bool"
  assumes understanding: "understands mind nature" and embodied: "\<forall>x f. understands x f \<longrightarrow> particular x f"
    and access: "\<forall>x f. particular x f \<longrightarrow> turnsToImage x f" and origin: "\<And>x f. turnsToImage x f \<Longrightarrow> sensed x f"
    and organ: "\<And>x f. turnsToImage x f \<Longrightarrow> hasOrgan x"
  shows "hasOrgan mind \<and> sensed mind nature"
  using an_embodied_act_of_contemplation_has_a_sensory_prerequisite_through_its_image[where mind=mind and nature=nature and
    understands=understands and particular=particular and turns_to_image=turnsToImage and sensed=sensed, OF understanding embodied access origin] organ by blast

lemma pauline_presence_and_the_exclusion_of_images_distinguish_the_two_grounds_for_separated_vision:
  fixes p :: "'p" and separated present faithAlone sees viaImage needsBody :: "'p \<Rightarrow> bool"
  assumes paul: "\<forall>x. separated x \<longrightarrow> present x" and away: "\<forall>x. faithAlone x \<longrightarrow> \<not> present x" and modes: "\<forall>x. faithAlone x \<or> sees x"
    and saint: "separated p" and medium: "\<And>x. needsBody x \<Longrightarrow> viaImage x" and essence: "\<And>x. sees x \<Longrightarrow> \<not> viaImage x"
  shows "sees p \<and> \<not> needsBody p \<and> \<not> (\<forall>x. separated x \<longrightarrow> \<not> sees x)"
  using separated_saints_have_vision[where separatedSaint=separated and present=present and faithWithoutSight=faithAlone and sees=sees and p=p,
    OF paul away modes saint] saint medium essence by blast

lemma bodily_excellence_can_adorn_happiness_without_being_its_object:
  fixes body :: "'g" and bodily adorns ultimate :: "'g \<Rightarrow> bool"
  assumes "bodily body" "adorns body" "\<And>g. bodily g \<Longrightarrow> \<not> ultimate g"
  shows "adorns body \<and> \<not> ultimate body \<and> \<not> (\<forall>g. adorns g \<longrightarrow> ultimate g)" using assms by blast

lemma a_noninstrumental_condition_can_matter_by_removing_an_impediment:
  fixes s :: "'s" and instrument burdens unobstructed :: "'s \<Rightarrow> bool"
  assumes "\<not> instrument s" "burdens s" "\<And>t. burdens t \<Longrightarrow> \<not> unobstructed t"
  shows "\<not> unobstructed s \<and> \<not> (\<forall>t. \<not> instrument t \<longrightarrow> unobstructed t)" using assms by blast

lemma removal_of_the_corruptible_burden_is_compatible_with_spiritual_embodiment:
  fixes s :: "'s" and spiritual embodied burdens :: "'s \<Rightarrow> bool"
  assumes "spiritual s" "\<And>t. spiritual t \<Longrightarrow> embodied t" "\<And>t. spiritual t \<Longrightarrow> \<not> burdens t"
  shows "embodied s \<and> \<not> burdens s \<and> \<not> (\<forall>t. \<not> burdens t \<longrightarrow> \<not> embodied t)" using assms by blast

lemma the_reward_promised_in_isaiah_includes_a_bodily_good_on_the_stated_reading:
  fixes renewal :: "'g" and promised bodily inReward :: "'g \<Rightarrow> bool"
  assumes "promised renewal" "bodily renewal" "\<And>g. promised g \<Longrightarrow> inReward g"
  shows "\<exists>g. bodily g \<and> inReward g" using assms by blast

lemma natural_union_and_the_two_roles_of_the_spiritual_body_exclude_compulsory_flight:
  fixes p :: "'p" and union :: "'g" and natural excludes :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and perfect flee burdens overflow incorrupt :: "'p \<Rightarrow> bool"
  assumes nature: "natural p union" and fitting: "\<forall>x y. perfect x \<longrightarrow> natural x y \<longrightarrow> \<not> excludes x y"
    and flight: "\<forall>x. flee x \<longrightarrow> excludes x union" and blessed: "perfect p"
    and hindrance: "\<And>x. burdens x \<Longrightarrow> \<not> perfect x" and communicates: "\<And>x. perfect x \<Longrightarrow> overflow x" and body: "\<And>x. overflow x \<Longrightarrow> incorrupt x"
  shows "\<not> flee p \<and> \<not> burdens p \<and> incorrupt p"
  using perfection_does_not_require_disembodiment[where natural=natural and excludes=excludes and perfected=perfect and mustFleeBody=flee and p=p and bodilyUnion=union,
    OF nature fitting flight blessed] blessed hindrance communicates body by blast

lemma augustines_alternative_explanations_leave_the_causal_role_of_natural_desire_open:
  shows "\<exists>hasDesire differs :: bool \<Rightarrow> bool. \<exists>accountsFor :: bool \<Rightarrow> bool \<Rightarrow> bool.
    (\<forall>s. hasDesire s \<and> differs s) \<and> (\<forall>s. accountsFor s True \<or> accountsFor s False) \<and>
    (\<forall>s c. accountsFor s c \<longrightarrow> differs s) \<and> accountsFor True True \<and> (accountsFor False False \<and> \<not> accountsFor False True)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>s c. s = c"], auto)

end
