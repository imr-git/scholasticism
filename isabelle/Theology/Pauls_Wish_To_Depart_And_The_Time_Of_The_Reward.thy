theory Pauls_Wish_To_Depart_And_The_Time_Of_The_Reward
  imports Embodiment_And_Happiness
begin

lemma a_wish_for_presence_alone_does_not_date_its_fulfilment:
  shows "\<exists>wishes present :: bool \<Rightarrow> bool.
    wishes False \<and> wishes True \<and> \<not> present False \<and> present True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>stage. stage"], simp)

lemma the_nonvain_desire_to_depart_and_be_present_excludes_deferral_on_aquinass_reading:
  fixes p :: "'p" and separated warrantedHope present faithAlone sees viaImage needsBody :: "'p \<Rightarrow> bool"
  assumes holy: "\<And>x. separated x \<Longrightarrow> warrantedHope x"
    and unfulfilled: "\<And>x. separated x \<Longrightarrow> \<not> present x \<Longrightarrow> \<not> warrantedHope x"
    and away: "\<And>x. faithAlone x \<Longrightarrow> \<not> present x" and modes: "\<And>x. faithAlone x \<or> sees x"
    and saint: "separated p" and medium: "\<And>x. needsBody x \<Longrightarrow> viaImage x" and essence: "\<And>x. sees x \<Longrightarrow> \<not> viaImage x"
  shows "present p \<and> sees p \<and> \<not> needsBody p"
proof -
  have attained: "\<And>x. separated x \<Longrightarrow> present x" using holy unfulfilled by blast
  have assumptions: "\<forall>x. separated x \<longrightarrow> present x" "\<forall>x. faithAlone x \<longrightarrow> \<not> present x" "\<forall>x. faithAlone x \<or> sees x"
    using attained away modes by blast+
  have result: "sees p \<and> \<not> needsBody p \<and> \<not> (\<forall>x. separated x \<longrightarrow> \<not> sees x)"
    by (rule pauline_presence_and_the_exclusion_of_images_distinguish_the_two_grounds_for_separated_vision[where p=p and separated=separated and present=present and faithAlone=faithAlone and sees=sees and viaImage=viaImage and needsBody=needsBody, OF assumptions(1) assumptions(2) assumptions(3) saint medium essence])
  show ?thesis using result attained[OF saint] by blast
qed

end
