theory Substances36
  imports Main
begin

text \<open>Which constituents belong to what a body is? Suárez distinguishes the matter and form of the
  whole, its capacity for spatial extension, and its actual dimensions.\<close>

text \<open>DM XXXVI.1, paragraphs 2--7, 10--13.\<close>
theorem material_and_corporeal_substance:
  fixes MaterialSubstance CorporealSubstance Substantial CapableOfThreeDimensionalExtension
      ImmaterialWithoutBodilyParts
      :: "'a \<Rightarrow> bool"
    and ConstitutesMaterialWhole :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x :: 'a
  assumes material_constitution: "MaterialSubstance x \<longleftrightarrow> (\<exists> m f. ConstitutesMaterialWhole m f x)"
      and bodily_capacity: "CorporealSubstance x \<longleftrightarrow> Substantial x \<and> CapableOfThreeDimensionalExtension x"
      and constitution_yields_capacity: "\<forall> m f. ConstitutesMaterialWhole m f x \<longrightarrow> Substantial x \<and> CapableOfThreeDimensionalExtension x"
      and alternatives_for_substance: "Substantial x \<longrightarrow> (\<exists> m f. ConstitutesMaterialWhole m f x) \<or> ImmaterialWithoutBodilyParts x"
      and spirits_lack_spatial_capacity: "ImmaterialWithoutBodilyParts x \<longrightarrow> \<not> CapableOfThreeDimensionalExtension x"
  shows "(MaterialSubstance x \<longleftrightarrow> CorporealSubstance x) \<and> (MaterialSubstance x \<longrightarrow> CapableOfThreeDimensionalExtension x)"
  using assms by blast

text \<open>DM XXXVI.1, paragraphs 2--7, 10--13.\<close>
theorem corporeality_survives_loss_of_actual_quantity:
  fixes MaterialFormAndMatterAt CorporealAt HasActualDimensionsAt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x w :: 'a
  assumes constitution_retained: "MaterialFormAndMatterAt x w"
      and constitution_suffices: "\<forall> y v. MaterialFormAndMatterAt y v \<longrightarrow> CorporealAt y v"
      and actual_dimensions_absent: "\<not> HasActualDimensionsAt x w"
  shows "\<not> (\<forall> y v. CorporealAt y v \<longleftrightarrow> HasActualDimensionsAt y v)"
  using assms by blast

text \<open>DM XXXVI.2, paragraphs 3--13, 15--16.\<close>
theorem matter_belongs_to_the_essential_whole:
  fixes MatterOf FormOf IntrinsicPrinciple EssentialPart :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and m f x :: 'a
  assumes material_part: "MatterOf m x"
      and formal_part: "FormOf f x"
      and distinct_principles: "m \<noteq> f"
      and matter_is_intrinsic: "\<forall> y. MatterOf y x \<longrightarrow> IntrinsicPrinciple y x"
      and form_is_intrinsic: "\<forall> y. FormOf y x \<longrightarrow> IntrinsicPrinciple y x"
      and intrinsic_parts_essential: "\<forall> y. IntrinsicPrinciple y x \<longrightarrow> EssentialPart y x"
  shows "EssentialPart m x \<and> EssentialPart f x \<and> \<not> (\<forall> p. EssentialPart p x \<longrightarrow> p = f)"
  using assms by (metis)

text \<open>DM XXXVI.3, paragraphs 7--15, 17--18.\<close>
theorem whole_and_united_parts:
  fixes Constituent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and w u m f :: 'a
  assumes same_constituents: "\<forall> p. Constituent p w \<longleftrightarrow> Constituent p u"
      and form_in_whole: "Constituent f w"
      and form_not_in_matter: "\<not> Constituent f m"
      and matter_in_whole: "Constituent m w"
      and matter_not_in_form: "\<not> Constituent m f"
      and constitution_suffices_for_identity: "(\<forall> p. Constituent p w \<longleftrightarrow> Constituent p u) \<longrightarrow> w = u"
  shows "w = u \<and> w \<noteq> m \<and> w \<noteq> f"
  using assms by (metis)

end
