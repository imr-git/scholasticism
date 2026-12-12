(* Run once per project heap, after isabelle build -b. Project fact identifiers
   include the declaring theory, even for interpreted copies of locale facts. *)
local
  val root = Path.explode "isabelle";
  fun theories dir = File.read_dir dir |> map_filter (fn s =>
    if String.isSuffix ".thy" s then SOME (unsuffix ".thy" s) else NONE);
  val loaded = Thy_Info.get_names ();
  val theology = exists (fn s => Long_Name.base_name s = "Sacramental_Causality") loaded;
  val wanted = theories (if theology then root + Path.basic "Theology" else root);
  val target = if theology then "theology" else "suarez";
  val project = loaded |> filter (member (op =) wanted o Long_Name.base_name);
  val _ = length project = length wanted orelse error "Unexpected project theory count";
  val absent = subtract (op =) (map Long_Name.base_name project) wanted;
  val _ = null absent orelse error ("Theories not loaded: " ^ commas absent);
  val index = Symtab.make_set project;
  val out = TextIO.openOut ("output/audit-work/" ^ target ^ ".tsv");
  fun show (id: Proofterm.thm_id, name) =
    Long_Name.base_name (#theory_name id) ^ "/" ^ Thm_Name.print name;
  fun emit group =
    let
      val thy = Thy_Info.get_theory group;
      val ctxt = Proof_Context.init_global thy;
      val render = Syntax.string_of_term ctxt #> YXML.content_of
        #> String.translate (fn c => if Char.isSpace c then " " else str c);
      val locals = Locale.get_locales thy |> map Long_Name.base_name;
      fun original (name, _) =
        let val ns = Long_Name.qualifier name
        in ns = Context.theory_base_name thy orelse member (op =) locals (Long_Name.base_name ns) end;
      val deps = Thm_Deps.thm_deps thy;
      val names = Global_Theory.dest_thm_names thy;
      val facts = map (fn (_, n) => Global_Theory.get_thm_name thy (n, Position.none)) names;
      fun write ((id,n),th) =
        let
          val edges = deps [th] |> filter (Symtab.defined index o #theory_name o #1)
            |> map show |> sort_distinct string_ord;
          val pieces = [show (id,n), if original n then "1" else "0", space_implode "|" edges,
            render (Thm.concl_of th)] @ map render (Thm.prems_of th);
        in TextIO.output (out, space_implode "\t" pieces ^ "\n") end;
      val _ = List.app write (names ~~ facts);
    in map show names ~~ facts end;
  val all = maps emit (sort string_ord project);
  val _ = TextIO.closeOut out;
  (* Isolate affected facts even when an automatic package generated them. *)
  fun scan [] = []
    | scan group =
      let val oracles = Thm_Deps.all_oracles (map snd group) |> map (#1 o #1) |> distinct (op =)
      in if null oracles then []
         else if length group = 1 then [fst (hd group) ^ "\t" ^ commas oracles ^ "\n"]
         else let val (l,r) = chop (length group div 2) group in scan l @ scan r end end;
  val marked = scan all;
  val _ = File.write_list (Path.explode ("output/audit-work/" ^ target ^ "-oracles.tsv")) marked;
in
  val _ = writeln (target ^ ": " ^ string_of_int (length all) ^
    " facts in " ^ string_of_int (length project) ^ " theories, " ^
    string_of_int (length marked) ^ " facts with oracle dependencies.");
end;
