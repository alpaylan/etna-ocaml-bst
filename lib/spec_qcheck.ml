open Impl
open QCheck2
open QCheck2.Test
open QCheck2.Gen
open Printers

type test_result = {
  generated : int; (* Number of tests generated *)
  discards : int; (* Number of precondition discards *)
  passed : bool; (* Whether the test passed *)
  elapsed_s : float; (* Time taken for the test in microseconds *)
  counterexample : string option; (* The last falsified case, printed like bst-sampler prints one *)
}

(** The pred_* functions are the properties' cores, shared with the
    `test` runner (bst-replay) that replays recorded counterexamples:
    None = the precondition (the is_bst guards) failed, so the case
    counts as discarded, Some b = the check's verdict on a case that
    satisfied its precondition. *)

(** -- Validity properties *)
let pred_InsertValid (t, k, v) =
  if is_bst t then Some (is_bst (insert k v t)) else None

let pred_DeleteValid (t, k) =
  if is_bst t then Some (is_bst (delete k t)) else None

let pred_UnionValid (t, t') =
  if is_bst t && is_bst t' then Some (is_bst (union t t')) else None

(** -- Postcondition properties *)
let pred_InsertPost (t, k, k', v) =
  if is_bst t then
    Some (find k' (insert k v t) = if k = k' then Some v else find k' t)
  else None

let pred_DeletePost (t, k, k') =
  if is_bst t then
    Some (find k' (delete k t) = if k = k' then None else find k' t)
  else None

let pred_UnionPost (t, t', k) =
  if is_bst t && is_bst t' then
    Some
      (find k (union t t')
      =
      (* First tree takes precedence *)
      match (find k t, find k t') with
      | None, None -> None
      | None, Some v -> Some v
      | Some v, _ -> Some v)
  else None

(** -- Model-based properties *)
let pred_InsertModel (t, k, v) =
  if is_bst t then
    Some (to_list (insert k v t) = l_insert k v (delete_key k (to_list t)))
  else None

let pred_DeleteModel (t, k) =
  if is_bst t then Some (to_list (delete k t) = delete_key k (to_list t))
  else None

let pred_UnionModel (t, t') =
  if is_bst t && is_bst t' then
    Some (to_list (union t t') = List.sort compare (l_union (to_list t) (to_list t')))
  else None

(** Metamorphic properties *)
let pred_InsertInsert (t, k, k', v, v') =
  if is_bst t then
    Some
      (insert k v (insert k' v' t)
      === if k = k' then insert k v t else insert k' v' (insert k v t))
  else None

let pred_InsertDelete (t, k, k', v) =
  if is_bst t then
    Some
      (insert k v (delete k' t)
      === if k = k' then insert k v t else delete k' (insert k v t))
  else None

let pred_InsertUnion (t, t', k, v) =
  if is_bst t && is_bst t' then
    Some (insert k v (union t t') === union (insert k v t) t')
  else None

let pred_DeleteUnion (t, t', k) =
  if is_bst t && is_bst t' then
    Some (delete k (union t t') === union (delete k t) (delete k t'))
  else None

let pred_DeleteInsert (t, k, k', v) =
  if is_bst t then
    Some
      (delete k (insert k' v t)
      === if k = k' then delete k t else insert k' v (delete k t))
  else None

let pred_DeleteDelete (t, k, k') =
  if is_bst t then Some (delete k (delete k' t) === delete k' (delete k t))
  else None

let pred_UnionDeleteInsert (t, t', k, v) =
  if is_bst t && is_bst t' then
    Some (union (delete k t) (insert k v t') === insert k v (union t t'))
  else None

let pred_UnionUnionIdem t =
  if is_bst t then Some (union t t === t) else None

let pred_UnionUnionAssoc (t1, t2, t3) =
  if is_bst t1 && is_bst t2 && is_bst t3 then
    Some (union (union t1 t2) t3 = union t1 (union t2 t3))
  else None

(** Turn a pred_* into a QCheck2 property: a failed precondition becomes
    a QCheck2 assumption, so the case is discarded rather than failed. *)
let of_pred f x =
  match f x with
  | None -> assume false; true
  | Some b -> b

(** All these properties are generalized on the specific QCheck generator *)
let make ~name gen f ~print ~seed =
  let start_time = ref 0. in
  let end_time = ref 0. in
  fun () ->
    (* QCheck2.make_cell silently runs 0 iterations when
       count > max_int - 200 — internal `count + 200` overflow inside
       check_cell. max_int - 200 is the largest safe value (≈4.6×10^18
       tests on 64-bit), effectively infinite, so etna's wall-clock
       --timeout governs trial duration instead of a count cap. *)
    (* The counterexample is the last falsified case: QCheck2 shrinks by
       re-running the property on ever-smaller inputs, so the last one
       that failed is the shrunk case. It is printed exactly the way
       bst-sampler prints a case, so bst-replay can read it back. *)
    let cex = ref None in
    let f x =
      match f x with
      | r ->
          if not r then cex := Some (print x);
          r
      | exception e ->
          cex := Some (print x);
          raise e
    in
    ( make_cell ~name ~count:(max_int - 200) gen f |> fun c ->
      start_time := Unix.gettimeofday ();
      check_cell c ~rand:(Random.State.make [| seed |]) )
    |> fun result ->
    end_time := Unix.gettimeofday ();
    let elapsed_s = !end_time -. !start_time in
    let open QCheck2.TestResult in
    {
      generated = get_count_gen result;
      discards = get_count_gen result - get_count result;
      passed = is_success result;
      elapsed_s;
      counterexample = !cex;
    }

let int = nat_small

(** -- Invariants *)

(** -- Validity properties *)
let prop_Q_InsertValid gen seed =
  make ~name:"Q_InsertValid" (tup3 gen int int) (of_pred pred_InsertValid)
    ~print:(p3 (tree, pint, pint))
    ~seed

let prop_Q_DeleteValid gen seed =
  make ~name:"Q_DeleteValid" (tup2 gen int) (of_pred pred_DeleteValid)
    ~print:(p2 (tree, pint))
    ~seed

let prop_Q_UnionValid gen seed =
  make ~name:"Q_UnionValid" (tup2 gen gen) (of_pred pred_UnionValid)
    ~print:(p2 (tree, tree))
    ~seed

(** -- Postcondition properties *)
let prop_Q_InsertPost gen seed =
  make ~name:"Q_InsertPost" (tup4 gen int int int) (of_pred pred_InsertPost)
    ~print:(p4 (tree, pint, pint, pint))
    ~seed

let prop_Q_DeletePost gen seed =
  make ~name:"Q_DeletePost" (tup3 gen int int) (of_pred pred_DeletePost)
    ~print:(p3 (tree, pint, pint))
    ~seed

let prop_Q_UnionPost gen seed =
  make ~name:"Q_UnionPost" (tup3 gen gen int) (of_pred pred_UnionPost)
    ~print:(p3 (tree, tree, pint))
    ~seed

(** -- Model-based properties *)
let prop_Q_InsertModel gen seed =
  make ~name:"Q_InsertModel" (tup3 gen int int) (of_pred pred_InsertModel)
    ~print:(p3 (tree, pint, pint))
    ~seed

let prop_Q_DeleteModel gen seed =
  make ~name:"Q_DeleteModel" (tup2 gen int) (of_pred pred_DeleteModel)
    ~print:(p2 (tree, pint))
    ~seed

let prop_Q_UnionModel gen seed =
  make ~name:"Q_UnionModel" (tup2 gen gen) (of_pred pred_UnionModel)
    ~print:(p2 (tree, tree))
    ~seed

(** Metamorphic properties *)
let prop_Q_InsertInsert gen seed =
  make ~name:"Q_InsertInsert" (tup5 gen int int int int)
    (of_pred pred_InsertInsert)
    ~print:(p5 (tree, pint, pint, pint, pint))
    ~seed

let prop_Q_InsertDelete gen seed =
  make ~name:"Q_InsertDelete" (tup4 gen int int int) (of_pred pred_InsertDelete)
    ~print:(p4 (tree, pint, pint, pint))
    ~seed

let prop_Q_InsertUnion gen seed =
  make ~name:"Q_InsertUnion" (tup4 gen gen int int) (of_pred pred_InsertUnion)
    ~print:(p4 (tree, tree, pint, pint))
    ~seed

let prop_Q_DeleteUnion gen seed =
  make ~name:"Q_DeleteUnion" (tup3 gen gen int) (of_pred pred_DeleteUnion)
    ~print:(p3 (tree, tree, pint))
    ~seed

let prop_Q_DeleteInsert gen seed =
  make ~name:"Q_DeleteInsert" (tup4 gen int int int) (of_pred pred_DeleteInsert)
    ~print:(p4 (tree, pint, pint, pint))
    ~seed

let prop_Q_DeleteDelete gen seed =
  make ~name:"Q_DeleteDelete" (tup3 gen int int) (of_pred pred_DeleteDelete)
    ~print:(p3 (tree, pint, pint))
    ~seed

let prop_Q_UnionDeleteInsert gen seed =
  make ~name:"Q_UnionDeleteInsert" (tup4 gen gen int int)
    (of_pred pred_UnionDeleteInsert)
    ~print:(p4 (tree, tree, pint, pint))
    ~seed

let prop_Q_UnionUnionIdem gen seed =
  make ~name:"Q_UnionUnionIdem" gen (of_pred pred_UnionUnionIdem)
    ~print:tree
    ~seed

let prop_Q_UnionUnionAssoc gen seed =
  make ~name:"Q_UnionUnionAssoc" (tup3 gen gen gen)
    (of_pred pred_UnionUnionAssoc)
    ~print:(p3 (tree, tree, tree))
    ~seed
