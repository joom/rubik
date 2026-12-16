(** * Process services: extraction to C++

    Re-exports [ProcDefs.v] and maps its effects onto the two wrappers in
    [process_helpers.h]. *)

From Crane Require Import Mapping.Std Monads.ITree.
From Crane Require Extraction.
From Rubik Require Export Native.Bindings.ProcDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** Each event is performed where it is triggered. *)
#[export] Instance procE_mapping (T : Type) : TypeMapping (procE T) :=
  event_family ["process_helpers.h"]
    [event (Ref GetEnv) "rl_getenv(%a0)"; event (Ref ExitNow) "rl_exit_now(%a0)"].

(** The name is passed to C, which needs the whole, null-terminated string. *)
#[export] Instance proc_getenv_mapping : OperationMapping (Ref (@proc_getenv)) :=
  effect_cpp ["process_helpers.h"] ["name"]
    (Structured (Call "rl_getenv" [] [Arg "name"])).
#[export] Instance proc_exit_mapping : OperationMapping (Ref (@proc_exit)) :=
  effect ["process_helpers.h"] ["code"] (Call "rl_exit_now" [] [Arg "code"]).
