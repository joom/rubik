(** * Cancellable background jobs: extraction to C++

    Re-exports [JobDefs.v] and maps its effects onto the header in
    [background_job.hpp], which spawns one detached thread per job and keeps
    its result in a cell both sides share. *)

From Crane Require Import Mapping.Std Monads.ITree.
From Crane Require Extraction.
From Rubik Require Export Native.Bindings.JobDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** A job is a shared handle: copies name one cell, which polling empties and
    cancelling closes, so it is passed by [const] reference. *)
#[export] Instance job_mapping (B : Type) : TypeMapping (job B) :=
  {| type_headers := ["background_job.hpp"];
     type_cpp := Apply "crane::job" [TypeArg (SourceType B)];
     type_components := [];
     type_copy := RetainIdentity;
     type_access := MutableHandle HandleByConstReference;
     type_views := NoViews (job B);
     type_interface := AbstractInterface;
     type_model := Identity;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}.

(** Each event is performed where it is triggered. *)
#[export] Instance jobE_mapping (T : Type) : TypeMapping (jobE T) :=
  event_family ["background_job.hpp"]
    [event (Ref (@StartJob)) "crane::job_start(%a0, %a1)";
     event (Ref (@PollJob)) "%a0.poll()";
     event (Ref (@CancelJob)) "%a0.cancel()"].

(** The function and its argument move to the worker. *)
#[export] Instance job_start_mapping : OperationMapping (Ref (@job_start)) :=
  effect_args ["background_job.hpp"] (uses Take ["f"; "a"])
    (Structured (Call "crane::job_start" [] [Arg "f"; Arg "a"])).
#[export] Instance job_poll_mapping : OperationMapping (Ref (@job_poll)) :=
  effect_args [] (uses Write ["h"]) (Structured (Method (Arg "h") "poll" [])).
#[export] Instance job_cancel_mapping : OperationMapping (Ref (@job_cancel)) :=
  effect_args [] (uses Write ["h"]) (Structured (Method (Arg "h") "cancel" [])).
