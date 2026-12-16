(** * Generic raylib bindings: extraction to C++

    Re-exports [RaylibDefs.v] and maps its effects onto the thin inline
    wrappers in [raylib_helpers.h]. Splitting the mappings out keeps the
    definitions usable under any extraction flavor. *)

From Crane Require Import Mapping.Std Mapping.NatInt Mapping.Real Monads.ITree.
From Crane Require Extraction.
From Rubik Require Export Native.Bindings.RaylibDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** A raylib resource: a small struct naming an object on the graphics card,
    which copies share and only its unload call frees. *)
Local Definition rl_handle {T : Type} (cpp : PrimString.string)
  (pass : HandlePass) : TypeMapping T :=
  {| type_headers := ["raylib_helpers.h"];
     type_cpp := Name cpp;
     type_components := [];
     type_copy := BitCopy;
     type_access := MutableHandle pass;
     type_views := NoViews T;
     type_interface := AbstractInterface;
     type_model := Identity;
     type_lifetime := ExternallyOwned;
     type_release := OrdinaryRelease;
     type_numerals := None |}.

(** Both are structs of some forty bytes, so a reference is cheaper. *)
#[export] Instance rl_texture_mapping : TypeMapping rl_texture :=
  rl_handle "rl_texture" HandleByConstReference.
#[export] Instance rl_font_mapping : TypeMapping rl_font :=
  rl_handle "rl_font" HandleByConstReference.

(** A raylib operation: a call of the helper [callee] on [body], whose
    arguments [args] are read. Text is read canonically, as the
    null-terminated string raylib needs. *)
Local Definition rl_call {d : Declaration} (args : list PrimString.string)
  (callee : PrimString.string) (body : list Term) : OperationMapping d :=
  effect_cpp ["raylib_helpers.h"] args (Structured (Call callee [] body)).

(** The same, passing the arguments straight through. *)
Local Definition rl_op {d : Declaration} (callee : PrimString.string)
  (args : list PrimString.string) : OperationMapping d :=
  rl_call args callee (List.map Arg args).

(** The records of [RaylibDefs.v], as the flat scalars the helpers take. *)
Local Definition color_of (c : PrimString.string) : list Term :=
  List.map (Member (Arg c)) ["cr"; "cg"; "cb"; "ca"].
Local Definition vec3_of (v : Term) : list Term :=
  List.map (Member v) ["v3x"; "v3y"; "v3z"].
Local Definition rect_of (r : PrimString.string) : list Term :=
  List.map (Member (Arg r)) ["rx"; "ry"; "rw"; "rh"].

(** Window lifetime and geometry. *)
#[export] Instance rl_init_window_mapping : OperationMapping (Ref (@rl_init_window)) :=
  rl_op "rl_init_window" ["title"; "w"; "h"].
#[export] Instance rl_close_window_mapping : OperationMapping (Ref (@rl_close_window)) :=
  rl_op "rl_close_window" [].
#[export] Instance rl_should_close_mapping : OperationMapping (Ref (@rl_should_close)) :=
  rl_op "rl_should_close" [].
#[export] Instance rl_set_target_fps_mapping : OperationMapping (Ref (@rl_set_target_fps)) :=
  rl_op "rl_set_target_fps" ["fps"].
#[export] Instance rl_screen_size_mapping : OperationMapping (Ref (@rl_screen_size)) :=
  rl_op "rl_screen_size" [].

(** Frame boundaries. *)
#[export] Instance rl_begin_drawing_mapping : OperationMapping (Ref (@rl_begin_drawing)) :=
  rl_op "rl_begin_drawing" [].
#[export] Instance rl_end_drawing_mapping : OperationMapping (Ref (@rl_end_drawing)) :=
  rl_op "rl_end_drawing" [].
#[export] Instance rl_clear_rgba_mapping : OperationMapping (Ref (@rl_clear_rgba)) :=
  rl_op "rl_clear" ["r"; "g"; "b"; "a"].

(** Time and randomness. *)
#[export] Instance rl_time_mapping : OperationMapping (Ref (@rl_time)) :=
  rl_op "rl_time" [].
#[export] Instance rl_random_mapping : OperationMapping (Ref (@rl_random)) :=
  rl_op "rl_random" ["lo"; "hi"].

(** Input. *)
#[export] Instance rl_code_pressed_mapping : OperationMapping (Ref (@rl_code_pressed)) :=
  rl_op "rl_key_pressed" ["code"].
#[export] Instance rl_code_down_mapping : OperationMapping (Ref (@rl_code_down)) :=
  rl_op "rl_key_down" ["code"].
#[export] Instance rl_button_code_pressed_mapping : OperationMapping (Ref (@rl_button_code_pressed)) :=
  rl_op "rl_button_pressed" ["code"].
#[export] Instance rl_button_code_down_mapping : OperationMapping (Ref (@rl_button_code_down)) :=
  rl_op "rl_button_down" ["code"].
#[export] Instance rl_mouse_mapping : OperationMapping (Ref (@rl_mouse)) :=
  rl_op "rl_mouse" [].
#[export] Instance rl_mouse_delta_mapping : OperationMapping (Ref (@rl_mouse_delta)) :=
  rl_op "rl_mouse_delta" [].
#[export] Instance rl_wheel_mapping : OperationMapping (Ref (@rl_wheel)) :=
  rl_op "rl_wheel" [].
#[export] Instance rl_mouse_scale_mapping : OperationMapping (Ref (@rl_mouse_scale)) :=
  rl_op "rl_mouse_scale" ["x"; "y"].

(** Fonts and two-dimensional drawing. *)
#[export] Instance rl_load_font_mapping : OperationMapping (Ref (@rl_load_font)) :=
  rl_op "rl_load_font" ["path"; "size"].
#[export] Instance rl_unload_font_mapping : OperationMapping (Ref (@rl_unload_font)) :=
  rl_op "rl_unload_font" ["font"].
#[export] Instance rl_rectangle_rgba_mapping : OperationMapping (Ref (@rl_rectangle_rgba)) :=
  rl_op "rl_rectangle" ["x"; "y"; "w"; "h"; "roundness"; "r"; "g"; "b"; "a"].
#[export] Instance rl_text_rgba_mapping : OperationMapping (Ref (@rl_text_rgba)) :=
  rl_op "rl_text" ["font"; "s"; "x"; "y"; "size"; "spacing"; "r"; "g"; "b"; "a"].
#[export] Instance rl_text_width_mapping : OperationMapping (Ref (@rl_text_width)) :=
  rl_op "rl_text_width" ["font"; "s"; "size"; "spacing"].
#[export] Instance rl_begin_2d_mapping : OperationMapping (Ref (@rl_begin_2d)) :=
  rl_op "rl_begin_2d" ["zoom"].
#[export] Instance rl_end_2d_mapping : OperationMapping (Ref (@rl_end_2d)) :=
  rl_op "rl_end_2d" [].

(** Three-dimensional drawing. *)
#[export] Instance rl_begin_3d_at_mapping : OperationMapping (Ref (@rl_begin_3d_at)) :=
  rl_op "rl_begin_3d" ["px"; "py"; "pz"; "tx"; "ty"; "tz"; "ux"; "uy"; "uz"; "fovy"].
#[export] Instance rl_end_3d_mapping : OperationMapping (Ref (@rl_end_3d)) :=
  rl_op "rl_end_3d" [].
#[export] Instance rl_cube_rgba_mapping : OperationMapping (Ref (@rl_cube_rgba)) :=
  rl_op "rl_cube" ["x"; "y"; "z"; "w"; "h"; "d"; "r"; "g"; "b"; "a"].
#[export] Instance rl_push_mapping : OperationMapping (Ref (@rl_push)) :=
  rl_op "rl_push" [].
#[export] Instance rl_pop_mapping : OperationMapping (Ref (@rl_pop)) :=
  rl_op "rl_pop" [].
#[export] Instance rl_rotate_about_mapping : OperationMapping (Ref (@rl_rotate_about)) :=
  rl_op "rl_rotate" ["degrees"; "x"; "y"; "z"].

(** Off-screen targets. *)
#[export] Instance rl_load_target_mapping : OperationMapping (Ref (@rl_load_target)) :=
  rl_op "rl_load_target" ["w"; "h"].
#[export] Instance rl_unload_target_mapping : OperationMapping (Ref (@rl_unload_target)) :=
  rl_op "rl_unload_target" ["t"].
#[export] Instance rl_begin_target_mapping : OperationMapping (Ref (@rl_begin_target)) :=
  rl_op "rl_begin_target" ["t"].
#[export] Instance rl_end_target_mapping : OperationMapping (Ref (@rl_end_target)) :=
  rl_op "rl_end_target" [].
#[export] Instance rl_draw_target_mapping : OperationMapping (Ref (@rl_draw_target)) :=
  rl_op "rl_draw_target" ["t"; "x"; "y"].

(** Files. *)
#[export] Instance rl_screenshot_mapping : OperationMapping (Ref (@rl_screenshot)) :=
  rl_op "rl_screenshot" ["path"].
#[export] Instance rl_file_exists_mapping : OperationMapping (Ref (@rl_file_exists)) :=
  rl_op "rl_file_exists" ["path"].

(** The structured wrappers, mapped through the same helpers so that no
    polymorphic Rocq body is ever generated for them. *)
#[export] Instance rl_clear_mapping : OperationMapping (Ref (@rl_clear)) :=
  rl_call ["c"] "rl_clear" (color_of "c").
#[export] Instance rl_rectangle_mapping : OperationMapping (Ref (@rl_rectangle)) :=
  rl_call ["r"; "roundness"; "c"] "rl_rectangle"
    (rect_of "r" ++ [Arg "roundness"] ++ color_of "c")%list.
#[export] Instance rl_text_mapping : OperationMapping (Ref (@rl_text)) :=
  rl_call ["font"; "s"; "x"; "y"; "size"; "spacing"; "c"] "rl_text"
    (List.map Arg ["font"; "s"; "x"; "y"; "size"; "spacing"] ++ color_of "c")%list.
#[export] Instance rl_begin_3d_mapping : OperationMapping (Ref (@rl_begin_3d)) :=
  rl_call ["c"] "rl_begin_3d"
    (vec3_of (Member (Arg "c") "cam_at") ++ vec3_of (Member (Arg "c") "cam_to") ++
     vec3_of (Member (Arg "c") "cam_up") ++ [Member (Arg "c") "cam_fovy"])%list.
#[export] Instance rl_cube_mapping : OperationMapping (Ref (@rl_cube)) :=
  rl_call ["centre"; "size"; "c"] "rl_cube"
    (vec3_of (Arg "centre") ++ vec3_of (Arg "size") ++ color_of "c")%list.
#[export] Instance rl_rotate_mapping : OperationMapping (Ref (@rl_rotate)) :=
  rl_call ["degrees"; "axis"] "rl_rotate" (Arg "degrees" :: vec3_of (Arg "axis")).
