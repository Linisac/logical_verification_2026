// Lean compiler output
// Module: LoVe.LoVe05_FunctionalProgramming_ExerciseSheet
// Imports: Init LoVe.LoVe04_ForwardProofs_Demo
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
LEAN_EXPORT lean_object* l_LoVe_Term_Repr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_lam_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_ctorIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_reverseAccu_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_app_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_drop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_drop___redArg___boxed(lean_object*, lean_object*);
static lean_object* l_LoVe_Term_repr___closed__2;
LEAN_EXPORT lean_object* l_LoVe_reverseAccu___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_take___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_app_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_reverseAccu(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_ctorIdx(lean_object*);
LEAN_EXPORT lean_object* l_LoVe_drop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_take___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_var_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_LoVe_Term_repr___closed__0;
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_repr(lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_var_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_Repr___lam__0___boxed(lean_object*, lean_object*);
static lean_object* l_LoVe_Term_repr___closed__3;
LEAN_EXPORT lean_object* l_LoVe_Term_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_take(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_Repr;
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_reverseAccu_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_repr___boxed(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_drop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_LoVe_Term_lam_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_LoVe_Term_repr___closed__4;
LEAN_EXPORT lean_object* l_LoVe_take___redArg(lean_object*, lean_object*);
static lean_object* l_LoVe_Term_repr___closed__1;
LEAN_EXPORT lean_object* l_LoVe_reverseAccu___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
if (lean_obj_tag(x_2) == 0)
{
return x_1;
}
else
{
uint8_t x_3; 
x_3 = !lean_is_exclusive(x_2);
if (x_3 == 0)
{
lean_object* x_4; 
x_4 = lean_ctor_get(x_2, 1);
lean_ctor_set(x_2, 1, x_1);
x_1 = x_2;
x_2 = x_4;
goto _start;
}
else
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_6 = lean_ctor_get(x_2, 0);
x_7 = lean_ctor_get(x_2, 1);
lean_inc(x_7);
lean_inc(x_6);
lean_dec(x_2);
x_8 = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(x_8, 0, x_6);
lean_ctor_set(x_8, 1, x_1);
x_1 = x_8;
x_2 = x_7;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_LoVe_reverseAccu(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_LoVe_reverseAccu___redArg(x_2, x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_reverseAccu_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
if (lean_obj_tag(x_2) == 0)
{
lean_object* x_5; 
lean_dec(x_4);
x_5 = lean_apply_1(x_3, x_1);
return x_5;
}
else
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; 
lean_dec(x_3);
x_6 = lean_ctor_get(x_2, 0);
lean_inc(x_6);
x_7 = lean_ctor_get(x_2, 1);
lean_inc(x_7);
lean_dec_ref(x_2);
x_8 = lean_apply_3(x_4, x_1, x_6, x_7);
return x_8;
}
}
}
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_reverseAccu_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_reverseAccu_match__1_splitter___redArg(x_3, x_4, x_5, x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* l_LoVe_drop___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 1)
{
lean_dec(x_1);
lean_inc(x_2);
return x_2;
}
else
{
if (lean_obj_tag(x_2) == 0)
{
lean_dec(x_1);
return x_2;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_ctor_get(x_2, 1);
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_sub(x_1, x_6);
lean_dec(x_1);
x_1 = x_7;
x_2 = x_5;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_LoVe_drop(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_LoVe_drop___redArg(x_2, x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_LoVe_drop___redArg___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_LoVe_drop___redArg(x_1, x_2);
lean_dec(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_LoVe_drop___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_LoVe_drop(x_1, x_2, x_3);
lean_dec(x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_LoVe_take___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 1)
{
lean_object* x_5; 
lean_dec(x_2);
x_5 = lean_box(0);
return x_5;
}
else
{
if (lean_obj_tag(x_2) == 0)
{
return x_2;
}
else
{
uint8_t x_6; 
x_6 = !lean_is_exclusive(x_2);
if (x_6 == 0)
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; 
x_7 = lean_ctor_get(x_2, 1);
x_8 = lean_unsigned_to_nat(1u);
x_9 = lean_nat_sub(x_1, x_8);
x_10 = l_LoVe_take___redArg(x_9, x_7);
lean_dec(x_9);
lean_ctor_set(x_2, 1, x_10);
return x_2;
}
else
{
lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; 
x_11 = lean_ctor_get(x_2, 0);
x_12 = lean_ctor_get(x_2, 1);
lean_inc(x_12);
lean_inc(x_11);
lean_dec(x_2);
x_13 = lean_unsigned_to_nat(1u);
x_14 = lean_nat_sub(x_1, x_13);
x_15 = l_LoVe_take___redArg(x_14, x_12);
lean_dec(x_14);
x_16 = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(x_16, 0, x_11);
lean_ctor_set(x_16, 1, x_15);
return x_16;
}
}
}
}
}
LEAN_EXPORT lean_object* l_LoVe_take(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_LoVe_take___redArg(x_2, x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_LoVe_take___redArg___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_LoVe_take___redArg(x_1, x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_LoVe_take___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_LoVe_take(x_1, x_2, x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; uint8_t x_7; 
x_6 = lean_unsigned_to_nat(0u);
x_7 = lean_nat_dec_eq(x_1, x_6);
if (x_7 == 1)
{
lean_object* x_8; 
lean_dec(x_5);
lean_dec(x_4);
x_8 = lean_apply_1(x_3, x_2);
return x_8;
}
else
{
lean_object* x_9; lean_object* x_10; 
lean_dec(x_3);
x_9 = lean_unsigned_to_nat(1u);
x_10 = lean_nat_sub(x_1, x_9);
if (lean_obj_tag(x_2) == 0)
{
lean_object* x_11; 
lean_dec(x_5);
x_11 = lean_apply_1(x_4, x_10);
return x_11;
}
else
{
lean_object* x_12; lean_object* x_13; lean_object* x_14; 
lean_dec(x_4);
x_12 = lean_ctor_get(x_2, 0);
lean_inc(x_12);
x_13 = lean_ctor_get(x_2, 1);
lean_inc(x_13);
lean_dec_ref(x_2);
x_14 = lean_apply_3(x_5, x_10, x_12, x_13);
return x_14;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; 
x_8 = l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter___redArg(x_3, x_4, x_5, x_6, x_7);
return x_8;
}
}
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter___redArg(x_1, x_2, x_3, x_4, x_5);
lean_dec(x_1);
return x_6;
}
}
LEAN_EXPORT lean_object* l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; 
x_8 = l___private_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet_0__LoVe_drop_match__1_splitter(x_1, x_2, x_3, x_4, x_5, x_6, x_7);
lean_dec(x_3);
return x_8;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_ctorIdx(lean_object* x_1) {
_start:
{
switch (lean_obj_tag(x_1)) {
case 0:
{
lean_object* x_2; 
x_2 = lean_unsigned_to_nat(0u);
return x_2;
}
case 1:
{
lean_object* x_3; 
x_3 = lean_unsigned_to_nat(1u);
return x_3;
}
default: 
{
lean_object* x_4; 
x_4 = lean_unsigned_to_nat(2u);
return x_4;
}
}
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_ctorIdx___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_LoVe_Term_ctorIdx(x_1);
lean_dec_ref(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_ctorElim___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_object* x_3; lean_object* x_4; 
x_3 = lean_ctor_get(x_1, 0);
lean_inc_ref(x_3);
lean_dec_ref(x_1);
x_4 = lean_apply_1(x_2, x_3);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_ctor_get(x_1, 0);
lean_inc_ref(x_5);
x_6 = lean_ctor_get(x_1, 1);
lean_inc_ref(x_6);
lean_dec_ref(x_1);
x_7 = lean_apply_2(x_2, x_5, x_6);
return x_7;
}
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_ctorElim(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_LoVe_Term_ctorElim___redArg(x_3, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_ctorElim___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_LoVe_Term_ctorElim(x_1, x_2, x_3, x_4, x_5);
lean_dec(x_2);
return x_6;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_var_elim___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_LoVe_Term_ctorElim___redArg(x_1, x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_var_elim(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_LoVe_Term_ctorElim___redArg(x_2, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_lam_elim___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_LoVe_Term_ctorElim___redArg(x_1, x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_lam_elim(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_LoVe_Term_ctorElim___redArg(x_2, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_app_elim___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_LoVe_Term_ctorElim___redArg(x_1, x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_app_elim(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_LoVe_Term_ctorElim___redArg(x_2, x_4);
return x_5;
}
}
static lean_object* _init_l_LoVe_Term_repr___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked("(λ", 3, 2);
return x_1;
}
}
static lean_object* _init_l_LoVe_Term_repr___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked(". ", 2, 2);
return x_1;
}
}
static lean_object* _init_l_LoVe_Term_repr___closed__2() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked(")", 1, 1);
return x_1;
}
}
static lean_object* _init_l_LoVe_Term_repr___closed__3() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked("(", 1, 1);
return x_1;
}
}
static lean_object* _init_l_LoVe_Term_repr___closed__4() {
_start:
{
lean_object* x_1; 
x_1 = lean_mk_string_unchecked(" ", 1, 1);
return x_1;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_repr(lean_object* x_1) {
_start:
{
switch (lean_obj_tag(x_1)) {
case 0:
{
lean_object* x_2; 
x_2 = lean_ctor_get(x_1, 0);
lean_inc_ref(x_2);
return x_2;
}
case 1:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_ctor_get(x_1, 1);
x_5 = l_LoVe_Term_repr___closed__0;
x_6 = lean_string_append(x_5, x_3);
x_7 = l_LoVe_Term_repr___closed__1;
x_8 = lean_string_append(x_6, x_7);
x_9 = l_LoVe_Term_repr(x_4);
x_10 = lean_string_append(x_8, x_9);
lean_dec_ref(x_9);
x_11 = l_LoVe_Term_repr___closed__2;
x_12 = lean_string_append(x_10, x_11);
return x_12;
}
default: 
{
lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; lean_object* x_20; lean_object* x_21; lean_object* x_22; lean_object* x_23; 
x_13 = lean_ctor_get(x_1, 0);
x_14 = lean_ctor_get(x_1, 1);
x_15 = l_LoVe_Term_repr___closed__3;
x_16 = l_LoVe_Term_repr(x_13);
x_17 = lean_string_append(x_15, x_16);
lean_dec_ref(x_16);
x_18 = l_LoVe_Term_repr___closed__4;
x_19 = lean_string_append(x_17, x_18);
x_20 = l_LoVe_Term_repr(x_14);
x_21 = lean_string_append(x_19, x_20);
lean_dec_ref(x_20);
x_22 = l_LoVe_Term_repr___closed__2;
x_23 = lean_string_append(x_21, x_22);
return x_23;
}
}
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_repr___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_LoVe_Term_repr(x_1);
lean_dec_ref(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_Repr___lam__0(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; 
x_3 = l_LoVe_Term_repr(x_1);
x_4 = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(x_4, 0, x_3);
return x_4;
}
}
static lean_object* _init_l_LoVe_Term_Repr() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_LoVe_Term_Repr___lam__0___boxed), 2, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_LoVe_Term_Repr___lam__0___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_LoVe_Term_Repr___lam__0(x_1, x_2);
lean_dec(x_2);
lean_dec_ref(x_1);
return x_3;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_LoVe_LoVe04__ForwardProofs__Demo(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LoVe_LoVe05__FunctionalProgramming__ExerciseSheet(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LoVe_LoVe04__ForwardProofs__Demo(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_LoVe_Term_repr___closed__0 = _init_l_LoVe_Term_repr___closed__0();
lean_mark_persistent(l_LoVe_Term_repr___closed__0);
l_LoVe_Term_repr___closed__1 = _init_l_LoVe_Term_repr___closed__1();
lean_mark_persistent(l_LoVe_Term_repr___closed__1);
l_LoVe_Term_repr___closed__2 = _init_l_LoVe_Term_repr___closed__2();
lean_mark_persistent(l_LoVe_Term_repr___closed__2);
l_LoVe_Term_repr___closed__3 = _init_l_LoVe_Term_repr___closed__3();
lean_mark_persistent(l_LoVe_Term_repr___closed__3);
l_LoVe_Term_repr___closed__4 = _init_l_LoVe_Term_repr___closed__4();
lean_mark_persistent(l_LoVe_Term_repr___closed__4);
l_LoVe_Term_Repr = _init_l_LoVe_Term_Repr();
lean_mark_persistent(l_LoVe_Term_Repr);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
