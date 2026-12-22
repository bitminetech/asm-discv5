import ImportedProofs.Secp256k1Sign.WhoIdleARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordChange.ARM64 (StackSaved)

set_option maxRecDepth 50000
set_option maxHeartbeats 2200000


structure Opening (l : LinkLayout) (s : State) (i : Input) : Prop where
  start : Launch l s i
  valid : i.layout.Valid i.send
  input : i.Valid
  outside : ∀ q, held i q ∨ i.layout.actions.Contains q →
      96 ≤ (q - (s.sp - 96)).toNat ∧
      ¬(RequestFind.ARM64.stack (toLookup l s)).Contains q
  initial : ∀ q, held i q ∨ i.layout.actions.Contains q → s.mem.read8 q = i.mem.read8 q

structure Arrived (l : LinkLayout) (s : State) (i : Input)
    (t : State) (xs : List RequestFind.ARM64.Access) : Prop where
  run : Lookup.Ran () (target l s.pc .findRequest) (s.sp - 96) (s.pc + 40)
      i (toLookup l s) t xs
  check : Decision s.pc i t (dispatch l i t)
  gate : Gate s i (dispatch l i t)
  kept : ∀ q, held i q ∨ i.layout.actions.Contains q →
    (dispatch l i t).mem.read8 q = i.mem.read8 q

variable {l : LinkLayout} {s u t z : State} {i k : Input} {xs : List RequestFind.ARM64.Access}

theorem Opening.arrive (h : Opening l s i)
    (run : Lookup.Ran () (target l s.pc .findRequest) (s.sp - 96) (s.pc + 40)
      i (toLookup l s) t xs)
    (check : Decision s.pc i t (dispatch l i t)) :
    Arrived l s i t xs := by
  exact ⟨run,check,h.start.gate run check,h.start.preserve run check h.outside h.initial⟩

theorem Opening.pair (left : Opening l s i) (right : Opening l u k)
    (pc : s.pc = u.pc) (stack : s.sp = u.sp) (pub : SearchPublic i k) :
    ∃ t z xs, Arrived l s i t xs ∧ Arrived l u k z xs ∧
      xs.length ≤ 3192 ∧ (dispatch l i t).pc = (dispatch l k z).pc := by
  obtain ⟨t,z,xs,one,two,c,d,same⟩ :=
    left.start.pair right.start pc stack pub left.valid.state.1
  exact ⟨t,z,xs,left.arrive one c,right.arrive two d,one.bound,same⟩

end Discv5.OnWhoareyou.ARM64
