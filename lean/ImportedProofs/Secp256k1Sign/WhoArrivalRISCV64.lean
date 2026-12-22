import ImportedProofs.Secp256k1Sign.WhoIdleRISCV64
import ImportedProofs.Secp256k1Sign.WhoFindViewRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RequestFind.RISCV64 (OwnedPhysical)

set_option maxRecDepth 48000
set_option maxHeartbeats 3600000

open RecordChange.RISCV64 (Projected projection)

structure Opening (a : TranslatedMemory) (p : Placement) (l : LinkLayout) (s : CPU) (m : RegisterMachine) (i : Input) : Prop where
  start : Launch a p l s m i
  valid : i.layout.Valid i.send
  input : i.Valid
  outside : ∀ q, held i q ∨ i.layout.actions.Contains q →
      RecordChange.RISCV64.Outside s q ∧ a.observed q ∧ ¬OwnedPhysical p m (a.backing q)
  initial : ∀ q, held i q ∨ i.layout.actions.Contains q → s.mem.read8 q = i.mem.read8 q
  ptr : (toLookup l s).mem.read64 (i.layout.scratch.base + 8) = i.layout.state
  mapped : ∀ j, find i = some j → a.observed (pointer i + 124) ∧
    a.backing (pointer i + 124) = p.physical (pointer i + 124)
  saved : ∀ q, ((∃ b < 104, q = frameSP s + BitVec.ofNat 64 b) ∨
    (∃ b < 8, q = i.layout.scratch.base + 8 + BitVec.ofNat 64 b)) →
    a.observed q ∧ ¬OwnedPhysical p m (a.backing q)

structure Arrived (a : TranslatedMemory) (p : Placement) (l : LinkLayout) (s : CPU) (m : RegisterMachine) (i : Input)
    (n : RegisterMachine) (xs : List RequestFind.RISCV64.Access) : Prop where
  run : Lookup.Ran p (target l s.pc .findRequest) (frameSP s) (s.pc + 38) i m n xs
  projected : Projected a p.ordinary m n (toLookup l s)
  check : Decision s.pc i (projection a n (toLookup l s)) (dispatch i (projection a n (toLookup l s)))
  gate : Gate s i (dispatch i (projection a n (toLookup l s)))
  kept : ∀ q, held i q ∨ i.layout.actions.Contains q →
    (dispatch i (projection a n (toLookup l s))).mem.read8 q = i.mem.read8 q

variable {a b : TranslatedMemory} {p q : Placement} {m n o z : RegisterMachine}
    {l : LinkLayout} {s u : CPU} {i k : Input} {xs : List RequestFind.RISCV64.Access}

theorem Opening.arrive (h : Opening a p l s m i)
    (run : Lookup.Ran p (target l s.pc .findRequest) (frameSP s) (s.pc + 38) i m n xs) :
    Arrived a p l s m i n xs := by
  have frame := h.start.lookup_projection run
  have check := run.decide_request _ frame.mapped h.mapped h.valid.state.1
  exact ⟨run,frame,check,h.start.gate run frame.mapped check h.ptr h.saved,
    h.start.preserve run frame.mapped check h.outside h.initial⟩

theorem Opening.pair (left : Opening a p l s m i) (right : Opening b q l u o k)
    (pc : s.pc = u.pc) (stack : frameSP s = frameSP u) (pub : SearchPublic i k) :
    ∃ n z xs, Arrived a p l s m i n xs ∧ Arrived b q l u o k z xs ∧
      xs.length ≤ 3941 ∧ (dispatch i (projection a n (toLookup l s))).pc = (dispatch k (projection b z (toLookup l u))).pc := by
  obtain ⟨n,z,xs,one,two⟩ :=
    left.start.pair right.start pc stack pub
  have x := left.arrive one
  have y := right.arrive two
  exact ⟨n,z,xs,x,y,one.bound,x.check.same_pc y.check pc pub⟩

end Discv5.OnWhoareyou.RISCV64
