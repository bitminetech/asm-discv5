import ImportedProofs.Secp256k1Sign.RecordChangePreserveX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRunsX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute


open Crypto.X86_64 (byteView)

variable {s t : Cpu} {tr : List Observation} {g : Grants} {req : Request}
open Discv5.RecordBuild (StateInput Input stateAt)

variable {x : Input} {sk : Vector UInt8 32}

structure AfterSave (s t : Cpu) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  pc : t.rip = s.rip + 51
  regs : t.ms = none ∧ t.flags.df = false ∧ t.regs.r15 = s.regs.rdi ∧
    t.regs.rbx = s.regs.rsi ∧ t.regs.rbp = rootPtr s ∧ t.regs.r12 = tmpPtr s
  stack : t.regs.rsp = s.regs.rsp - 56
  event : EventData t.mem.read (t.mem.readSize .q) t.regs.rbx req
  data : StateInput (byteView s.mem) t.regs.rbp x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  stable : Same (window t.mem.read t.regs.rbp) (stateAt (byteView s.mem) t.regs.rbp)
  backup : Snapshot (stateAt (byteView s.mem) t.regs.rbp) (window t.mem.read t.regs.r12)

theorem Saved.begin (a : SaveGrant g s) (h : Saved s t tr)
    (input : EventData s.mem.read (s.mem.readSize .q) s.regs.rsi req)
    (off : ∀ i < req.extent, let p := s.regs.rsi + BitVec.ofNat 64 i
      48 ≤ (p - savedBase s).toNat ∧ 8 ≤ (p - (s.regs.rsp - 64)).toNat)
    (apart : ∀ i < req.extent, ∀ j < 1544,
      s.regs.rsi + BitVec.ofNat 64 i ≠ tmpPtr s + BitVec.ofNat 64 j)
    (data : StateInput (byteView s.mem) (rootPtr s) x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore) :
    AfterSave s t x req sk := by
  have regs := h.registers a
  have payload := h.event a input off apart
  have root := regs.2.2.2.2.1
  have tmp := regs.2.2.2.2.2
  refine ⟨h.2.1,regs,h.2.2.1,payload,?_,order,?_,?_⟩
  · rw [root];exact data
  · rw [root]
    exact h.2.2.2.2.2
  · rw [root,tmp]
    exact h.2.2.2.2.1

end Discv5.RecordChange.X86_64
