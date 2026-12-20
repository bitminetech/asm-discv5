import ImportedProofs.Secp256k1Sign.RecordChangeEventFrame
import ImportedProofs.Secp256k1Sign.RecordChangeSaveX86_64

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

theorem Saved.registers (a : SaveGrant g s) (h : Saved s t tr) :
    t.ms = none ∧ t.flags.df = false ∧ t.regs.r15 = s.regs.rdi ∧
    t.regs.rbx = s.regs.rsi ∧ t.regs.rbp = rootPtr s ∧ t.regs.r12 = tmpPtr s := by
  have init := open_frame s a.live
  have header : (pushedMemory s 6).readSize .q (s.regs.rdi + 8) = rootPtr s := by
    rw [rootPtr,byteView_read64,byteView_read64,← frame_saved_memory .entry]
    apply read64_eq_of_cells
    intro j
    have keep := frame_saved_outside .entry s _ (a.offHeader j)
    simp only [byteView,Arm64.Memory.ofFn,keep]
  have regs := h.2.2.2.1
  have df := (congrArg (fun q : Cpu => q.flags.df) regs).trans (at_save a).forward
  have live := (congrArg Cpu.ms regs).trans (at_save a).live
  rw [saveCall,call_effect .save s.rip _ init.live init.pc a.target] at regs
  refine ⟨live,df,(congrArg (fun q : Cpu => q.regs.r15) regs).trans init.scratch,
    (congrArg (fun q : Cpu => q.regs.rbx) regs).trans init.event,
    (congrArg (fun q : Cpu => q.regs.rbp) regs).trans (init.state.trans ?_),
    (congrArg (fun q : Cpu => q.regs.r12) regs).trans init.temporary⟩
  rw [init.memory];exact header

theorem Saved.event (a : SaveGrant g s) (h : Saved s t tr)
    (input : EventData s.mem.read (s.mem.readSize .q) s.regs.rsi req)
    (off : ∀ i < req.extent, let p := s.regs.rsi + BitVec.ofNat 64 i
      48 ≤ (p - savedBase s).toNat ∧ 8 ≤ (p - (s.regs.rsp - 64)).toNat)
    (apart : ∀ i < req.extent, ∀ j < 1544,
      s.regs.rsi + BitVec.ofNat 64 i ≠ tmpPtr s + BitVec.ofNat 64 j) :
    EventData t.mem.read (t.mem.readSize .q) t.regs.rbx req := by
  rw [(h.registers a).2.2.2.1]
  have word (m : Mem) : m.readSize .q = (byteView m).read64 := by
    funext p
    rw [byteView_read64]
  rw [word] at input ⊢
  apply EventData.move (m := byteView s.mem) (n := byteView t.mem) input
  have transfer := h.1.2.2
  rw [(at_save a).dst,(at_save a).memory] at transfer
  intro i hi
  apply (transfer.frame _ (apart i hi)).trans
  rw [pushed,store64_outside _ _ _ _ (off i hi).2,← frame_saved_memory .entry]
  exact frame_saved_outside .entry s _ (off i hi).1

end Discv5.RecordChange.X86_64
