import ImportedProofs.Secp256k1Sign.InitDecisionRISCV64
import ImportedProofs.Secp256k1Sign.InitCommit

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Same StateBytes window)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (Projected projection)

set_option maxRecDepth 32000
set_option maxHeartbeats 2500000
attribute [local irreducible] reference

variable {l : LinkLayout} {f : Frame} {s t : CPU} {c : Config} {before : StateBytes}
    {layout : TranslatedMemory} {m n : RegisterMachine} {base : Addr}

structure Clearing (f : Frame) (t : CPU) (c : Config) : Prop where
  sitePC : At f t (site .clear)
  dst : t.reg 10 = f.output + 2096
  len : t.reg 11 = 243296
  data : Built c 0 (window t.mem.read8 f.output)

def Visible (layout : TranslatedMemory) (p : Addr) (len : Nat) :=
  ∀ i < len, layout.observed (p + BitVec.ofNat 64 i)

theorem incoming_dst {e : Edge} (view : VirtualState layout m (invoke l f e s)) :
    (m.regs.get? .x10).getD 0 = s.reg 10 := by
  have reg := view.regs.gprs 10
  change (m.regs.get? .x10).map id = _ at reg
  rw [Option.map_id,id_eq] at reg
  simp (config := {decide := true}) [reg,invoke,entryState,CPU.put,CPU.reg]

theorem incoming_src {e : Edge} (view : VirtualState layout m (invoke l f e s)) :
    (m.regs.get? .x11).getD 0 = s.reg 11 := by
  have reg := view.regs.gprs 11
  change (m.regs.get? .x11).map id = _ at reg
  rw [Option.map_id,id_eq] at reg
  simp (config := {decide := true}) [reg,invoke,entryState,CPU.put,CPU.reg]

theorem incoming_memory {e : Edge}
    (view : VirtualState layout m (invoke l f e s)) : layout.Agrees m s.mem := by
  have ram := view.ram
  simp (config := {decide := true}) only [invoke,entryState,CPU.put] at ram
  exact ram

theorem copy_data {p : Copy.RISCV64.Placement} (start : layout.Agrees m s.mem)
    (finish : VirtualState layout n t) (mapping : p.physical = layout.backing)
    (src : Visible layout f.stage 2096) (dst : Visible layout f.output 2096)
    (data : Built c 0 (window s.mem.read8 f.stage))
    (moved : Transfer 2096 p.physical (Copy.RISCV64.virtualMemory p m)
      (Copy.RISCV64.virtualMemory p n) f.output f.stage) :
    Built c 0 (window t.mem.read8 f.output) := by
  refine Transfer.commit data ?_ moved ?_
  · intro i hi
    unfold window Copy.RISCV64.virtualMemory
    rw [mapping]
    exact start _ (src i hi)
  · intro i hi
    unfold window Copy.RISCV64.virtualMemory
    rw [mapping]
    exact (finish.ram _ (dst i hi)).symm

theorem zero_data {p : StoreBE.RISCV64.Placement} (start : layout.Agrees m s.mem)
    (finish : VirtualState layout n t) (mapping : p.physical = layout.backing)
    (dst : Visible layout f.output stateSize) (apart : ApartTail p.physical f.output)
    (data : Built c 0 (window s.mem.read8 f.output))
    (clear : Cleared 243296 p.physical (StoreBE.RISCV64.virtualMemory p m)
      (StoreBE.RISCV64.virtualMemory p n) (f.output + 2096)) :
    Effect c 0 before (window t.mem.read8 f.output) := by
  refine Cleared.complete data ?_ clear apart ?_
  · intro i hi
    unfold window StoreBE.RISCV64.virtualMemory
    rw [mapping]
    exact start _ (dst i (Nat.lt_trans hi (by decide)))
  · intro i hi
    unfold window StoreBE.RISCV64.virtualMemory
    rw [mapping]
    exact (finish.ram _ (dst i hi)).symm

theorem Committing.copy {p : Copy.RISCV64.Placement} {tr} (h : Committing f s c)
    (view : VirtualState layout m (invoke l f .publish s))
    (mapping : p.physical = layout.backing)
    (src : Visible layout f.stage 2096) (dst : Visible layout f.output 2096)
    (entry : Copy.RISCV64.Entry p base m)
    (done : Copied 2096 p base m n tr) :
    Projected layout p.ordinary m n (invoke l f .publish s) ∧
    Clearing f (evalArgs clearArgs (projection layout n (invoke l f .publish s))) c := by
  obtain ⟨proj,pos,last⟩ := done.after h.sitePC view entry
  rw [h.dst,h.len] at last
  obtain ⟨atClear,mem,front,len⟩ := At.clear_call pos last
  refine ⟨proj,⟨atClear,front,len,?_⟩⟩
  rw [mem]
  have moved := done.2.2
  rw [Copy.RISCV64.pointer,Copy.RISCV64.sourcePointer,incoming_dst view,incoming_src view,h.dst,h.src] at moved
  exact copy_data (p := p) (f := f) (s := s) (incoming_memory view) proj.mapped mapping src dst h.data moved

theorem Clearing.zero {p : StoreBE.RISCV64.Placement} {ordinary} {tr} (h : Clearing f s c)
    (view : VirtualState layout m (invoke l f .clear s))
    (mapping : p.physical = layout.backing)
    (dst : Visible layout f.output stateSize) (apart : ApartTail p.physical f.output)
    (entry : Zero.RISCV64.Entry p ordinary base m)
    (done : Zeroed 243296 p base m n tr) :
    Projected layout ordinary m n (invoke l f .clear s) ∧
    Settled f (ok.step (projection layout n (invoke l f .clear s))) c before 0 := by
  obtain ⟨proj,pos⟩ := done.after h.sitePC view entry
  obtain ⟨close,mem⟩ := successful pos
  refine ⟨proj,⟨close,?_⟩⟩
  rw [mem]
  have clear := done.2.2
  rw [StoreBE.RISCV64.pointer,incoming_dst view,h.dst] at clear
  exact zero_data (p := p) (f := f) (s := s) (incoming_memory view) proj.mapped mapping dst apart h.data clear

end Discv5.Init.RISCV64
