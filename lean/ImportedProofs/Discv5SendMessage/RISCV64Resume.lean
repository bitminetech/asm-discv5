import ImportedProofs.Discv5SendMessage.RISCV64DrawSites

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open Discv5.Random.RISCV64
open Crypto.RISCV64 (CPU)
open Discv5.Reseed.RISCV64 (NativeABI)
variable {d : DrawSite} {base : Address} {next : SiteIndex} {child t : Machine} {start : Word}

structure Resumed (l : Layout) (s t : Machine) (base : Address) (next : SiteIndex) : Prop where
  pc : t.regs.get? .PC = some (sitePC base next)
  live : Live t l
  slot : t.regs.get? .x19 = s.regs.get? .x19
  probe : t.regs.get? .x22 = s.regs.get? .x22

private theorem translated_args {cpu : CPU} {copy linked}
    (platform : DrawPlatform p copy l code linked cpu child)
    (call : DrawCall p s child l d base next code) :
    cpu.reg 10 = l.state ∧ cpu.reg 2 = l.childSP ∧ cpu.reg 11 = (d.region l).base ∧
      (cpu.reg 12).toNat = d.size ∧ cpu.pc = childPC base .random ∧ cpu.reg 1 = sitePC base next := by
  have h10 : child.regs.get? .x10 = some (cpu.reg 10) := by
    simpa only [Option.map_id] using (show (child.regs.get? .x10).map id = _ from platform.view.regs.gprs 10)
  have h2 : child.regs.get? .x2 = some (cpu.reg 2) := by
    simpa only [Option.map_id] using (show (child.regs.get? .x2).map id = _ from platform.view.regs.gprs 2)
  have h11 : child.regs.get? .x11 = some (cpu.reg 11) := by
    simpa only [Option.map_id] using (show (child.regs.get? .x11).map id = _ from platform.view.regs.gprs 11)
  have h12 : child.regs.get? .x12 = some (cpu.reg 12) := by
    simpa only [Option.map_id] using (show (child.regs.get? .x12).map id = _ from platform.view.regs.gprs 12)
  have h1 : child.regs.get? .x1 = some (cpu.reg 1) := by
    simpa only [Option.map_id] using (show (child.regs.get? .x1).map id = _ from platform.view.regs.gprs 1)
  refine ⟨Option.some.inj (h10.symm.trans call.arg),Option.some.inj (h2.symm.trans call.sp),
    Option.some.inj (h11.symm.trans call.dest),?_,Option.some.inj (platform.view.regs.pc.symm.trans call.pc),
    Option.some.inj (h1.symm.trans call.link)⟩
  rw [Option.some.inj (h12.symm.trans call.len),BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    ((draw_size d).2.1.trans_lt (by decide))]

private theorem kept_arg {before after : Machine} (abi : NativeABI before after) (r : BitVec 5)
    (idx : Nat) (saved : (r,idx) ∈ Reseed.RISCV64.saveLocations) (nz : r ≠ 0) :
    Crypto.RISCV64.SailPort.readGpr after r = Crypto.RISCV64.SailPort.readGpr before r :=
  abi.2.2 (r,idx) saved nz

theorem resume_draw (call : DrawCall p s child l d base next code)
    (abi : NativeABI child t) : Resumed l s t base next := by
  have r1 : t.regs.get? .PC = child.regs.get? .x1 := by
    simpa only [Option.map_id] using (show (t.regs.get? .PC) = (child.regs.get? .x1).map id from
      abi.1)
  have r2 : t.regs.get? .x2 = child.regs.get? .x2 := by
    simpa only [Option.map_id] using (show (t.regs.get? .x2).map id = (child.regs.get? .x2).map id from
      abi.2.1)
  have r26 : t.regs.get? .x26 = child.regs.get? .x26 := by
    simpa only [Option.map_id] using (show (t.regs.get? .x26).map id = (child.regs.get? .x26).map id from
      kept_arg abi 26 88 (by decide) (by decide))
  have r9 : t.regs.get? .x9 = child.regs.get? .x9 := by
    simpa only [Option.map_id] using (show (t.regs.get? .x9).map id = (child.regs.get? .x9).map id from
      kept_arg abi 9 16 (by decide) (by decide))
  have r18 : t.regs.get? .x18 = child.regs.get? .x18 := by
    simpa only [Option.map_id] using (show (t.regs.get? .x18).map id = (child.regs.get? .x18).map id from
      kept_arg abi 18 24 (by decide) (by decide))
  have r21 : t.regs.get? .x21 = child.regs.get? .x21 := by
    simpa only [Option.map_id] using (show (t.regs.get? .x21).map id = (child.regs.get? .x21).map id from
      kept_arg abi 21 48 (by decide) (by decide))
  have r20 : t.regs.get? .x20 = child.regs.get? .x20 := by
    simpa only [Option.map_id] using (show (t.regs.get? .x20).map id = (child.regs.get? .x20).map id from
      kept_arg abi 20 40 (by decide) (by decide))
  have r19 : t.regs.get? .x19 = child.regs.get? .x19 := by
    simpa only [Option.map_id] using (show (t.regs.get? .x19).map id = (child.regs.get? .x19).map id from
      kept_arg abi 19 32 (by decide) (by decide))
  have r22 : t.regs.get? .x22 = child.regs.get? .x22 := by
    simpa only [Option.map_id] using (show (t.regs.get? .x22).map id = (child.regs.get? .x22).map id from
      kept_arg abi 22 56 (by decide) (by decide))
  exact ⟨r1.trans call.link,⟨r26.trans call.work,r9.trans call.peer,r18.trans call.endpoint,
    r21.trans call.state,r20.trans call.head,r2.trans call.sp⟩,r19.trans call.slot,r22.trans call.probe⟩

theorem execute_draw {cpu : CPU} {copy linked}
    (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .riscv64)
    (generator : Generator (ramView p s) l i start)
    (call : DrawCall p s child l d base next code)
    (target : childPC base .random = wrappedAddress linked)
    (even : (sitePC base next).toNat % 2 = 0)
    (platform : DrawPlatform p copy l code linked cpu child) :
    (Boundary (drawView p l code linked cpu) p.ordinary copy linked cpu child ∧
      (∀ q, drawBacking p linked cpu q → ∃ u, privateArea l u ∧ p.physical u = q)) ∧
    ∃ t events, ExactRun (drawView p l code linked cpu) p.ordinary copy linked cpu child
      (List.replicate (ticks linked cpu) none) events t ∧
      Scheduled (drawView p l code linked cpu) p.ordinary child (List.replicate (ticks linked cpu) none) t ∧
      NativeABI child t ∧ PacketEncode.RISCV64.fixedRegs t = PacketEncode.RISCV64.fixedRegs child ∧
      Resumed l s t base next ∧
      DrawEffect l i code (ramView p s) (ramView p t) d start ∧
      Preserved l code (ramView p s) (ramView p t) := by
  have keep := (call_stack v sep call.memory).1
  have gen := generator_preserved v generator keep.state
  obtain ⟨arg,sp,dst,len,pc,ret⟩ := translated_args platform call
  have entry := draw_entry v a arg sp dst len (pc.trans target) (by rw [ret]; exact even) platform
  obtain ⟨t,events,run,serial,effect,abi,gp,tp⟩ := invoke_draw (code := code) v a gen arg sp dst len entry.1
  have combined := effect.prepend v call.memory
  exact ⟨entry,t,events,run,serial,abi,Prod.ext gp tp,resume_draw call abi,combined,combined.preserves v sep⟩

end Discv5.SendMessage.RISCV64
