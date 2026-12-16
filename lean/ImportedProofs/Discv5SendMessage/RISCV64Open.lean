import ImportedProofs.Discv5SendMessage.RISCV64Call
import ImportedProofs.Discv5SendMessage.Opening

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

open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite)

structure Live (s : Machine) (l : Layout) : Prop where
  work : s.regs.get? .x26 = some l.scratch.base
  peer : s.regs.get? .x9 = some l.target.base
  endpoint : s.regs.get? .x18 = some l.endpoint.base
  state : s.regs.get? .x21 = some l.state
  head : s.regs.get? .x20 = some l.header.base
  sp : s.regs.get? .x2 = some l.childSP

theorem save_data {base : Address} (entry : SaveEntry p s base)
    (v : l.Valid i) (a : l.isa = .riscv64) (sp : l.sp = stackPointer s)
    (code : Address → Prop) (distinct : ∀ u b, (scope l code).protected u → (stack s).Contains b →
      p.physical u = p.physical b → u = b)
    (input : Inputs (ramView p s) l i) :
    DataSame l (ramView p s) (ramView p (pushState p s base 13)) ∧
    mappedBytes (view p (pushState p s base 13)) (l.scratch.base+8) 8 = l.state := by
  have frame : Changes (scope l code).protected (ramView p s) (ramView p (pushState p s base 13)) (localArea l).Contains := by
    unfold localArea Layout.own
    rw [a,sp]
    intro q h away
    have before := (prologue_frame entry 13 (by decide)).outside (p.physical q) (by
      rintro ⟨b,inside,same⟩
      exact away ((distinct q b h inside same).symm ▸ inside))
    exact congrArg (fun x => Option.getD x 0) before
  have data := after_saves v input frame
  rw [← view_word]; exact data

end Discv5.SendMessage.RISCV64
