import Equal.Discv5RequestMessageRISCV64
import Equal.Discv5SendMessageRISCV64
import ImportedProofs.Discv5Reply.RISCV64Read
import ImportedProofs.Discv5RequestDispatch.Read

noncomputable section

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}

theorem fixed_message {xs} (en : RequestMessage.RISCV64.Entry p s base) (run : RequestMessage.RISCV64.Completed base s t xs) :
    fixedRegs t = fixedRegs s := by
  have kept := (RISCV64.discv5_request_message.equal.abi p s base t xs en run).2.2.2
  exact Prod.ext (kept.registers .x3 (by decide)) (kept.registers .x4 (by decide))

theorem pair_eq (p : Placement) (s : Machine) (q : Word) :
    mappedBytes (view p s) q 2 = pairAt (ramView p s) q := by
  rfl

theorem read_table (addr : RequestMessage.RISCV64.request s = q) :
    RequestMessage.RISCV64.distances p s = tableAt (ramView p s) q := by
  unfold RequestMessage.RISCV64.distances RequestMessage.RISCV64.distanceCount tableAt
  rw [addr]
  apply congrArg₂ List.map _ rfl
  funext j
  unfold RequestMessage.RISCV64.distanceWord RequestMessage.RISCV64.distanceAddress; rw [addr]
  exact pair_eq p s _

theorem output {xs} (en : RequestMessage.RISCV64.Entry p s base) (run : RequestMessage.RISCV64.Completed base s t xs)
    (work : RequestMessage.RISCV64.scratch s = l.scratch.base) (addr : RequestMessage.RISCV64.request s = q)
    (src : Reply.Before (ramView p s) l i)
    (ok : (readSlot (ramView p s) l q).Valid) (v : l.Valid i) (off : l.messageOffset = 24)
    (frame : Reply.Stable l (ramView p s) (ramView p t)) :
    SendMessage.Inputs (ramView p t) l ((readSlot (ramView p s) l q).packet i) ∧
    (ramView p t).read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes ∧
    (ramView p t).read64 (l.actions.base+8) = 24 := by
  obtain ⟨bytes,enc,read⟩ := RISCV64.discv5_request_message.equal.reference p s base t xs en run
  unfold RequestMessage.RISCV64.destination at read
  rw [work,Reply.RISCV64.bytes_view] at read
  apply Wire.ready _ ok v off src frame (bytes := bytes) _ read
  unfold RequestMessage.RISCV64.resultBytes RequestMessage.RISCV64.requestIdValue RequestMessage.RISCV64.requestType RequestMessage.RISCV64.sequence RequestMessage.RISCV64.context at enc
  have ctx : (ramView p s).read64 (l.scratch.base+8#64) = l.state := src.state
  rw [read_table (p := p) addr,work,addr,← view_word,← view_word,← view_word,ctx] at enc
  exact enc

end Discv5.RequestDispatch.RISCV64
