import ImportedProofs.Discv5SendMessage.RISCV64StampRun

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


structure AtHeader (c : Context p l i code) (initial s : Machine) : Prop where
  arrived : Arrived c initial s
  cur : s.regs.get? .PC = some (sitePC c.base 80)
  live : Live s l
  args : Routed s l i
  ready : ∃ m, Prepared l i (ramView p initial) m ∧ DataSame l m (ramView p s)

variable {c : Context p l i code} {initial : Machine}

theorem session_segment (o : Origin c initial) (draw : DrawGrants c initial)
    (g : SessionGrants c initial) (atSlot : Located c initial s) (hit : selected i = some j) :
    ∃ t es, Chain (Step c) (sessionBlocks l.isa) s es t ∧
      Recorded c initial (sessionLabels c.base l j) es ∧ AtHeader c initial t := by
  obtain ⟨u,_,early,record,arrived,back,ptr,wrote,frame,bytes,gen⟩ := count_segment o g atSlot hit
  obtain ⟨run,call⟩ := prepare_suffix (arrived.region o) back.pc (o.align .random) back.live code
  obtain ⟨v,_,_,suffix,obs,found,ret,tail⟩ := draw_segment (n := 4) o draw arrived gen run rfl call
    (sendSuffix_platform _ _ _ _) (sendSuffix_ambient _ _ _ _)
  have prepared := session_prepared o.v hit o.input atSlot.front wrote frame bytes tail
  obtain ⟨last,cur,live,args,same,keep⟩ := join_hit o.v code hit ret.live
    (ret.slot.trans ptr) (found.region o) ret.pc
  have step := o.body (n := 5) last rfl
  have path := early.append (suffix.append (Chain.single step))
  have endState := found.resident.advance (matched_platform _ _ _ _) keep (fun _ => matched_ambient _ _ _ _)
  rw [o.a]
  exact ⟨_,_,path,record.append (.cons (.body rfl)
    (.cons obs (.cons (.body rfl) .nil))),
    ⟨found.reach.extend (Chain.single step),endState⟩,cur,live,args,_,prepared,same⟩

end Discv5.SendMessage.RISCV64
