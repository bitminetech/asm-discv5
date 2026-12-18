import ImportedProofs.Discv5OnMessagePacket.RISCV64Search
import ImportedProofs.Discv5OnMessagePacket.RISCV64Launch
import ImportedProofs.Discv5OnMessagePacket.Table

namespace Discv5.OnMessagePacket.RISCV64
open Discv5.SendMessage (Layout Lookup CodeSeparate)
open Discv5.SendMessage.RISCV64 (packet_find_entry find_shape invoke_find FindArgs FindHost)
open Discv5.SessionFind.RISCV64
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
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {p : Placement} {s : Machine} {code : Address → Prop}

theorem search_args {slot : Address} (reply : l.origin = .reply)
    (args : Arguments l.scratch.base slot s .session) : FindArgs s l := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true] at args
  unfold FindArgs
  rw [Layout.target,Layout.endpoint,reply]
  exact args

theorem search_completed (v : l.Valid d) (sep : CodeSeparate l code) (a : l.isa = .riscv64)
    {base resume : Address} (pc : s.regs.get? .PC = some base)
    (sp : s.regs.get? .x2 = some l.childSP) (ra : s.regs.get? .x1 = some resume)
    {slot : Address} (table : PeerTable i d) (reply : l.origin = .reply)
    (args : Arguments l.scratch.base slot s .session) (data : Lookup (ramView p s) l d)
    (host : FindHost l code p base s) :
    SessionFind.RISCV64.Entry p s base ∧
    ∃ t trace, SessionFind.RISCV64.Completed base s t trace ∧ trace.length ≤ 153382 ∧
      t.regs.get? .x10 = some (located l i) ∧ (ABI s t) ∧
      (∀ e ∈ trace, SessionFind.RISCV64.Granted p s base e) ∧
      (∀ addr, ¬OwnedPhysical p s addr →
        t.mem[addr.toNat]? = s.mem[addr.toNat]?) := by
  have inputs := search_args reply args
  have entry := packet_find_entry v sep a pc sp ra inputs data host
  obtain ⟨work,idReg,ep,_⟩ := find_shape v data inputs
  refine ⟨entry,?_⟩
  rw [table.located_eq]
  exact invoke_find data work idReg ep entry

end Discv5.OnMessagePacket.RISCV64
