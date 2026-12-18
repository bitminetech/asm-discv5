import ImportedProofs.Discv5OnMessagePacket.ARM64Search
import ImportedProofs.Discv5OnMessagePacket.ARM64Launch
import ImportedProofs.Discv5OnMessagePacket.Table

namespace Discv5.OnMessagePacket.ARM64
open Discv5.SendMessage (Layout Lookup CodeSeparate)
open Discv5.SendMessage.ARM64 (packet_find_entry find_shape invoke_find FindArgs FindHost)
open Discv5.SessionFind.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)


set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {s : State} {code : Address → Prop}

theorem search_args {slot : Address} (reply : l.origin = .reply)
    (args : Arguments l.scratch.base slot s .session) : FindArgs s l := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true] at args
  unfold FindArgs
  rw [Layout.target,Layout.endpoint,reply]
  exact args

theorem search_completed (v : l.Valid d) (sep : CodeSeparate l code) (a : l.isa = .arm64)
    (running : s.status = .Running) (sp : s.sp = l.childSP)
    {slot : Address} (table : PeerTable i d) (reply : l.origin = .reply)
    (args : Arguments l.scratch.base slot s .session) (data : Lookup s.mem l d)
    (host : FindHost l code s) :
    SessionFind.ARM64.Entry s ∧
    ∃ t trace, SessionFind.ARM64.Completed s t trace ∧ trace.length ≤ 121113 ∧
      t.readReg64 .x0 = located l i ∧ (t.pc = returnPC s ∧ t.sp = s.sp ∧ keptMachine t = keptMachine s ∧
    ∀ r, preservedRegister r = true → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ e ∈ trace, SessionFind.ARM64.Granted s e) ∧
      (∀ addr, ¬(SessionFind.ARM64.stack s).Contains addr →
        t.mem.cells addr = s.mem.cells addr) := by
  have inputs := search_args reply args
  have entry := packet_find_entry v sep a running sp inputs data host
  obtain ⟨work,idReg,ep,_⟩ := find_shape v data inputs
  refine ⟨entry,?_⟩
  rw [table.located_eq]
  exact invoke_find data work idReg ep entry

end Discv5.OnMessagePacket.ARM64
