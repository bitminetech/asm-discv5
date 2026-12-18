import ImportedProofs.Discv5OnMessagePacket.X86_64Search
import ImportedProofs.Discv5OnMessagePacket.X86_64Launch
import ImportedProofs.Discv5OnMessagePacket.Table

namespace Discv5.OnMessagePacket.X86_64
open Discv5.SendMessage (Layout Lookup CodeSeparate)
open Discv5.SendMessage.X86_64 (packet_find_entry find_shape invoke_find FindArgs FindHost)
open Discv5.SessionFind.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)


set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {s : Cpu} {code : Address → Prop}

theorem search_args {slot : Address} (reply : l.origin = .reply)
    (args : Arguments l.scratch.base slot s .session) : FindArgs s l := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true] at args
  unfold FindArgs
  rw [Layout.target,Layout.endpoint,reply]
  exact args

theorem search_completed {g} (v : l.Valid d) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (running : s.ms = none) (ptr : s.regs.rsp = l.sp - 64#64)
    {slot : Address} (table : PeerTable i d) (reply : l.origin = .reply)
    (args : Arguments l.scratch.base slot s .session) (data : Lookup (byteView s.mem) l d)
    (df : s.flags.df = false) (host : FindHost l code g s) :
    SessionFind.X86_64.Entry g s ∧
    ∃ t trace, SessionFind.X86_64.Completed s t trace ∧ trace.length ≤ 155414 ∧
      t.regs.rax = located l i ∧ (ABI s t) ∧
      (∀ e ∈ trace, SessionFind.X86_64.Granted g s e) ∧
      (∀ addr, ¬(SessionFind.X86_64.stack s).Contains addr →
        t.mem.read addr = s.mem.read addr) := by
  have inputs := search_args reply args
  have entry := packet_find_entry v sep a running ptr inputs data df host
  obtain ⟨work,idReg,ep,_⟩ := find_shape v data inputs
  refine ⟨entry,?_⟩
  rw [table.located_eq]
  exact invoke_find data work idReg ep entry

end Discv5.OnMessagePacket.X86_64
