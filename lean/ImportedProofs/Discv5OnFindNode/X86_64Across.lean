import ImportedProofs.Discv5OnFindNode.X86_64ChildArgs
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {auth : MsgFinish.X86_64.Authority}
open EthLib.Serialization.Rlp (Item)
variable {z : Item}

structure ParseCarry (s t : Cpu) : Prop where
  ix : t.regs.rbx = s.regs.rbx
  limitReg : t.regs.rbp = s.regs.rbp
  baseReg : t.regs.r14 = s.regs.r14
  nDist : t.regs.r12 = s.regs.r12

theorem item_entry (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 29) s)
    (data : Supplied l i d (byteView s.mem))
    (child : OnFindNode.Child i.query j z)
    (addr : s.regs.rsi = location l i.query j)
    (guard : Guard initial s)
    (host : ItemUInt.X86_64.FindMapping (itemAuthority auth) (item_uintCall initial.rip s) code) :
    Replay initial.rip (continuation initial) s (item_uintEvents initial.rip s.regs.rsp) (item_uintCall initial.rip s) ∧
    ItemUInt.X86_64.Entry (itemAuthority auth) (item_uintCall initial.rip s) := by
  exact ⟨(item_uint_call o.entry (h.cursor o guard) (o.child _)),
    (item_args o h data child addr).enter o host⟩

theorem item_post {xs} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 29) s)
    (data : Supplied l i d (byteView s.mem))
    (child : OnFindNode.Child i.query j z)
    (addr : s.regs.rsi = location l i.query j)
    (entry : ItemUInt.X86_64.Entry (itemAuthority auth) (item_uintCall initial.rip s))
    (run : ItemUInt.X86_64.Completed (item_uintCall initial.rip s) t xs) :
    Pinned l code initial (sitePC initial.rip 31) t ∧ Setup l code (byteView s.mem) (byteView t.mem) ∧
    ParseCarry s t ∧
    t.regs.rdx = (if (scalar z).isSome then 1#64 else 0#64) ∧
    (∀ v, scalar z = some v → t.regs.rax = v) := by
  have abi := item_abi links.item entry run
  obtain ⟨pins,setup⟩ := (item_handoff o h).leaf abi
  have saved := abi.1.saved
  refine ⟨pins,setup,?_,(item_args o h data child addr).status links.item entry run⟩
  exact ⟨saved.1,
    saved.2.1,
    saved.2.2.2.2.1,
    saved.2.2.1⟩

structure ScanCarry (s t : Cpu) : Prop where
  nDist : t.regs.r12 = s.regs.r12
  outCount : t.regs.r13 = s.regs.r13
  baseReg : t.regs.r14 = s.regs.r14
  peer : t.regs.rbx = s.regs.rbx
  remaining : t.regs.rbp = s.regs.rbp

theorem log_entry (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 72) s)
    (data : Supplied l i d (byteView s.mem))
    (fit : j < 442) (activeSlot : active i j)
    (localId : s.regs.rdi = l.state+72#64)
    (peer : s.regs.rbx = memberAt l j)
    (guard : Guard initial s)
    (host : LogDistance.X86_64.FindMapping (logAuthority auth) (log_distanceCall initial.rip s) code) :
    Replay initial.rip (continuation initial) s (log_distanceEvents initial.rip s.regs.rsp) (log_distanceCall initial.rip s) ∧
    LogDistance.X86_64.Entry (logAuthority auth) (log_distanceCall initial.rip s) := by
  exact ⟨(log_distance_call o.entry (h.cursor o guard) (o.child _)),
    (log_args o h data fit activeSlot localId peer).enter o host⟩

theorem log_post {xs} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 72) s)
    (data : Supplied l i d (byteView s.mem))
    (fit : j < 442) (activeSlot : active i j)
    (localId : s.regs.rdi = l.state+72#64)
    (peer : s.regs.rbx = memberAt l j)
    (entry : LogDistance.X86_64.Entry (logAuthority auth) (log_distanceCall initial.rip s))
    (run : LogDistance.X86_64.Completed (log_distanceCall initial.rip s) t xs) :
    Pinned l code initial (sitePC initial.rip 74) t ∧ Setup l code (byteView s.mem) (byteView t.mem) ∧
    ScanCarry s t ∧
    t.regs.rax = BitVec.ofNat 64 (distance i j) := by
  have abi := distance_abi links.distance entry run
  obtain ⟨pins,setup⟩ := (peer_handoff o h).leaf abi
  have saved := abi.1.saved
  refine ⟨pins,setup,?_,(log_args o h data fit activeSlot localId peer).returned links.distance entry run⟩
  exact ⟨saved.2.2.1,
    saved.2.2.2.1,
    saved.2.2.2.2.1,
    saved.1,
    saved.2.1⟩

end Discv5.OnFindNode.X86_64
