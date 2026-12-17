import ImportedProofs.Discv5OnFindNode.ARM64ChildArgs
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
variable {z : Item}

structure ParseCarry (s t : State) : Prop where
  ix : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  limitReg : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  baseReg : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  nDist : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)

theorem item_entry (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.pc 30) s)
    (data : Supplied l i d s.mem)
    (child : OnFindNode.Child i.query j z)
    (addr : s.readReg64 (.gpr 1) = location l i.query j)
    (guard : Guard initial s)
    (host : ItemUInt.ARM64.FindMapping (item_uintCall initial.pc s) code) :
    Replay initial.pc (continuation initial) s (item_uintEvents initial.pc) (item_uintCall initial.pc s) ∧
    ItemUInt.ARM64.Entry (item_uintCall initial.pc s) := by
  exact ⟨(item_uint_call o.entry (h.cursor o guard)),
    (item_args o h data child addr).enter o host⟩

theorem item_post {xs} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.pc 30) s)
    (data : Supplied l i d s.mem)
    (child : OnFindNode.Child i.query j z)
    (addr : s.readReg64 (.gpr 1) = location l i.query j)
    (entry : ItemUInt.ARM64.Entry (item_uintCall initial.pc s))
    (run : ItemUInt.ARM64.Completed (item_uintCall initial.pc s) t xs) :
    Pinned l code initial (sitePC initial.pc 32) t ∧ Setup l code s.mem t.mem ∧
    ParseCarry s t ∧
    t.readReg64 (.gpr 1) = (if (scalar z).isSome then 1#64 else 0#64) ∧
    (∀ v, scalar z = some v → t.readReg64 (.gpr 0) = v) := by
  have abi := item_abi links.item entry run
  obtain ⟨pins,setup⟩ := (item_handoff h).leaf abi
  have saved := abi.1.saved
  refine ⟨pins,setup,?_,(item_args o h data child addr).status links.item entry run⟩
  exact ⟨(saved 20 (by decide) (by decide)),
    (saved 21 (by decide) (by decide)),
    (saved 27 (by decide) (by decide)),
    (saved 22 (by decide) (by decide))⟩

structure ScanCarry (s t : State) : Prop where
  nDist : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  outCount : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  baseReg : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  peer : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  remaining : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)
  value : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)

theorem log_entry (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.pc 79) s)
    (data : Supplied l i d s.mem)
    (fit : j < 442) (activeSlot : active i j)
    (localId : s.readReg64 (.gpr 0) = l.state+72#64)
    (peer : s.readReg64 (.gpr 25) = memberAt l j)
    (guard : Guard initial s)
    (host : LogDistance.ARM64.FindMapping (log_distanceCall initial.pc s) code) :
    Replay initial.pc (continuation initial) s (log_distanceEvents initial.pc) (log_distanceCall initial.pc s) ∧
    LogDistance.ARM64.Entry (log_distanceCall initial.pc s) := by
  exact ⟨(log_distance_call o.entry (h.cursor o guard)),
    (log_args o h data fit activeSlot localId peer).enter o host⟩

theorem log_post {xs} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.pc 79) s)
    (data : Supplied l i d s.mem)
    (fit : j < 442) (activeSlot : active i j)
    (localId : s.readReg64 (.gpr 0) = l.state+72#64)
    (peer : s.readReg64 (.gpr 25) = memberAt l j)
    (entry : LogDistance.ARM64.Entry (log_distanceCall initial.pc s))
    (run : LogDistance.ARM64.Completed (log_distanceCall initial.pc s) t xs) :
    Pinned l code initial (sitePC initial.pc 81) t ∧ Setup l code s.mem t.mem ∧
    ScanCarry s t ∧
    t.readReg64 (.gpr 0) = BitVec.ofNat 64 (distance i j) := by
  have abi := distance_abi links.distance entry run
  obtain ⟨pins,setup⟩ := (peer_handoff h).leaf abi
  have saved := abi.1.saved
  refine ⟨pins,setup,?_,(log_args o h data fit activeSlot localId peer).returned links.distance entry run⟩
  exact ⟨(saved 22 (by decide) (by decide)),
    (saved 23 (by decide) (by decide)),
    (saved 27 (by decide) (by decide)),
    (saved 25 (by decide) (by decide)),
    (saved 26 (by decide) (by decide)),
    (saved 24 (by decide) (by decide))⟩

end Discv5.OnFindNode.ARM64
