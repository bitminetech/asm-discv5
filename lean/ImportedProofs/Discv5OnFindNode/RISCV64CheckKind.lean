import ImportedProofs.Discv5OnFindNode.RISCV64Follow
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

theorem wrong_rule (o : Start p base l i d code initial)
    (b : ByteArray) (hit : i.query.children[1]? = some (.bytes b))
    (w : Inv p base l i d code initial .kind s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (field l i.query+0#64)) :
    Total (Step c) (Audit c) (.body .kind) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,keep,value,_⟩ := w
  have data : (ramView p s).read64 (field l i.query) = 1#64 := (o.before.keep keep).decoded.kind _ hit
  have word : mappedBytes (view p s) (field l i.query+0#64) 8 = 1#64 := by
    rw [BitVec.add_zero,← view_word]
    exact data
  obtain ⟨pathA,keptA⟩ := readKind_run guard h.pc value read word
  have stepA := travel_readKind base (field l i.query) 1#64 s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have kindVal : (readKindState base (field l i.query) 1#64 s).regs.get? .x5 = some (1#64) := by unfold readKindState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := kind_run guardA pinsA.pc kindVal
  have step := travel_kind base 1#64 (readKindState base (field l i.query) 1#64 s)
  have pins := step.pins pinsA (branch_pc _ _)
  have pick : kindTarget 1#64 = 121 := by decide
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  have preserved : Preserved l (ramView p initial) (ramView p (kindState base 1#64 (readKindState base (field l i.query) 1#64 s))) := by
    rw [(step.data p),(stepA.data p)]
    exact keep
  exact ⟨pins,rejected (no_list i (by rw [operands,hit])) preserved⟩

theorem list_rule (o : Start p base l i d code initial)
    (xs : List Item) (hit : i.query.children[1]? = some (.list xs))
    (w : Inv p base l i d code initial .kind s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (field l i.query+0#64)) :
    Total (Step c) (Audit c) (.body .kind) s (Inv p base l i d code initial .parse) := by
  obtain ⟨h,keep,value,_⟩ := w
  have data : (ramView p s).read64 (field l i.query) = 2#64 := (o.before.keep keep).decoded.kind _ hit
  have word : mappedBytes (view p s) (field l i.query+0#64) 8 = 2#64 := by
    rw [BitVec.add_zero,← view_word]
    exact data
  obtain ⟨pathA,keptA⟩ := readKind_run guard h.pc value read word
  have stepA := travel_readKind base (field l i.query) 2#64 s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have kindVal : (readKindState base (field l i.query) 2#64 s).regs.get? .x5 = some (2#64) := by unfold readKindState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := kind_run guardA pinsA.pc kindVal
  have step := travel_kind base 2#64 (readKindState base (field l i.query) 2#64 s)
  have pins := step.pins pinsA (branch_pc _ _)
  have pick : kindTarget 2#64 = 22 := by decide
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  have preserved : Preserved l (ramView p initial) (ramView p (kindState base 2#64 (readKindState base (field l i.query) 2#64 s))) := by
    rw [(step.data p),(stepA.data p)]
    exact keep
  exact ⟨pins,preserved,by simp (disch := decide) only [kindState,branch_other,advance_other,readKindState,advance_here]⟩

end Discv5.OnFindNode.RISCV64
