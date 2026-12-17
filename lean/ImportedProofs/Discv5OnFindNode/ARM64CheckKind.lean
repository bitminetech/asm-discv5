import ImportedProofs.Discv5OnFindNode.ARM64Follow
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
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

theorem wrong_rule (o : Start l i d code initial)
    (b : ByteArray) (hit : i.query.children[1]? = some (.bytes b))
    (w : Inv l i d code initial .kind s) (guard : Guard initial s)
    (read : s.mem.canRead (field l i.query) 8 = true) :
    Total (Step c) (Audit c) (.body .kind) s (Inv l i d code initial .leave) := by
  obtain ⟨h,keep,value,_⟩ := w
  have data : s.mem.read64 (field l i.query) = 1#64 := (o.before.keep keep).decoded.kind _ hit
  obtain ⟨pathA,curA⟩ := readKind_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 0) + 0#64 = field l i.query by rw [value,BitVec.add_zero]) data read
  have stepA := travel_readKind initial.pc 1#64 s
  have pinsA := stepA.pins h curA.pc
  have guardA := Guard.follow guard stepA.mem
  have kindVal : (readKindState initial.pc 1#64 s).readReg64 (.gpr 9) = 1#64 := rfl
  obtain ⟨path,cur⟩ := kind_run o.entry (pinsA.cursor o guardA) kindVal
  have step := travel_kind initial.pc 1#64 (readKindState initial.pc 1#64 s)
  have pins := step.pins pinsA cur.pc
  have pick : kindNext 1#64 = 101 := by decide
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  have preserved : Preserved l initial.mem (kindState initial.pc 1#64 (readKindState initial.pc 1#64 s)).mem := by
    rw [(step.data),(stepA.data)]
    exact keep
  exact ⟨pins,rejected (no_list i (by rw [operands,hit])) preserved⟩

theorem list_rule (o : Start l i d code initial)
    (xs : List Item) (hit : i.query.children[1]? = some (.list xs))
    (w : Inv l i d code initial .kind s) (guard : Guard initial s)
    (read : s.mem.canRead (field l i.query) 8 = true) :
    Total (Step c) (Audit c) (.body .kind) s (Inv l i d code initial .parse) := by
  obtain ⟨h,keep,value,_⟩ := w
  have data : s.mem.read64 (field l i.query) = 2#64 := (o.before.keep keep).decoded.kind _ hit
  obtain ⟨pathA,curA⟩ := readKind_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 0) + 0#64 = field l i.query by rw [value,BitVec.add_zero]) data read
  have stepA := travel_readKind initial.pc 2#64 s
  have pinsA := stepA.pins h curA.pc
  have guardA := Guard.follow guard stepA.mem
  have kindVal : (readKindState initial.pc 2#64 s).readReg64 (.gpr 9) = 2#64 := rfl
  obtain ⟨path,cur⟩ := kind_run o.entry (pinsA.cursor o guardA) kindVal
  have step := travel_kind initial.pc 2#64 (readKindState initial.pc 2#64 s)
  have pins := step.pins pinsA cur.pc
  have pick : kindNext 2#64 = 15 := by decide
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  have preserved : Preserved l initial.mem (kindState initial.pc 2#64 (readKindState initial.pc 2#64 s)).mem := by
    rw [(step.data),(stepA.data)]
    exact keep
  exact ⟨pins,preserved,value⟩

end Discv5.OnFindNode.ARM64
