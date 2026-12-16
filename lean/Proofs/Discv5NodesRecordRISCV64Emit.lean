import Proofs.Discv5NodesRecordRISCV64Peers
import Proofs.Discv5NodesRecordStore
import Requirements.Discv5EmitFoundRISCV64

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.RISCV64 (reader atBase load64)
open Discv5.EmitFound.RISCV64
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

variable {l : Layout} {p : Placement} {s : Machine} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

theorem emit_cache (work : Action.RISCV64.argScratch s = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l (view p s).byteAt) wire) :
    Cache p s r.record ∧ cachedOffset p s = 24#64 ∧ cachedLength p s = wire.size := by
  have addr : byteList s = l.record.base := by rw [byteList,work]; rfl
  have off : cachedOffset p s = 24#64 := by
    rw [cachedOffset,offsetField,addr]
    exact (load64 (view p s) l.record.base 8).trans record.offset
  have len : cachedLength p s = wire.size := by
    rw [cachedLength,lengthField,addr]
    have word := (load64 (view p s) l.record.base 16).trans record.count
    exact (congrArg BitVec.toNat word).trans ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega)))
  refine ⟨⟨wire,encoded,len.symm,?_⟩,off,len⟩
  intro i hi
  have b := record.payload.atArray (i := i) hi
  have start : (recordLoan p s).base = l.record.base + 24#64 := by
    simp only [recordLoan,addr,off]
  rw [start,getElem!_pos wire i hi]
  rw [getElem!_pos wire.data i hi] at b
  simpa only [recordView,BitVec.ofNat_add,BitVec.add_assoc] using b

theorem emit_identity (work : Action.RISCV64.argScratch s = l.workspace.base)
    (decoded : DecodedAt l (view p s).byteAt r) :
    Encodes (targetContents p s) (decodedId r) := by
  intro i hi
  rw [targetContents,targetPointer,work]
  exact OnAddNode.Published.id_byte decoded i hi

theorem emit_run (checked : Equal EmitFound.RISCV64.requirements)
    {base : Address} {actual : Nat} (entry : Entry p actual s base) (cache : Cache p s r.record) :
    ∃ t events, Completed base s t events ∧ events.length ≤ 5000 ∧
      EmitFound.RISCV64.Result p s t r.record ∧
      (t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
       ∀ i < 13, savedGpr t i = savedGpr s i) ∧
      RAMFrame p.ordinary s t ∧ Unwritten p s t ∧ Kept s t := by
  have term := checked.termination
  have ref := checked.reference
  have abi := checked.abi
  have effects := checked.effects
  have safe := checked.memorySafety
  simp only [EmitFound.RISCV64.requirements] at term ref abi effects safe
  obtain ⟨t,events,done,steps,_⟩ := term p actual s base entry
  have res := ref p actual s base t events entry done r.record cache
  have kept := abi p actual s base t events entry done
  have eff := effects p actual s base t events entry done
  have frame := (safe p actual s base t events entry done).2
  exact ⟨t,events,done,steps,res,kept,frame.1,frame.2,eff⟩

end Discv5.NodesRecord.RISCV64
