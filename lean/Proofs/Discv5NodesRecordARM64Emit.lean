import Proofs.Discv5NodesRecordARM64Peers
import Proofs.Discv5NodesRecordStore
import Requirements.Discv5EmitFoundARM64

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.ARM64 (reader atBase load64)
open Discv5.EmitFound.ARM64
open Arm64

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

variable {l : Layout} {s : State} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

theorem emit_cache (work : scratch s = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l s.mem.read8) wire) :
    Cache s r.record ∧ cachedOffset s = 24#64 ∧ cachedLength s = wire.size := by
  have addr : byteList s = l.record.base := by rw [byteList,work]; rfl
  have off : cachedOffset s = 24#64 := by
    rw [cachedOffset,offsetField,addr]
    exact (load64 s.mem l.record.base 8).trans record.offset
  have len : cachedLength s = wire.size := by
    rw [cachedLength,lengthField,addr]
    have word := (load64 s.mem l.record.base 16).trans record.count
    exact (congrArg BitVec.toNat word).trans ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega)))
  refine ⟨⟨wire,encoded,len.symm,?_⟩,off,len⟩
  intro i hi
  have b := record.payload.atArray (i := i) hi
  have start : (input s).base = l.record.base + 24#64 := by
    simp only [input,addr,off]
  rw [start,getElem!_pos wire i hi]
  rw [getElem!_pos wire.data i hi] at b
  simpa only [recordView,BitVec.ofNat_add,BitVec.add_assoc] using b

theorem emit_identity (work : scratch s = l.workspace.base)
    (decoded : DecodedAt l s.mem.read8 r) :
    Encodes (idBytes s) (decodedId r) := by
  intro i hi
  rw [idBytes,idLoan,work]
  exact OnAddNode.Published.id_byte decoded i hi

theorem emit_run (checked : Equal EmitFound.ARM64.requirements)
    {actual : Nat} (entry : Entry actual s) (cache : Cache s r.record) :
    ∃ t events, Completed s t events ∧ events.length ≤ 3046 ∧
      EmitFound.ARM64.Result s t r.record ∧
      (t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧
       ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab := by
  have term := checked.termination
  have ref := checked.reference
  have abi := checked.abi
  have effects := checked.effects
  have safe := checked.memorySafety
  simp only [EmitFound.ARM64.requirements] at term ref abi effects safe
  obtain ⟨t,events,done,steps,_⟩ := term actual s entry
  have res := ref actual s t events r.record entry cache done
  have kept := abi actual s t events entry done
  have eff := effects actual s t events entry done
  have frame := (safe actual s t events entry done).2.2.2.2
  exact ⟨t,events,done,steps,res,kept,frame,eff⟩

end Discv5.NodesRecord.ARM64
