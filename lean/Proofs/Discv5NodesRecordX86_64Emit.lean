import Proofs.Discv5NodesRecordX86_64Peers
import Proofs.Discv5NodesRecordStore
import Requirements.Discv5EmitFoundX86_64Contract

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.X86_64 (reader atBase load64)
open Discv5.EmitFound.X86_64
open X86

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

variable {l : Layout} {s : Cpu} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

theorem emit_cache (work : s.regs.rdi = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l s.mem.read) wire) :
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

theorem emit_identity (work : s.regs.rdi = l.workspace.base)
    (decoded : DecodedAt l s.mem.read r) :
    Encodes (idBytes s) (decodedId r) := by
  intro i hi
  rw [idBytes,idLoan,work]
  exact OnAddNode.Published.id_byte decoded i hi

theorem emit_run (checked : Equal EmitFound.X86_64.requirements)
    {g : Grants} {actual : Nat} (entry : Entry g actual s) (cache : Cache s r.record) :
    ∃ t events, Completed s t events ∧ events.length ≤ 1000 ∧
      EmitFound.X86_64.Result s t r.record ∧
      (t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
       ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r) ∧
      t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.oracle.bits = s.oracle.bits := by
  have term := checked.termination
  have ref := checked.reference
  have abi := checked.abi
  have effects := checked.effects
  simp only [EmitFound.X86_64.requirements] at term ref abi effects
  obtain ⟨t,events,done,steps,_⟩ := term g actual s entry
  have res := ref g actual s t events r.record entry cache done
  have kept := abi g actual s t events entry done
  have eff := effects g actual s t events entry done
  exact ⟨t,events,done,steps,res,kept,eff⟩

end Discv5.NodesRecord.X86_64
