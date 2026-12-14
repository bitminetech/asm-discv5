import ImportedProofs.Discv5ENRDecode.RISCV64.SequenceRun

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

open scoped Classical

noncomputable def prefixPlan (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record) :=
  let a := rootPlan linked s rows
  if hasSignature rows then a +++ sequencePlan linked s input rows else a

def PrefixResult (linked : LinkedImage) (s u v : CPU) (input : ByteList) (rows : Array Record) :=
  (acceptedPrefix input.bytes rows ∧ v.pc = linkedAddress linked + 214#64 ∧
    SequenceArgs s v input rows ∧ v.mem = savedSignature s u.mem) ∨
  (¬acceptedPrefix input.bytes rows ∧ v.pc = linkedAddress linked + 1004#64 ∧
    (v.mem = u.mem ∨ v.mem = savedSignature s u.mem))

theorem Parsed.prefix_check (p : Parsed linked s input size u)
    (decoded : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (perm : SamePermission s u) (call : AtZero linked s (zeroStart linked s)) :
    ∃ v, Follows linked u (prefixPlan linked s input rows) v ∧ Reading linked s input rows v ∧
      ExitFrame s v ∧ PrefixResult linked s u v input rows := by
  obtain ⟨t, path, here, mem, result⟩ := root_check p decoded
  have frame := p.frame.keep (here.cursor.stack.trans p.frame.stack.symm) mem
  rcases result with ⟨sig, pc, arg⟩ | ⟨bad, pc⟩
  · obtain ⟨v, seq, read, store, saved, last⟩ := sequence_check here pc arg
      (fun a => (perm a).trans (path.permissions a)) p.buffers p.enough frame
      (p.accepted decoded).2.2 ((p.wire call).keep mem)
    simp only [prefixPlan, if_pos sig]
    rw [mem] at store
    refine ⟨v, path.thenPath seq, read, saved, ?_⟩
    rcases last with ⟨ok, next, args⟩ | ⟨no, next⟩
    · exact .inl ⟨⟨sig.1, sig.2, ok⟩, next, args, store⟩
    · exact .inr ⟨fun h => no h.2.2, next, .inr store⟩
  · simp only [prefixPlan, if_neg bad]
    exact ⟨t, path, here, frame, .inr ⟨fun h => bad ⟨h.1, h.2.1⟩, pc, .inl mem⟩⟩

theorem prefix_bound (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record) :
    (prefixPlan linked s input rows).steps ≤ 32 := by
  have sig : (signaturePlan linked s rows).steps ≤ 9 := by
    unfold signaturePlan
    split_ifs <;> simp [Plan.join, plan132, plan138, plan152]
  have root : (rootPlan linked s rows).steps ≤ 17 := by
    unfold rootPlan
    split
    · exact Nat.add_le_add_left sig 8
    · change 8 ≤ 17
      decide
  have seq : (sequencePlan linked s input rows).steps ≤ 15 := by
    unfold sequencePlan
    split_ifs <;> simp [Plan.join, plan164, plan172, plan186, plan202, plan206]
  unfold prefixPlan
  split
  · exact Nat.add_le_add root seq
  · exact Nat.le_trans root (by decide)

end Discv5.ENRDecode.RISCV64
