import ImportedProofs.Discv5ENRDecode.RISCV64.HeadTrace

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
open Rlp.Reference (Record recordAt)
open Portable (signatureShape)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

def signaturePlan (linked : LinkedImage) (s : CPU) (rows : Array Record) :=
  let a := plan132 linked
  let b := a +++ plan138 linked s
  if 1 < rows.size then
    if (recordAt rows 1).kind = .bytes then b +++ plan152 linked s else b
  else a

theorem signature_check (r : Reading linked s input rows u) (pc : u.pc = linkedAddress linked + 132#64) :
    ∃ v, Follows linked u (signaturePlan linked s rows) v ∧ Reading linked s input rows v ∧
    v.mem = u.mem ∧ ((signatureShape rows ∧ v.pc = linkedAddress linked + 164#64 ∧ v.reg 28#5 = rowBase s 1) ∨
      (¬signatureShape rows ∧ v.pc = linkedAddress linked + 1004#64)) := by
  obtain ⟨a, here, mem, target⟩ := r.sig_count pc
  have path := a.path132 pc
  by_cases count : 1 < rows.size
  · rw [if_pos count] at target
    obtain ⟨b, there, mem', sig, branch⟩ := here.sig_kind target count
    have path' := path.thenPath (b.path138 target here.cursor.first)
    by_cases kind : (recordAt rows 1).kind = .bytes
    · rw [if_pos kind] at branch
      obtain ⟨c, done, mem'', saved, endPC⟩ := there.sig_length branch count sig
      have all := path'.thenPath (c.path152 branch sig)
      simp only [signaturePlan, if_pos count, if_pos kind]
      refine ⟨_, all, done, mem''.trans (mem'.trans mem), ?_⟩
      by_cases length : (recordAt rows 1).length = 64
      · exact .inl ⟨⟨count, kind, length⟩, endPC.trans (if_pos length), saved⟩
      · exact .inr ⟨fun h => length h.2.2, endPC.trans (if_neg length)⟩
    · simp only [signaturePlan, if_pos count, if_neg kind]
      exact ⟨_, path', there, mem'.trans mem, .inr ⟨fun h => kind h.2.1, branch.trans (if_neg kind)⟩⟩
  · simp only [signaturePlan, if_neg count]
    exact ⟨_, path, here, mem, .inr ⟨fun h => count h.1, target.trans (if_neg count)⟩⟩

def rootPlan (linked : LinkedImage) (s : CPU) (rows : Array Record) :=
  let first := plan102 linked +++ plan106 linked s
  if (recordAt rows 0).kind = .list then first +++ signaturePlan linked s rows else first

def hasSignature (rows : Array Record) :=
  (recordAt rows 0).kind = .list ∧ signatureShape rows

theorem root_check (p : Parsed linked s input size u)
    (decoded : Discv5.RLPDecode.reference .enr input.bytes = .ok rows) :
    ∃ v, Follows linked u (rootPlan linked s rows) v ∧ Reading linked s input rows v ∧
    v.mem = u.mem ∧ ((hasSignature rows ∧ v.pc = linkedAddress linked + 164#64 ∧ v.reg 28#5 = rowBase s 1) ∨
      (¬hasSignature rows ∧ v.pc = linkedAddress linked + 1004#64)) := by
  obtain ⟨a, here, mem, target⟩ := read_root p decoded
  rw [root_events p decoded] at a
  have path : Follows linked u (plan102 linked +++ plan106 linked s)
      (Block.at106.out linked (Block.at102.out linked u)) := a
  by_cases kind : (recordAt rows 0).kind = .list
  · obtain ⟨v, rest, ready, mem', result⟩ := signature_check here (target.trans (if_pos kind))
    simp only [rootPlan, if_pos kind]
    refine ⟨_, path.thenPath rest, ready, mem'.trans mem, ?_⟩
    rcases result with ⟨sig, next⟩ | ⟨no, next⟩
    · exact .inl ⟨⟨kind, sig⟩, next⟩
    · exact .inr ⟨fun h => no h.2, next⟩
  · simp only [rootPlan, if_neg kind]
    exact ⟨_, path, here, mem, .inr ⟨fun h => kind h.1, target.trans (if_neg kind)⟩⟩

end Discv5.ENRDecode.RISCV64
