import ImportedProofs.Discv5ENRDecode.RISCV64.SignatureRun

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

def sequencePlan (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record) :=
  let a := plan164 linked s
  let b := a +++ plan172 linked s
  let c := b +++ plan186 linked s
  let d := c +++ plan202 linked
  if 2 < rows.size then
    if (recordAt rows 2).kind = .bytes then
      if seqLen rows ≤ 8 then
        if seqLen rows = 0 then d else d +++ plan206 linked (seqPointer s input rows)
      else c
    else b
  else a

def SequenceResult (linked : LinkedImage) (s u : CPU) (input : ByteList) (rows : Array Record) :=
  (sequenceShape input.bytes rows ∧ u.pc = linkedAddress linked + 214#64 ∧ SequenceArgs s u input rows) ∨
  (¬sequenceShape input.bytes rows ∧ u.pc = linkedAddress linked + 1004#64)

theorem sequence_check (r : Reading linked s input rows u) (pc : u.pc = linkedAddress linked + 164#64)
    (sig : u.reg 28#5 = rowBase s 1) (perm : SamePermission s u)
    (b : Buffers s input size) (enough : 10240 ≤ size) (frame : ExitFrame s u)
    (wf : WellFormed rows input.bytes) (w : Wire s u input) :
    ∃ v, Follows linked u (sequencePlan linked s input rows) v ∧ Reading linked s input rows v ∧
    v.mem = savedSignature s u.mem ∧ ExitFrame s v ∧ SequenceResult linked s v input rows := by
  obtain ⟨a, here, ma, fa, next⟩ := r.seq_count pc sig perm b enough frame
  have path := a.path164 pc r.cursor.stack
  by_cases count : 2 < rows.size
  case neg =>
    simp only [sequencePlan, if_neg count]
    exact ⟨_, path, here, ma, fa, .inr ⟨fun h => count h.1.1, next.trans (if_neg count)⟩⟩
  rw [if_pos count] at next
  obtain ⟨k, there, mk, row, branch⟩ := here.seq_kind next count
  have kindPath := path.thenPath (k.path172 next here.cursor.first)
  have fk := fa.keep (kept172 linked _ 2 (by decide) (by decide) (by decide)) mk
  by_cases kind : (recordAt rows 2).kind = .bytes
  case neg =>
    simp only [sequencePlan, if_pos count, if_neg kind]
    exact ⟨_, kindPath, there, mk.trans ma, fk,
      .inr ⟨fun h => kind h.1.2, branch.trans (if_neg kind)⟩⟩
  rw [if_pos kind] at branch
  obtain ⟨l, data, ml, ptr, n, limit⟩ := there.seq_length branch count row
  have lenPath := kindPath.thenPath (l.path186 branch row)
  have fl := fk.keep (kept186 linked _ 2 (by decide) (by decide) (by decide)) ml
  have saved := ml.trans (mk.trans ma)
  by_cases len : seqLen rows ≤ 8
  case neg =>
    simp only [sequencePlan, if_pos count, if_pos kind, if_neg len]
    exact ⟨_, lenPath, data, saved, fl, .inr ⟨fun h => len h.2.1, limit.trans (if_neg len)⟩⟩
  have toTest := limit.trans (if_pos (show (recordAt rows 2).length ≤ 8 from len))
  obtain ⟨check, tested, mt, args, zero⟩ := data.seq_empty toTest count ⟨ptr, n⟩
  have testPath := lenPath.thenPath (check.path202 toTest)
  have ft := fl.keep (kept202 linked _ 2) mt
  by_cases empty : seqLen rows = 0
  · simp only [sequencePlan, if_pos count, if_pos kind, if_pos len, if_pos empty]
    exact ⟨_, testPath, tested, mt.trans saved, ft,
      .inl ⟨⟨⟨count, kind⟩, len, .inl empty⟩, zero.trans (if_pos empty), args⟩⟩
  have first := zero.trans (if_neg empty)
  obtain ⟨head, done, mh, args', endPC⟩ := tested.seq_head first count kind empty wf
    (w.local_store b 120 (rowBase s 1) (by decide) (mt.trans saved)) args
  have full := testPath.thenPath (head.path206 first _ args.pointer)
  have fh := ft.keep (kept206 linked _ 2 (by decide)) mh
  simp only [sequencePlan, if_pos count, if_pos kind, if_pos len, if_neg empty]
  refine ⟨_, full, done, mh.trans (mt.trans saved), fh, ?_⟩
  by_cases bad : seqFirst input rows = 0
  · exact .inr ⟨fun h => (h.2.2.resolve_left empty) bad, endPC.trans (if_pos bad)⟩
  · exact .inl ⟨⟨⟨count, kind⟩, len, .inr bad⟩, endPC.trans (if_neg bad), args'⟩

end Discv5.ENRDecode.RISCV64
