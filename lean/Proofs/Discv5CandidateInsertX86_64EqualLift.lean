import Proofs.Discv5CandidateInsertX86_64Geometry
import Proofs.Discv5CandidateInsertX86_64Native
import Proofs.Discv5ByteEqualX86_64Replay

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

abbrev CalleeSite := Fin 14
abbrev DataRead := Discv5.Model.ByteEqual.X86_64.DataRead

def readAddress : DataRead → Address × Nat
  | .inputByte addr => (addr, 1)
  | .returnWord addr => (addr, 8)

def readsAt (i : CalleeSite) : Bool :=
  (i.val == 4) || (i.val == 5) || (i.val == 13)

def blend (base : Address) : List CalleeSite → List DataRead → List Access
  | [], _ => []
  | i :: more, reads =>
    let addr := Discv5.Model.ByteEqual.X86_64.sitePC base i
    let width := (Discv5.Model.ByteEqual.X86_64.instructionAt i).len
    if readsAt i then
      ⟨addr, width, reads.head?.map readAddress, none⟩ :: blend base more reads.tail
    else ⟨addr, width, none, none⟩ :: blend base more reads

def compareEvents (base left right stk : Address) : List Access :=
  blend (equalPC base) (Discv5.Model.ByteEqual.X86_64.callSites 32)
    (Discv5.Model.ByteEqual.X86_64.expectedReads left right stk 32)

private theorem callee_shape (s : Cpu) (i : CalleeSite) :
    let inst := Discv5.Model.ByteEqual.X86_64.instructionAt i
    let read := Discv5.Model.ByteEqual.X86_64.dataRead s i
    (observe s inst = ⟨s.rip, inst.len, read.map readAddress, none⟩) ∧
      read.isSome = readsAt i := by
  have finite : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 := by omega
  rcases finite with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    have slot (n : Nat) (h : i.val = n) : i = ⟨n, h ▸ i.isLt⟩ := Fin.ext h
    rw [slot _ eq]
    exact ⟨rfl, rfl⟩


theorem find_target (base : Address) : Discv5.CandidateFind.X86_64.target (findPC base) = equalPC base := by
  change (base - 160#64) - 11072#64 = base - 11232#64
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm, bv_add_left_comm, BitVec.add_right_neg, BitVec.add_left_neg]

theorem equalNativeFetch (base : Address) (s : Cpu) (i : CalleeSite)
    (atPC : s.rip = Discv5.Model.ByteEqual.X86_64.sitePC (equalPC base) i)
    (fetched : Discv5.Model.ByteEqual.X86_64.fetch (equalPC base) s =
      some (Discv5.Model.ByteEqual.X86_64.instructionAt i)) :
    nativeFetch base s = some (Discv5.Model.ByteEqual.X86_64.instructionAt i) := by
  unfold nativeFetch fetch
  rw [atPC, if_neg (equal_outside_caller base i)]
  unfold Discv5.CandidateFind.X86_64.fetch
  rw [atPC, if_neg (equal_outside_find base i), find_target]
  rw [fetched]
  rfl

theorem inlineEqual {a : Authority} {initial s t : Cpu} {sites : List CalleeSite}
    (entry : Entry a initial)
    (run : Discv5.Model.ByteEqual.X86_64.Replay (equalPC initial.rip) s sites t) :
    NativeTrace initial.rip (continuation initial) s
      (blend (equalPC initial.rip) sites (Discv5.Model.ByteEqual.X86_64.dataReads s sites)) t := by
  induction run with
  | done => exact .done _
  | @next current final later i atPC live fetched _ ih =>
    have region : (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
    have valid := entry.codeValid _ region
    have bounds : ∀ j : CalleeSite, Discv5.Model.ByteEqual.X86_64.offsets[j.val]! <
        Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
    have inCode : (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region).Contains current.rip := by
      rw [atPC]
      exact offset_in valid (bounds i)
    have before : current.rip ≠ continuation initial := fun hit => entry.returnOutside _
      (List.mem_append_left _ region) (hit ▸ inCode)
    have real : NativeTrace initial.rip (continuation initial) current
        (observe current (Discv5.Model.ByteEqual.X86_64.instructionAt i) ::
          blend (equalPC initial.rip) later
            (Discv5.Model.ByteEqual.X86_64.dataReads (Discv5.Model.ByteEqual.X86_64.retire i current) later)) final :=
      .next before live (equalNativeFetch _ _ i atPC fetched) ih
    obtain ⟨obs, hasRead⟩ := callee_shape current i
    rw [obs, atPC] at real
    cases read : Discv5.Model.ByteEqual.X86_64.dataRead current i with
    | none =>
      simp only [read, Option.isSome_none] at hasRead
      simpa only [Discv5.Model.ByteEqual.X86_64.dataReads, read, Option.toList_none, List.nil_append,
        Option.map_none, blend, ← hasRead, Bool.false_eq_true, if_false] using real
    | some d =>
      simp only [read, Option.isSome_some] at hasRead
      simpa only [Discv5.Model.ByteEqual.X86_64.dataReads, read, Option.toList_some, List.singleton_append,
        Option.map_some, blend, ← hasRead, if_pos rfl, List.head?_cons, List.tail_cons] using real

end Discv5.CandidateInsert.X86_64
