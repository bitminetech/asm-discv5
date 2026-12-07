import Proofs.Discv5RequestMessageX86_64Calls

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

def TraceGranted (g : Authority) (s : Cpu) (trace : List Access) : Prop :=
  ∀ e ∈ trace, Granted g s e

theorem grants_append {g : Authority} {s : Cpu} {a b : List Access}
    (first : TraceGranted g s a) (last : TraceGranted g s b) : TraceGranted g s (a ++ b) := by
  intro e atTrace
  rcases List.mem_append.mp atTrace with f | l
  · exact first e f
  · exact last e l

theorem grants_cons {g : Authority} {s : Cpu} {e : Access} {tail : List Access}
    (first : Granted g s e) (rest : TraceGranted g s tail) : TraceGranted g s (e :: tail) := by
  intro event seen
  rcases List.mem_cons.mp seen with rfl | seen
  · exact first
  · exact rest event seen

theorem grants_nil (g : Authority) (s : Cpu) : TraceGranted g s [] := by simp [TraceGranted]

private theorem site_shape (j : Site) : 0 < (instructionAt j).len ∧
    offsets[j.val]! + (instructionAt j).len ≤ Image.x86_64.length := by
  have cert : ∀ i : Site, 0 < (instructionAt i).len ∧
      offsets[i.val]! + (instructionAt i).len ≤ Image.x86_64.length := by decide +kernel
  exact cert j

theorem grant_code {g : Authority} {s : Cpu} (entry : Entry g s) (j : Site) :
    0 < (instructionAt j).len ∧
      ∀ i < (instructionAt j).len, let p := sitePC s.rip j + BitVec.ofNat 64 i
        inCode s p ∧ g.executable p := by
  refine ⟨(site_shape j).1, ?_⟩
  intro i hi
  have extent := (site_shape j).2
  have inside : (callerCode s).Contains (sitePC s.rip j + BitVec.ofNat 64 i) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.callerCodeValid (by change offsets[j.val]! + i < Image.x86_64.length; omega)
  exact ⟨⟨callerCode s, by simp [code], inside⟩, entry.codeExecutable (callerCode s) (by simp [code]) _ inside⟩

theorem grant_plain {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site) : Granted g s (event s.rip i) :=
  ⟨(grant_code entry i).1, (grant_code entry i).2, by simp [event], by simp [event]⟩

theorem grant_read {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site) (p : Address) (n : Nat)
    (authority : ∀ j < n, let q := p + BitVec.ofNat 64 j
      (inInput s q ∨ (stack s).Contains q ∨ (nested s).Contains q ∨ (temporary s).Contains q) ∧ g.readable q) :
    Granted g s (readEvent s.rip i p n) := by
  refine ⟨(grant_code entry i).1, (grant_code entry i).2, ?_, by simp [readEvent]⟩
  intro q width eq
  have pair : (p, n) = (q, width) := Option.some.inj eq
  cases pair
  exact authority

theorem grant_read_loan {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site) (r : Region)
    (seen : r ∈ readRegions s) (off n : Nat) (fit : off + n ≤ r.size) :
    Granted g s (readEvent s.rip i (r.base + BitVec.ofNat 64 off) n) := by
  apply grant_read entry i
  intro j hj
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hit := offset_in (entry.inputsValid r seen) (show off + j < r.size by omega)
  exact ⟨.inl ⟨r, seen, hit⟩, entry.inputReadable r seen _ hit⟩

theorem grant_write {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site) (p : Address) (n : Nat)
    (authority : ∀ j < n, let q := p + BitVec.ofNat 64 j
      owned s q ∧ g.writable q) : Granted g s (writeEvent s.rip i p n) := by
  refine ⟨(grant_code entry i).1, (grant_code entry i).2, by simp [writeEvent], ?_⟩
  intro q width eq
  have pair : (p, n) = (q, width) := Option.some.inj eq
  cases pair
  exact authority

theorem grant_temporary {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site)
    (off n : Nat) (fits : off + n ≤ 37) :
    Granted g s (writeEvent s.rip i (source s + BitVec.ofNat 64 off) n) := by
  apply grant_write entry i
  intro j hj
  have place := temp_point entry off n j fits hj
  exact ⟨⟨temporary s, by simp [writeRegions], place⟩,
    entry.writable (temporary s) (by simp [writeRegions]) _ place⟩

theorem grant_stack_read {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site) (slot : Nat)
    (lo : 0 < slot) (hi : slot ≤ 8) :
    Granted g s (readEvent s.rip i (spillAddress s slot) 8) := by
  apply grant_read entry i
  intro j hj
  have hit := slot_inside entry lo hi hj
  exact ⟨.inr (.inl hit), entry.stackReadable _ (.inl hit)⟩

theorem grant_stack_write {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site) (slot : Nat)
    (lo : 0 < slot) (hi : slot ≤ 8) :
    Granted g s (writeEvent s.rip i (spillAddress s slot) 8) := by
  apply grant_write entry i
  intro j hj
  have hit := slot_inside entry lo hi hj
  exact ⟨⟨stack s, by simp [writeRegions], hit⟩, entry.writable (stack s) (by simp [writeRegions]) _ hit⟩

theorem grant_call {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site)
    (len : (instructionAt i).len = 5) : Granted g s (callEvent s i) := by
  have grant := grant_stack_write entry i 8 (by decide) (by decide)
  unfold writeEvent at grant
  rw [len] at grant
  exact grant

end Discv5.RequestMessage.X86_64
