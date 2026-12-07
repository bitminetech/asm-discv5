import Proofs.Discv5ENRTextDecodeRISCV64Success
import Proofs.Discv5StoreBERISCV64Contract
import Proofs.Discv5ENREndpointRISCV64Memory

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (slotAddress spillMemory push_mem snapshot patchWord patch_word_outside)

def callerMemory (p : Placement) (mem : Std.ExtHashMap Nat (BitVec 8)) (output : Address) :
    Result → Std.ExtHashMap Nat (BitVec 8)
  | .decoded data => writeDescriptor p (writeDecoded p mem (output+24#64) data) output (BitVec.ofNat 64 data.length)
  | _ => mem

def StackByte (p : Placement) (s : Machine) (a : Address) : Prop :=
  ∃ i < 13, ∃ j < 8, a = p.physical (slotAddress s i) + BitVec.ofNat 64 j

def PublishedByte (p : Placement) (output : Address) (bytes : List (BitVec 8)) (a : Address) : Prop :=
  (∃ i < 8, a = p.physical (output+8#64) + BitVec.ofNat 64 i) ∨
  (∃ i < 8, a = p.physical (output+16#64) + BitVec.ofNat 64 i) ∨
  (∃ i < bytes.length, a = p.physical (output+24#64 + BitVec.ofNat 64 i))

def ResultByte (p : Placement) (output : Address) (a : Address) : Result → Prop
  | .decoded bytes => PublishedByte p output bytes a
  | _ => False

private def storePlacement (p : Placement) : Discv5.StoreBE.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.writable,p.ordinary⟩

private theorem write_decoded_mem (p : Placement) (s : Machine) (output : Address)
    (bytes : List (BitVec 8)) :
    writeDecoded p s.mem output bytes =
      (Discv5.StoreBE.RISCV64.outputMemory (storePlacement p) s output bytes).mem := by
  induction bytes generalizing s output with
  | nil => rfl
  | cons byte tail ih =>
    exact ih (Discv5.StoreBE.RISCV64.patchRAM s (p.physical output) byte) (output+1#64)

theorem write_decoded_outside (p : Placement) (s : Machine) (output : Address)
    (bytes : List (BitVec 8)) (a : Address)
    (outside : ∀ i < bytes.length, a ≠ p.physical (output + BitVec.ofNat 64 i)) :
    (writeDecoded p s.mem output bytes)[a.toNat]? = s.mem[a.toNat]? := by
  rw [write_decoded_mem]
  exact Discv5.StoreBE.RISCV64.outputMemory_frame (storePlacement p) s output bytes a.toNat
    (fun i hi eq => outside i hi (BitVec.eq_of_toNat_eq eq))

theorem write_word_outside (s : Machine) (base data a : Address)
    (outside : ∀ i < 8, a ≠ base + BitVec.ofNat 64 i) :
    (writeWordBytes s.mem base data)[a.toNat]? = s.mem[a.toNat]? :=
  Discv5.ENREndpoint.RISCV64.writeRAM_outside s base a 8 data outside

theorem caller_memory_outside (p : Placement) (s : Machine) (output a : Address) (result : Result)
    (outside : ¬ ResultByte p output a result) :
    (callerMemory p s.mem output result)[a.toNat]? = s.mem[a.toNat]? := by
  cases result with
  | invalidText | smallBuffer => rfl
  | decoded bytes =>
    let decoded : Machine := {s with mem := writeDecoded p s.mem (output+24#64) bytes}
    let first : Machine := {decoded with mem := writeWordBytes decoded.mem (p.physical (output+8#64)) 24}
    have h1 := write_decoded_outside p s (output+24#64) bytes a
      (fun i hi eq => outside (.inr (.inr ⟨i,hi,eq⟩)))
    have h2 := write_word_outside decoded (p.physical (output+8#64)) 24 a
      (fun i hi eq => outside (.inl ⟨i,hi,eq⟩))
    have h3 := write_word_outside first (p.physical (output+16#64)) (BitVec.ofNat 64 bytes.length) a
      (fun i hi eq => outside (.inr (.inl ⟨i,hi,eq⟩)))
    exact h3.trans (h2.trans h1)

theorem spilled_memory_outside (p : Placement) (s : Machine) (base a : Address) (outside : ¬ StackByte p s a) :
    (spilled p s base 13).mem[a.toNat]? = s.mem[a.toNat]? := by
  let place : Discv5.Bucket.RISCV64.Placement := ⟨p.physical,p.executable,p.readable,p.writable,p.ordinary⟩
  have same : (spilled p s base 13).mem = (spillMemory place s 13).mem :=
    push_mem place s base 13
  have outsideAll (n : Nat) (fit : n ≤ 13) :
      (spillMemory place s n).mem[a.toNat]? = s.mem[a.toNat]? := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have bound : n < 13 := by omega
      change (patchWord (spillMemory place s n) (p.physical (slotAddress s n)) (snapshot s n)).mem[a.toNat]? = _
      exact (patch_word_outside (fun j hj eq => outside ⟨n,bound,j,hj,eq⟩)).trans (ih (by omega))
  rw [same]
  exact outsideAll 13 (by decide)

theorem unchanged_memory_preserves_spill {p : Placement} {s t : Machine} {base : Address}
    (same : t.mem = (spilled p s base 13).mem) : StackIntact p s t base := by
  intro i hi j hj
  rw [same]

theorem terminal_memory_frame {p : Placement} {s final : Machine} {base output : Address} {result : Result}
    (memory : final.mem = callerMemory p (spilled p s base 13).mem output result)
    (a : Address) (stack : ¬ StackByte p s a) (record : ¬ ResultByte p output a result) :
    final.mem[a.toNat]? = s.mem[a.toNat]? := by
  rw [memory, caller_memory_outside p (spilled p s base 13) output a result record]
  exact spilled_memory_outside p s base a stack

theorem disjoint_output_preserves_spill {p : Placement} {s final : Machine} {base output : Address} {result : Result}
    (memory : final.mem = callerMemory p (spilled p s base 13).mem output result)
    (apart : ∀ a, StackByte p s a → ¬ ResultByte p output a result) :
    StackIntact p s final base := by
  intro i hi j hj
  let a := p.physical (slotAddress s i) + BitVec.ofNat 64 j
  change final.mem[a.toNat]? = (spilled p s base 13).mem[a.toNat]?
  rw [memory]
  exact caller_memory_outside p (spilled p s base 13) output a result (apart a ⟨i,hi,j,hj,rfl⟩)

end Discv5.ENRTextDecode.RISCV64
