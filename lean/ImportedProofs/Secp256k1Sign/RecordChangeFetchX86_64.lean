import ImportedProofs.Secp256k1Sign.RecordChangeBlocksX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRetain

namespace Discv5.RecordChange.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Retained covers)
open Discv5.IDSign.X86_64 (decodeChunk)

set_option maxHeartbeats 15000000
set_option maxRecDepth 52000

def atBytes (j n : Nat) : Array UInt8 :=
  ((List.range n).map fun k => bytes[j+k]!).toArray

def readInstruction (m : Mem) (pc : Address) (n : Nat) : Array UInt8 :=
  ((List.range n).map fun k => UInt8.ofBitVec (m.read (pc + BitVec.ofNat 64 k))).toArray

theorem fetch_shape (b : Block) {j : Nat} {op : Instr} (mem : (j,op) ∈ located b) :
    0 < op.len ∧ op.len ≤ 15 ∧ j + op.len ≤ bytes.length ∧
    decodeChunk (atBytes j op.len) = some op := by
  have all : (order.flatMap located).all (fun pair => decide
      (0 < pair.2.len ∧ pair.2.len ≤ 15 ∧ pair.1 + pair.2.len ≤ bytes.length ∧
       decodeChunk (atBytes pair.1 pair.2.len) = some pair.2)) = true := by decide +kernel
  have inside : b ∈ order := by
    cases b <;> first | decide +kernel | rename_i e; cases e <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all (j,op) (List.mem_flatMap.mpr ⟨b,inside,mem⟩))

structure Installed (exec : Address → Prop) (base : Address) (s : Cpu) : Prop where
  fit : base.toNat + bytes.length ≤ 2^64
  loaded : ∀ j < bytes.length, s.mem.read (base + BitVec.ofNat 64 j) = bytes[j]!.toBitVec
  executable : ∀ j < bytes.length, let a := base + BitVec.ofNat 64 j
    canonical a = true ∧ exec a

variable {s t : Cpu} {base : Address} {exec : Address → Prop}

theorem Installed.retained (h : Installed exec base s) {live : Address → Prop}
    (keep : Retained live s.mem.read t.mem.read) (text : covers live base bytes.length) :
    Installed exec base t :=
  ⟨h.fit,fun j hj => (keep _ (text j hj)).trans (h.loaded j hj),h.executable⟩

theorem Installed.fetch (h : Installed exec base s) (b : Block) {j : Nat} {op : Instr}
    (mem : (j,op) ∈ located b) :
    let pc := base + BitVec.ofNat 64 j
    (∀ k < op.len, let a := pc + BitVec.ofNat 64 k
      canonical a = true ∧ exec a) ∧ decodeChunk (readInstruction s.mem pc op.len) = some op := by
  obtain ⟨_,_,fit,decoded⟩ := fetch_shape b mem
  refine ⟨?_,?_⟩
  · intro k hk
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.executable _ (by omega)
  · have data : readInstruction s.mem (base + BitVec.ofNat 64 j) op.len = atBytes j op.len := by
      unfold readInstruction atBytes
      apply congrArg List.toArray
      apply List.map_congr_left
      intro k inside
      have hk := List.mem_range.mp inside
      rw [BitVec.add_assoc,← BitVec.ofNat_add,h.loaded _ (by omega)]
    rw [data,decoded]

end Discv5.RecordChange.X86_64
