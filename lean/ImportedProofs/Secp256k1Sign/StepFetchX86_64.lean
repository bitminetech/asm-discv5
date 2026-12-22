import ImportedProofs.Secp256k1Sign.StepCapacityX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRetain

namespace Discv5.Step.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Retained covers)

set_option maxHeartbeats 41000000
set_option maxRecDepth 52000

def atBytes (l : LinkLayout) (j n : Nat) : Array UInt8 :=
  ((List.range n).map fun k => (bytes l)[j+k]!).toArray

def readInstruction (m : Mem) (pc : Address) (n : Nat) : Array UInt8 :=
  ((List.range n).map fun k => UInt8.ofBitVec (m.read (pc + BitVec.ofNat 64 k))).toArray

open Crypto.Keccak256 (instructionAt)

theorem fetch_shape (l : LinkLayout) {j : Nat} {op : Instr} (mem : decodeAt l j = some op) :
    0 < op.len ∧ op.len ≤ 15 ∧ j + op.len ≤ (bytes l).length ∧
    decodeChunk (atBytes l j op.len) = some op := by
  have all : (decoded l).all (fun xs => xs.all (fun pair => decide
      (0 < pair.2.len ∧ pair.2.len ≤ 15 ∧ pair.1 + pair.2.len ≤ (bytes l).length ∧
       decodeChunk (atBytes l pair.1 pair.2.len) = some pair.2))) = true := by
    cases l <;> decide +kernel
  unfold decodeAt instructionAt at mem
  cases eq : decoded l with
  | none => rw [eq] at mem; contradiction
  | some xs =>
    rw [eq] at mem all
    cases found : xs.find? (fun p => p.1 == j) with
    | none => simp [found] at mem
    | some pair =>
      obtain ⟨a,i⟩ := pair
      have ea : a = j := by
        have ha := List.find?_some found
        exact beq_iff_eq.mp (show (a == j) = true from ha)
      have ei : i = op := by simpa [found] using mem
      subst a i
      exact of_decide_eq_true (List.all_eq_true.mp all (j,op) (List.mem_of_find?_eq_some found))

structure Installed (l : LinkLayout) (exec : Address → Prop) (base : Address) (s : Cpu) : Prop where
  fit : base.toNat + (bytes l).length ≤ 2^64
  loaded : ∀ j < (bytes l).length, s.mem.read (base + BitVec.ofNat 64 j) = (bytes l)[j]!.toBitVec
  executable : ∀ j < (bytes l).length, let a := base + BitVec.ofNat 64 j
    canonical a = true ∧ exec a

variable {l : LinkLayout} {s t : Cpu} {base : Address} {exec : Address → Prop}

theorem Installed.retained (h : Installed l exec base s) {live : Address → Prop}
    (keep : Discv5.RecordBuild.Change.Retained live s.mem.read t.mem.read) (text : covers live base (bytes l).length) :
    Installed l exec base t :=
  ⟨h.fit,fun j hj => (keep _ (text j hj)).trans (h.loaded j hj),h.executable⟩

theorem Installed.fetch (h : Installed l exec base s)  {j : Nat} {op : Instr}
    (mem : decodeAt l j = some op) :
    let pc := base + BitVec.ofNat 64 j
    (∀ k < op.len, let a := pc + BitVec.ofNat 64 k
      canonical a = true ∧ exec a) ∧ decodeChunk (readInstruction s.mem pc op.len) = some op := by
  obtain ⟨_,_,fit,decoded⟩ := fetch_shape l mem
  refine ⟨?_,?_⟩
  · intro k hk
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.executable _ (by omega)
  · have data : readInstruction s.mem (base + BitVec.ofNat 64 j) op.len = atBytes l j op.len := by
      unfold readInstruction atBytes
      apply congrArg List.toArray
      apply List.map_congr_left
      intro k inside
      have hk := List.mem_range.mp inside
      rw [BitVec.add_assoc,← BitVec.ofNat_add,h.loaded _ (by omega)]
    rw [data,decoded]

end Discv5.Step.X86_64
