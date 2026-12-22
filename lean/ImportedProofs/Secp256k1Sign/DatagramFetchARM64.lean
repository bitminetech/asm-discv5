import ImportedProofs.Secp256k1Sign.DatagramBlocksARM64
import ImportedProofs.Secp256k1Sign.RecordChangeRetain

namespace Discv5.OnDatagram.ARM64

open Arm64
open Discv5.Baseline (Address)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.RecordBuild.Change (Retained covers)

set_option maxHeartbeats 41000000
set_option maxRecDepth 52000

def wordAt (l : LinkLayout) (i : Nat) : BitVec 32 :=
  (((bytes l)[i+3]!.toBitVec ++ (bytes l)[i+2]!.toBitVec) ++ (bytes l)[i+1]!.toBitVec) ++ (bytes l)[i]!.toBitVec

theorem fetch_shape (l : LinkLayout) (b : Block) {j : Nat} {op : Instr} (mem : (j,op) ∈ located l b) :
    j % 4 = 0 ∧ j+4 ≤ (bytes l).length ∧ Arm64.decode (wordAt l j) = some op := by
  have all : (order.flatMap (located l)).all (fun pair => decide
      (pair.1 % 4 = 0 ∧ pair.1 + 4 ≤ (bytes l).length ∧ Arm64.decode (wordAt l pair.1) = some pair.2)) =
      true := by cases l <;> decide +kernel
  have inside := all_blocks b
  exact of_decide_eq_true (List.all_eq_true.mp all (j,op) (List.mem_flatMap.mpr ⟨b,inside,mem⟩))

structure Installed (l : LinkLayout) (base : Address) (s : State) : Prop where
  fit : base.toNat + (bytes l).length ≤ 2^64
  aligned : base.toNat % 4 = 0
  loaded : ∀ j < (bytes l).length, s.mem.read8 (base + BitVec.ofNat 64 j) = (bytes l)[j]!.toBitVec
  executable : s.mem.canExec base (bytes l).length = true

variable {l : LinkLayout} {s t : State} {base : Address}

theorem Installed.retained (h : Installed l base s) {live : Address → Prop}
    (perm : ∀ a, t.mem.perm a = s.mem.perm a) (keep : Retained live s.mem.read8 t.mem.read8)
    (text : covers live base (bytes l).length) : Installed l base t := by
  refine ⟨h.fit,h.aligned,fun j hj => (keep _ (text j hj)).trans (h.loaded j hj),?_⟩
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro j hj
  rw [perm]
  exact (allPerm_true_iff _ (·.x) _ _).mp h.executable _ hj

theorem Installed.fetch (h : Installed l base s) (b : Block) {j : Nat} {op : Instr}
    (mem : (j,op) ∈ located l b) :
    let pc := base + BitVec.ofNat 64 j
    pc.toNat % 4 = 0 ∧ s.mem.canExec pc 4 = true ∧ Arm64.decode (s.mem.read32 pc) = some op := by
  obtain ⟨even,fit,decoded⟩ := fetch_shape l b mem
  have bound := h.fit
  have align := h.aligned
  refine ⟨?_,?_,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + j < 2^64 by omega)]
    omega
  · apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro k hk
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (allPerm_true_iff _ (·.x) _ _).mp h.executable _ (by omega)
  · have cell (k : Nat) (small : k < 4) :
        s.mem.read8 (base + BitVec.ofNat 64 j + BitVec.ofNat 64 k) = (bytes l)[j+k]!.toBitVec := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact h.loaded _ (by omega)
    have word : s.mem.read32 (base + BitVec.ofNat 64 j) = wordAt l j :=
      congrArg₂ BitVec.append (congrArg₂ BitVec.append
        (congrArg₂ BitVec.append (cell 3 (by decide)) (cell 2 (by decide)))
        (cell 1 (by decide))) (cell 0 (by decide))
    rw [word,decoded]

end Discv5.OnDatagram.ARM64
