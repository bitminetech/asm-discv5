import ImportedProofs.Discv5ReseedRISCV64.ByteList

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry outputBacking)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

structure MessageMemory (s : CPU) (mem : Memory) : Prop where
  size : mem.read64 (frame s + 112#64) = 88#64
  offset : mem.read64 (frame s + 120#64) = 24#64
  count : mem.read64 (frame s + 128#64) = 64#64
  keyBytes : ∀ i : Fin 32, mem.read8 (frame s + BitVec.ofNat 64 (136 + i.val)) =
    s.mem.read8 (s.reg 10 + BitVec.ofNat 64 (112 + i.val))
  entropyBytes : ∀ i : Fin 32, mem.read8 (frame s + BitVec.ofNat 64 (168 + i.val)) =
    s.mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val)

theorem exact_postCopy {layout : TranslatedMemory} {p : CopyLayout} {base : Addr}
    {m out : RegisterMachine} {s entered : CPU} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base m) (call : Call base m out events)
    (view : VirtualState layout m entered)
    (before : entered.mem = setupMemory s) (keySeparate : initialStackSeparate s)
    (source : Discv5.Copy.RISCV64.sourcePointer m = s.reg 11)
    (dst : Discv5.Copy.RISCV64.pointer m = copyOutput s)
    (count : (Discv5.Copy.RISCV64.output m).size = 32)
    (stableEntropy : ∀ i : Fin 32, entered.mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val) =
      s.mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val))
    (mapping : ∀ a, p.physical a = layout.backing a)
    (srcRead : ∀ i : Fin 32, layout.observed (s.reg 11 + BitVec.ofNat 64 i.val))
    (dstWrite : ∀ i : Fin 32, layout.observed (copyOutput s + BitVec.ofNat 64 i.val))
    (apart : ∀ j < 168, ¬outputBacking p m (layout.backing (frame s + BitVec.ofNat 64 j)).toNat) :
    MessageMemory s (projectedMemory layout out entered.mem) := by
  have kept (off : Nat) (small : off < 168) :
      (projectedMemory layout out entered.mem).read8 (frame s + BitVec.ofNat 64 off) =
        (setupMemory s).read8 (frame s + BitVec.ofNat 64 off) :=
    (copy_preserved_cell entry call view _ (apart off small)).trans
      (congrArg (fun mem : Memory => mem.read8 _) before)
  have header (off : Nat) (v : Addr)
      (atHeader : (off,v) ∈ ([(112,88),(120,24),(128,64)] : List (Nat × Addr)))
      (bound : off + 8 ≤ 168) :
      (projectedMemory layout out entered.mem).read64 (frame s + BitVec.ofNat 64 off) = v := by
    refine (read64_of_bytes _ _ (setupMemory s) ?_).trans (header_slot keySeparate atHeader)
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept (off + i.val) (by have := i.isLt; omega)
  refine ⟨header 112 _ (by decide) (by decide), header 120 _ (by decide) (by decide),
    header 128 _ (by decide) (by decide), ?_, ?_⟩
  · intro i
    exact (kept (136 + i.val) (by have := i.isLt; omega)).trans (exact_key_bytes s keySeparate i)
  · intro i
    have bounds : i.val < (Discv5.Copy.RISCV64.output m).size := count.symm ▸ i.isLt
    have result := copy_output_cell entry call view mapping i.val bounds
      (by simpa only [dst] using dstWrite i) (by simpa only [source] using srcRead i)
    rw [dst, source] at result
    change (projectedMemory layout out entered.mem).read8
      ((frame s + 168#64) + BitVec.ofNat 64 i.val) = _ at result
    rw [BitVec.add_assoc, show 168#64 = BitVec.ofNat 64 168 from rfl, ← BitVec.ofNat_add] at result
    exact result.trans (stableEntropy i)

end Discv5.Reseed.RISCV64
