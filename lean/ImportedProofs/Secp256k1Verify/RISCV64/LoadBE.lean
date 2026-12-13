import ImportedProofs.Secp256k1Verify.RISCV64.Replay
import Proofs.KzgFrFromDigest.Encoding
import Proofs.AES128GHASH.RISCV64.LoadBE
import Proofs.ModularAdd.RISCVReplay
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Discv5.Imported.Secp256k1Verify.RISCV64

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrFromDigest (digestWords decodeWord scalar_load_word)
open Crypto.AES128CTR.RISCV64 (runDecoded run_append run_keeps_register)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.ModPow.RISCV64 (run)
open AES128GHASH.RV64 (loadBE loadStart loadSuffix LoadRegs read_be_effect)
open Crypto.RISCV64.Linked (checkFragment)

def loadCoordinate (src : Reg) (off : Nat) :=
  loadBE 17 src 31 (BitVec.ofNat 64 off) ++ loadBE 16 src 31 (BitVec.ofNat 64 (off + 8)) ++
  loadBE 15 src 31 (BitVec.ofNat 64 (off + 16)) ++ loadBE 14 src 31 (BitVec.ofNat 64 (off + 24))

def loadWords (src : Reg) (off : Nat) : List Op := (loadCoordinate src off).map .core

set_option maxHeartbeats 20000000 in
theorem scalar_load_sites :
    checkFragment (images 0) .verify 0x56 (loadWords 19 0) = true ∧
    checkFragment (images 0) .verify 0x1e6 (loadWords 19 32) = true ∧
    checkFragment (images 0) .verify 0x37e (loadWords 18 0) = true := by
  decide +kernel

private theorem read_transport (code : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    run (code.map .core) s = runDecoded code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change run (tail.map .core) (op.step s) = runDecoded tail (op.step s)
    exact ih _

private theorem wordEffect (s : CPU) (dest src : Reg) (off : Addr) (layout : LoadRegs dest src 31) :
    let out := runDecoded (loadBE dest src 31 off) s
    out.reg dest = decodeWord s.mem (s.reg src + off) ∧ out.reg src = s.reg src ∧
      out.mem = s.mem ∧ out.pc = s.pc + 74#64 := by
  obtain ⟨word, address, memory, pc⟩ := read_be_effect s dest src 31 off layout 7
  exact ⟨word.trans (scalar_load_word _ _), address, memory, pc⟩

private theorem wordKeeps (s : CPU) (dest src reg : Reg) (off : Addr)
    (apart : dest ≠ reg) (temporary : reg ≠ 31#5) :
    (runDecoded (loadBE dest src 31 off) s).reg reg = s.reg reg := by
  apply run_keeps_register
  have targets : (loadBE dest src 31 off).map Crypto.AES128CTR.RISCV64.Op.registerTarget =
      some dest :: (List.replicate 7 [some dest, some 31#5, some dest]).flatten := rfl
  intro op present equal
  have member : some reg ∈ (loadBE dest src 31 off).map Crypto.AES128CTR.RISCV64.Op.registerTarget :=
    List.mem_map.mpr ⟨op, present, equal⟩
  rw [targets] at member
  simp (config := {decide := true}) [List.replicate_succ, Ne.symm apart, temporary] at member

structure CoordinateEffect (src : Reg) (off : Nat) (s t : CPU) : Prop where
  limbs : (⟨t.reg 14#5, t.reg 15#5, t.reg 16#5, t.reg 17#5⟩ : Words) =
    digestWords s.mem (s.reg src + BitVec.ofNat 64 off)
  pointer : t.reg src = s.reg src
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 296#64

theorem coordinate_effect (src : Reg) (off : Nat) (s : CPU)
    (aLayout : LoadRegs 17 src 31) (bLayout : LoadRegs 16 src 31)
    (cLayout : LoadRegs 15 src 31) (tLayout : LoadRegs 14 src 31) :
    CoordinateEffect src off s (run (loadWords src off) s) := by
  rw [loadWords, read_transport]
  let start := BitVec.ofNat 64 off
  let a := runDecoded (loadBE 17 src 31 start) s
  let b := runDecoded (loadBE 16 src 31 (BitVec.ofNat 64 (off + 8))) a
  let c := runDecoded (loadBE 15 src 31 (BitVec.ofNat 64 (off + 16))) b
  let t := runDecoded (loadBE 14 src 31 (BitVec.ofNat 64 (off + 24))) c
  have aEffect := wordEffect s 17 src start aLayout
  have bEffect := wordEffect a 16 src (BitVec.ofNat 64 (off + 8)) bLayout
  have cEffect := wordEffect b 15 src (BitVec.ofNat 64 (off + 16)) cLayout
  have tEffect := wordEffect c 14 src (BitVec.ofNat 64 (off + 24)) tLayout
  have aSource : a.reg src = s.reg src := aEffect.2.1
  have bSource : b.reg src = s.reg src := bEffect.2.1.trans aSource
  have cSource : c.reg src = s.reg src := cEffect.2.1.trans bSource
  have aMemory : a.mem = s.mem := aEffect.2.2.1
  have bMemory : b.mem = s.mem := bEffect.2.2.1.trans aMemory
  have cMemory : c.mem = s.mem := cEffect.2.2.1.trans bMemory
  have first : t.reg 17#5 = decodeWord s.mem (s.reg src + start) :=
    (wordKeeps c 14 src 17 _ (by decide) (by decide)).trans
      ((wordKeeps b 15 src 17 _ (by decide) (by decide)).trans
        ((wordKeeps a 16 src 17 _ (by decide) (by decide)).trans aEffect.1))
  have second : t.reg 16#5 = decodeWord s.mem (s.reg src + start + 8#64) := by
    calc
      t.reg 16#5 = c.reg 16#5 := wordKeeps c 14 src 16 _ (by decide) (by decide)
      _ = b.reg 16#5 := wordKeeps b 15 src 16 _ (by decide) (by decide)
      _ = decodeWord a.mem (a.reg src + BitVec.ofNat 64 (off + 8)) := bEffect.1
      _ = _ := by rw [aMemory, aSource, BitVec.ofNat_add, ← BitVec.add_assoc]
  have third : t.reg 15#5 = decodeWord s.mem (s.reg src + start + 16#64) := by
    calc
      t.reg 15#5 = c.reg 15#5 := wordKeeps c 14 src 15 _ (by decide) (by decide)
      _ = decodeWord b.mem (b.reg src + BitVec.ofNat 64 (off + 16)) := cEffect.1
      _ = _ := by rw [bMemory, bSource, BitVec.ofNat_add, ← BitVec.add_assoc]
  have fourth : t.reg 14#5 = decodeWord s.mem (s.reg src + start + 24#64) := by
    calc
      t.reg 14#5 = decodeWord c.mem (c.reg src + BitVec.ofNat 64 (off + 24)) := tEffect.1
      _ = _ := by rw [cMemory, cSource, BitVec.ofNat_add, ← BitVec.add_assoc]
  simp only [loadCoordinate, run_append]
  change CoordinateEffect src off s t
  refine ⟨?_, tEffect.2.1.trans cSource, tEffect.2.2.1.trans cMemory, ?_⟩
  · simp only [digestWords, first, second, third, fourth, start]
  · rw [show t.pc = c.pc + 74#64 from tEffect.2.2.2, show c.pc = b.pc + 74#64 from cEffect.2.2.2,
      show b.pc = a.pc + 74#64 from bEffect.2.2.2, show a.pc = s.pc + 74#64 from aEffect.2.2.2]
    simp only [BitVec.add_assoc]
    rfl

theorem coordinate_keeps (src : Reg) (off : Nat) (s : CPU) (reg : Reg) (not14 : 14#5 ≠ reg)
    (not15 : 15#5 ≠ reg) (not16 : 16#5 ≠ reg) (not17 : 17#5 ≠ reg) (temporary : reg ≠ 31#5) :
    (run (loadWords src off) s).reg reg = s.reg reg := by
  rw [loadWords, read_transport]
  simp only [loadCoordinate, run_append]
  rw [wordKeeps _ 14 src reg _ not14 temporary, wordKeeps _ 15 src reg _ not15 temporary,
    wordKeeps _ 16 src reg _ not16 temporary, wordKeeps _ 17 src reg _ not17 temporary]

end Discv5.Imported.Secp256k1Verify.RISCV64
