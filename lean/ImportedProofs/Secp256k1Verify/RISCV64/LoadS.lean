import ImportedProofs.Secp256k1Verify.RISCV64.RangeGrants
import ImportedProofs.Secp256k1Verify.RISCV64.LoadR

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.P256.ModPow.RISCV64 (Writable run)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.Kzg.FrFromDigest (digestWords)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Writable.replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def storedR (u : CPU) : CPU := run (storeScalar 0x220#64) u
def loadedS (u : CPU) : CPU := run (loadWords 19 32) (storedR u)
def sPrefixTrace (u : CPU) := observations (storeScalar 0x220#64) u ++ observations (loadWords 19 32) (storedR u)

structure LoadedS (s u v : CPU) : Prop where
  pc : v.pc = s.pc + 0x30e#64
  preserved : ∀ r : Reg, 14#5 ≠ r → 15#5 ≠ r → 16#5 ≠ r → 17#5 ≠ r → r ≠ 31#5 → v.reg r = u.reg r
  memory : v.mem = writeLimbs u.mem (u.reg 2 + 0x220#64) (comparisonWords u)
  scalar : comparisonWords v = digestWords v.mem (s.reg 12 + 32#64)

theorem Entry.read_s_stage {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (first : Replay (images s.pc) s pre u) (pc : u.pc = s.pc + 0x1d6#64)
    (sp : u.reg 2 = s.reg 2 - 944#64) (sig : u.reg 19 = s.reg 12) :
    Replay (images s.pc) u (sPrefixTrace u) (loadedS u) ∧ LoadedS s u (loadedS u) := by
  let mid := storedR u
  have store : StoredScalar 0x220#64 u mid := store_scalar_effect u 0x220#64
  have addr : mid.pc = s.pc + 0x1e6#64 := by rw [store.pc, pc, BitVec.add_assoc]; rfl
  have kept (r : Reg) : mid.reg r = u.reg r :=
    congrArg (fun regs => (CPU.mk 0 regs u.mem).reg r) store.registers
  have slot (off : Addr) : u.reg 2 + (0x220#64 + off) = (stack s).base + (1536#64 + off) := by
    rw [sp]
    change (s.reg 2 - 944#64) + (0x220#64 + off) = (s.reg 2 - 1936#64) + (1536#64 + off)
    bv_omega
  have saves := data_grants (ops := storeScalar 0x220#64) (s := u) (by
    rw [save_writes]
    intro access member
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨off, atOff, rfl⟩ := member
    rw [slot]
    let data := Writable.replay h.stackWrite first
    rcases atOff with eq | eq | eq | eq <;> subst off
    · simpa using data.window 1536 (by decide) (by change _ ≤ 1936; decide)
    · simpa using data.window 1544 (by decide) (by change _ ≤ 1936; decide)
    · simpa using data.window 1552 (by decide) (by change _ ≤ 1936; decide)
    · simpa using data.window 1560 (by decide) (by change _ ≤ 1936; decide))
  have storeCode : checkFragment (images s.pc) .verify 0x1d6 (storeScalar 0x220#64) = true := publish_sites.2.2.1
  have run1 := wrapper_replay storeCode pc (first.keeps_code h.loaded) (first.keeps_exec (h.executable .verify)) saves
  have through := first.append run1
  have ptr : mid.reg 19 = s.reg 12 := (kept 19).trans sig
  have layout (r : Reg) (h₁ : r ≠ 0#5) (h₂ : 19#5 ≠ r) (h₃ : r ≠ 31#5) :
      AES128GHASH.RV64.LoadRegs r 19 31 := ⟨h₁, by decide, h₂, by decide, h₃⟩
  have rd₀ := layout 17 (by decide) (by decide) (by decide)
  have rd₁ := layout 16 (by decide) (by decide) (by decide)
  have rd₂ := layout 15 (by decide) (by decide) (by decide)
  have rd₃ := layout 14 (by decide) (by decide) (by decide)
  have read := coordinate_effect 19 32 mid rd₀ rd₁ rd₂ rd₃
  have data := load_coordinate_grants mid 19 32 rd₀ rd₁ rd₂ rd₃ (by
    intro j fits
    simp only [ptr]
    have addr : s.reg 12 + BitVec.ofNat 64 (32 + j) = s.reg 12 + 32#64 + BitVec.ofNat 64 j := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have region : (signature s).Contains (s.reg 12 + BitVec.ofNat 64 (32 + j)) :=
      caller_region_contains_offset (signature s) h.signatureValid (32 + j) (by change _ < 64; omega)
    have allowed := h.signatureRead _ region
    exact through.keeps_access _ (by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, addr] using allowed))
  have code : checkFragment (images s.pc) .verify 0x1e6 (loadWords 19 32) = true := scalar_load_sites.2.1
  have run2 := wrapper_replay code addr (through.keeps_code h.loaded) (through.keeps_exec (h.executable .verify)) data
  refine ⟨run1.append run2, ⟨?_, ?_, read.memory.trans store.memory, ?_⟩⟩
  · rw [show (loadedS u).pc = _ from read.pc, addr, BitVec.add_assoc]
    rfl
  · intro r a b c d e
    exact (coordinate_keeps _ _ _ _ a b c d e).trans (kept r)
  · rw [show comparisonWords (loadedS u) = _ from read.limbs, ptr, show (loadedS u).mem = _ from read.memory]

end Discv5.Imported.Secp256k1Verify.RISCV64
