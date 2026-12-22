import ImportedProofs.Secp256k1Sign.DatagramEmptyMemoryRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

open Discv5.LogDistance.RISCV64 (encodingAt Encoding)

theorem encoding {m : Memory} {a : Addr} {bs : List (BitVec 8)} {i : Nat} {e : Encoding}
    (h : encodingAt bs i = some e)
    (read : ∀ k < 4, bs[i+k]? = some (m.read8 (a + BitVec.ofNat 64 k))) :
    instructionBits m a = e.fetchResult := by
  have lo := read 0 (by decide)
  rw [Nat.add_zero] at lo
  simp only [encodingAt,read 1 (by decide),lo,read 2 (by decide),read 3 (by decide),
    Option.bind_eq_bind,Option.bind_some] at h
  change (if Functions.isRVC (m.read16 a) then some (Encoding.compressed (m.read16 a)) else
    some (Encoding.base ((m.read8 (a+3#64) ++ m.read8 (a+2#64)) ++ m.read16 a))) = some e at h
  split at h <;> cases h
  · next hit => simp only [instructionBits,hit,if_true, Encoding.fetchResult]
  · next hit =>
    rw [instructionBits, if_neg hit]
    simp only [Encoding.fetchResult,Arm64.Memory.read32,Arm64.Memory.read16]
    rw [BitVec.append_assoc]
    rfl

theorem addr (i : Nat) (bound : i < 224) :
    (cpu.pc + BitVec.ofNat 64 i).toNat = 0x44c70 + i := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  change (0x44c70 + i % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem code (i : Nat) (bound : i < 224) :
    (cpu.mem.perm (cpu.pc + BitVec.ofNat 64 i)).x = true := by
  apply text
  unfold executable
  rw [addr _ bound]
  omega

theorem byte (i : Nat) (bound : i < 224) :
    ((bytes .linuxNode).map UInt8.toBitVec)[i]? =
      some (cpu.mem.read8 (cpu.pc + BitVec.ofNat 64 i)) := by
  have len : (bytes .linuxNode).length = 224 := by decide +kernel
  rw [cpu_byte _ (by unfold total;rw [addr _ bound];omega)]
  simp only [contents,addr i bound,if_neg (show ¬(0x44c70 + i < 0x40000 ∨ 0x50000 ≤ 0x44c70 + i) by omega),
    if_neg (show ¬0x469d0+6266 ≤ 0x44c70 + i by omega),
    if_neg (show ¬0x469d0 ≤ 0x44c70 + i by omega),if_pos (show 0x44c70 ≤ 0x44c70 + i by omega),
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem (show i < (bytes .linuxNode).length by omega)]
  rfl

open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (subExec WrapperFetchPermission)
open Crypto.ARM64.Imported (allPerm_true_iff)

theorem instruction {site : Site} (atSite : site ∈ sites .linuxNode) :
    let a := cpu.pc + BitVec.ofNat 64 site.offset
    a.toNat % 2 = 0 ∧ WrapperFetchPermission {cpu with pc := a} ∧
      instructionBits cpu.mem a = site.encoding.fetchResult := by
  have valid : ∀ site ∈ sites .linuxNode, site.offset % 2 = 0 ∧ site.offset + 4 ≤ 224 := by
    decide +kernel
  obtain ⟨even,bound⟩ := valid site atSite
  let a := cpu.pc + BitVec.ofNat 64 site.offset
  have exec : cpu.mem.canExec a 4 = true := by
    apply (allPerm_true_iff cpu.mem (·.x) a 4).mpr
    intro i hi
    unfold a
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact code _ (by omega)
  refine ⟨?_,⟨fun _ => exec,?_,?_⟩,?_⟩
  · rw [addr _ (by omega)]
    omega
  · intro _
    change cpu.mem.canExec a 2 = true
    simpa using subExec cpu.mem a exec 0 (by decide)
  · intro _ _
    exact subExec cpu.mem a exec 2 (by decide)
  · apply encoding (encoding_at atSite)
    intro k hk
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact byte _ (by omega)


theorem installed : Installed .linuxNode cpu.pc cpu := by
  refine ⟨?_,fun _ h => instruction h⟩
  intro j bound
  exact code j bound

def runtime : Runtime flat ordinary :=
  ⟨.linuxNode,cpu,entered,platform,by intro e;cases e <;> rfl,ordinary,fun _ => none⟩

theorem admission : Admitted runtime := by
  refine ⟨initial,installed,?_⟩
  change ∀ a ∈ Segment.operands cpu .entry, a.permitted cpu.mem = true
  decide +kernel

end Discv5.OnDatagram.RISCV64.Example
