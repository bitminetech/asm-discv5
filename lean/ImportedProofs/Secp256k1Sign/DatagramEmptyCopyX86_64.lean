import ImportedProofs.Secp256k1Sign.DatagramEmptyDataX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

variable {m : Mem}

theorem Resident.move (r : Resident m) : Copy.X86_64.ImageLoaded 0x230410 m := by
  unfold Copy.X86_64.ImageLoaded Copy.X86_64.memoryImage
  let f := fun j : Nat => UInt8.ofBitVec (contents (0x230410#64 + BitVec.ofNat 64 j))
  refine Eq.trans (b := (List.range Copy.Image.x86_64.length).map f) ?_ (by unfold f;decide +kernel)
  apply List.map_congr_left
  intro j hj
  apply congrArg UInt8.ofBitVec
  have bound : j < 9 := List.mem_range.mp hj
  have h := index (b := 0x230410) (j := j) (by omega)
  change (0x230410#64 + BitVec.ofNat 64 j).toNat = _ at h
  exact r (0x230410#64 + BitVec.ofNat 64 j) (by omega) (by omega)

def grants : Grants :=
  ⟨fun q => 1048576 ≤ q.toNat,fun _ => True,fun q => q.toNat < 1048576⟩

theorem canonical_low (q : Address) (h : q.toNat < 2^47) : canonical q = true := by
  have z : q >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h
  rw [canonical,z]
  decide

open Copy.X86_64 (code destination stack continuation)
open Discv5.Baseline (Region)

theorem separate {r s : Discv5.Baseline.Region}
    (low : s.base.toNat + s.size ≤ r.base.toNat) : r.Disjoint s := by
  rintro q ⟨a,b⟩ ⟨c,d⟩
  omega

theorem Resident.entry {s : Cpu} (r : Resident s.mem)
    (pc : s.rip = 0x230410) (live : s.ms = none) (df : s.flags.df = false)
    (sp : s.regs.rsp = 0xe0008) (back : 0x234390 ≤ (continuation s).toNat ∧
      (continuation s).toNat < 0x234490)
    (dst : s.regs.rdi.toNat + s.regs.rdx.toNat ≤ 0x70000)
    (src : 0x90000 ≤ s.regs.rsi.toNat ∧ s.regs.rsi.toNat + s.regs.rdx.toNat < 0x91000) :
    Entry grants s := by
  have image : code s = ⟨0x230410,9⟩ := by rw [code,pc];rfl
  have ret : stack s = ⟨0xe0008,8⟩ := by rw [stack,sp]
  refine ⟨by rw [pc];exact r.move,live,df,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun _ _ => trivial,fun _ _ => trivial,?_⟩
  · rw [image];unfold Discv5.Baseline.Region.Valid;decide
  · exact le_trans src.2.le (by decide)
  · exact le_trans dst (by decide)
  · rw [ret];unfold Discv5.Baseline.Region.Valid;decide
  · exact separate (dst.trans (le_trans (by decide) src.1))
  · rw [image];exact separate (dst.trans (by decide))
  · rw [ret];exact separate (dst.trans (by decide))
  · rw [sp];decide
  · apply canonical_low;omega
  · rw [image]
    change ¬ (0x230410 ≤ (continuation s).toNat ∧ (continuation s).toNat < 0x230410+9)
    omega
  · exact le_trans (by decide) back.1
  · rw [image]
    exact fun _ hit => le_trans (by decide) hit.1
  · intro q hit
    exact lt_of_lt_of_le hit.2 (le_trans dst (by decide))

end Discv5.OnDatagram.X86_64.Example
