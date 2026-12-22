import ImportedProofs.Secp256k1Sign.DatagramEmptyRightsX86_64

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

variable {t u : Cpu} {xs ys : List Observation}
  (a : CopiedPacket .linuxNode buffers input grants grants cpu t u xs ys)

  (land : Landing decoder .linuxNode cpu.rip (cpu.regs.rsp-64+8) buffers input
    (toDecoder .linuxNode u))

theorem push : Push authority (cpu.regs.rsp-56) := by
  intro j hj
  have w := rights.pushed j hj
  exact ⟨canonical_scope _ (.inr w),w⟩

include a in
theorem front : FrontGrants authority .linuxNode cpu t u := by
  have c := a.fields
  exact ⟨fun _ x w => Nat.not_lt_of_ge x.1 w,push,allowed rfl c.enter rfl,
    allowed rfl c.test c.read,fun eq => ((transfer a.first).2.2.2.2 eq).elim,
    allowed rfl c.stage ⟨c.ctx,c.event⟩,allowed rfl c.decode c.scratch⟩

theorem code : Installed .linuxNode authority.executable cpu.rip cpu := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro j hj
    have size : j < 223 := hj
    have addr := high j size
    change ram.read (cpu.rip + BitVec.ofNat 64 j) = _
    rw [placed _ (by omega) (by omega)]
    simp only [contents,addr,Nat.add_sub_cancel_left,
      if_neg (show ¬0x234390+j < 1048576 by omega),
      if_neg (show ¬0x236280+6328 ≤ 0x234390+j by omega),
      if_neg (show ¬0x236280 ≤ 0x234390+j by omega),
      if_pos (show 0x234390 ≤ 0x234390+j by omega)]
  · intro j hj
    have addr := high j hj
    have size : j < 223 := hj
    have e : scope.shared (cpu.rip + BitVec.ofNat 64 j) := by
      change 1048576 ≤ (cpu.rip + BitVec.ofNat 64 j).toNat ∧
        (cpu.rip + BitVec.ofNat 64 j).toNat < 0x400000
      omega
    exact ⟨canonical_scope _ (.inl e),e⟩

theorem endpoint : TextApart .linuxNode cpu.rip (buffers.scratch+32) 32 := by
  intro j hj k hk eq
  have high := high j hj
  rw [eq] at high
  change (BitVec.ofNat 64 0x60020 + BitVec.ofNat 64 k).toNat = _ at high
  rw [index (by omega)] at high
  omega

open Discv5.IDVerify.X86_64.CallerABI (returnPC)

theorem targetOK : canonical (returnPC cpu) = true := by
  have ret : returnPC cpu = 0x300000 := by
    change ram.readSize .q cpu.regs.rsp = _
    rw [byteView_read64]
    have h : ∀ j : Fin 8, let q := cpu.regs.rsp + BitVec.ofNat 64 j.val
        q.toNat < 1048576 ∧ contents q = Action.littleByte 0x300000 j.val := by decide +kernel
    exact read64_from_bytes _ _ _ fun j => (stored_low (h j).1).trans (h j).2
  rw [ret];decide +kernel

end Discv5.OnDatagram.X86_64.Example
