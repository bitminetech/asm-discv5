import ImportedProofs.Secp256k1Sign.DatagramEmptyFrontX86_64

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

def quiet (s : Crypto.Baseline.BorrowScope) : Crypto.X86_64.Environment s where
  memory _ c := c.mem
  event _ _ := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

def schedule := quiet land.entry.call.scope

open Discv5.PacketDecode.X86_64 (stackRegion headerRegion)

theorem proceed : Continuation land (schedule land) 0 := by
  refine ⟨⟨by unfold Region.Valid;decide +kernel,?_⟩,fun _ _ _ _ => rfl,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · exact apart (by rw [stackRegion,land.entry.stack];decide +kernel)
  · intro k;cases k <;> decide +kernel
  · intro j hj k hk eq
    have h := congrArg BitVec.toNat eq
    change (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 j).toNat =
      (BitVec.ofNat 64 0xe0008 + BitVec.ofNat 64 k).toNat at h
    rw [index (by omega),index (by omega)] at h
    omega

theorem frozen {q : Address} (hi : 0xe0008 ≤ q.toNat) : Frozen land (schedule land) q := by
  refine ⟨?_,fun _ _ => rfl⟩
  change ¬ ((headerRegion (toDecoder .linuxNode u)).Contains q ∨
    (stackRegion (toDecoder .linuxNode u)).Contains q)
  rw [headerRegion,stackRegion,land.entry.header,land.entry.stack]
  change ¬ ((0x60088 ≤ q.toNat ∧ q.toNat < 0x60088+1064) ∨
    (0xdf618 ≤ q.toNat ∧ q.toNat < 0xe0008))
  omega

include a in
theorem route : RouteAccess authority cpu t u land (schedule land) 0 := by
  have go := proceed land
  refine ⟨go,front a,hit,code,endpoint,?_,?_,?_,targetOK,?_,fun _ _ _ h => (h empty).elim,
    push,?_,?_⟩
  · exact fun _ _ k hk => (Nat.not_lt_zero k hk).elim
  · intro j hj
    apply frozen
    rw [high j hj]
    omega
  · intro j hj
    have hi : 0xe0008 ≤ (savedBase cpu + BitVec.ofNat 64 j).toNat := by
      change 0xe0008 ≤ (BitVec.ofNat 64 0xe0018 + BitVec.ofNat 64 j).toNat
      rw [index (by omega)]
      omega
    refine ⟨?_,frozen land hi,?_⟩
    · intro p hp eq
      have bound := low (Or.inr hp)
      change savedBase cpu + BitVec.ofNat 64 j = p at eq
      rw [eq] at hi
      omega
    · intro k hk eq
      rw [eq] at hi
      change 0xe0008 ≤ (BitVec.ofNat 64 0x61560 + BitVec.ofNat 64 k).toNat at hi
      rw [index (by omega)] at hi
      omega
  · intro es v h
    exact allowed rfl ((go.route h).fields go).test trivial
  · intro es v h miss
    have last := ((go.route h).fields go).last
    rw [nextBlock,miss] at last
    exact allowed (b := .exit) rfl last last.top
  · intro es v h msg arrival
    cases empty.symm.trans arrival.selected

end Discv5.OnDatagram.X86_64.Example
