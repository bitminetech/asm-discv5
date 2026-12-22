import ImportedProofs.Secp256k1Sign.DatagramEmptyRegionsX86_64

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

open Discv5.PacketDecode.X86_64 (Program packetRegion nodeIdRegion returnRegion
  headerRegion stackRegion DatagramLoader)
open Crypto.AES128CTR.X86_64 (literalRegion)


theorem apart {r s : Region} (sep : r.base.toNat + r.bytes ≤ s.base.toNat ∨
    s.base.toNat + s.bytes ≤ r.base.toNat) : r.Disjoint s := by
  rintro x ⟨⟨a,b⟩,⟨c,d⟩⟩
  omega

theorem child_safe (q : Address) (x : child.executable q) : ¬child.writable q := by
  intro w
  have := (executable_range x).1
  have := owned w
  omega

theorem loader {v : Cpu} (h : Mounted v) : DatagramLoader decoder child v input.inbound := by
  refine ⟨h.forward,linked,h.resident.images,?_,?_,?_,?_,?_,?_,apart (by decide +kernel),
    apart (by decide +kernel),?_,fun _ e => Or.inl e,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,h.resident.protocol⟩
  · unfold Region.Valid;decide +kernel
  · unfold Region.Valid;decide +kernel
  · unfold Region.Valid;decide +kernel
  · intro j hj
    change j ≤ 6328 + 168 at hj
    apply canonical_low
    change (BitVec.ofNat 64 0x236280 + BitVec.ofNat 64 j).toNat < _
    rw [index (by omega)]
    omega
  · unfold Region.Valid;decide +kernel
  · unfold Region.Valid;decide +kernel
  · intro k
    refine ⟨?_,child_safe⟩
    intro j hj
    have e : decoder.executable (k.address decoder.ctr + BitVec.ofNat 64 j) :=
      .inr (.inr (.inr ⟨k,j,hj,rfl⟩))
    exact ⟨canonical_low _ (lt_trans (exec_range e).2.1 (by decide)),Or.inl e⟩
  · rw [h.scope]
    intro q seen
    refine ⟨canonical_low q ?_,seen⟩
    rcases seen with a|a
    · exact lt_trans (shared a).1 (by decide)
    · have := owned a
      omega
  · rw [h.scope]
    intro q w
    have := owned w
    exact ⟨canonical_low q (by omega),w⟩
  · rw [h.scope]
    exact ⟨fun _ r => r,fun _ w => w,fun _ x => .inl (.inr (.inr (.inr (.inr (.inr x)))))⟩
  · rw [h.scope]
    exact fun _ r => (shared r).2
  · exact apart (by rw [stackRegion,headerRegion,h.top,h.out];decide +kernel)
  · rw [h.top];decide
  · rw [h.top];decide
  · rw [h.top];decide
  · rw [h.top];decide +kernel
  · rw [h.link];decide +kernel
  · exact Or.inr h.link
  · rw [h.link]
    intro e
    exact (by decide : ¬((0x234414#64).toNat < 0x2314f0 ∨
      0x236280 ≤ (0x234414#64).toNat)) (exec_range e).2.2
  · rw [packetRegion,h.src];unfold Region.Valid;decide +kernel
  · rw [nodeIdRegion,h.node];unfold Region.Valid;decide +kernel
  · rw [headerRegion,h.out];unfold Region.Valid;decide +kernel

end Discv5.OnDatagram.X86_64.Example
