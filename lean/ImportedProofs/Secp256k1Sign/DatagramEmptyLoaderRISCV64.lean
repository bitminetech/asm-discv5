import ImportedProofs.Secp256k1Sign.DatagramEmptyImagesRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

open Discv5.PacketDecode.RISCV64 (scope inputBuffer nodeIdBuffer headerBuffer stackBuffer
  imageRegion protocolRegion ctrRegion constantRegion linkedAddress ctrAddress literalAddress
  fetchExtent protocolBytes Readable Writable WrapperLoaded DatagramLoader)
open Discv5.MessageDecrypt.RISCV64 (childView child_executable child_code_readonly child_scoped)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (CtrCodeLoaded CtrLiteralsLoaded)

variable {s : CPU} {m : RegisterMachine}

theorem Mounted.loader (a : Mounted s) (h : Running runtime m s) :
    DatagramLoader .node (childView loan s) input.inbound := by
  refine ⟨a.wrapper,execute h (r := imageRegion .node) (by unfold Region.Valid;decide +kernel)
    (fun _ q => .inl q),?_,readable h (by unfold Region.Valid;decide +kernel)
      (fun _ q => .inl (.inr (.inr (.inl q)))),a.ctr h,a.constants h,
    fun k => execute h (ctr_bounds k).1 (fun _ q => .inr (.inr (.inr ⟨k,q⟩))),
    readable h (by unfold Region.Valid;decide +kernel) (fun _ q => .inl (.inr (.inr (.inr (.inl q))))),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have known : ∀ i : Fin protocolBytes.length,
        let q := PacketDecode.RISCV64.literalAddress .node + BitVec.ofNat 64 i.val
        (0x40000 ≤ q.toNat ∧ q.toNat < 0x50000) ∧ contents q = protocolBytes[i] := by decide +kernel
    exact fun i => (a.image _ (known i).1).trans (known i).2
  · change 2640 ≤ (s.reg 2).toNat
    rw [a.top];decide
  · change (s.reg 2).toNat % 16 = 0
    rw [a.top];decide
  · intro k hk
    change (s.reg k).toNat % 8 = 0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> simp only [a.src,a.node,a.out] <;> decide
  · change (s.reg 1).toNat % 2 = 0
    rw [a.link];decide
  · change ¬PacketDecode.RISCV64.executable .node (s.reg 1)
    rw [a.link]
    intro x
    rcases x with w|c|l|⟨k,t⟩
    · exact absurd w (by unfold Region.Contains;decide +kernel)
    · exact absurd c (by unfold Discv5.Baseline.Region.Contains;decide +kernel)
    · exact absurd l (by unfold Discv5.Baseline.Region.Contains;decide +kernel)
    · have b := (ctr_bounds k).2.1
      have f := t.1
      change (ctrRegion .node k).base.toNat ≤ 0x44cf2 at f
      omega
  · change Readable _ (inputBuffer s _)
    unfold inputBuffer
    rw [a.src]
    exact readable h (by unfold Region.Valid;decide +kernel) (fun _ q => .inl (.inl q))
  · change Readable _ (nodeIdBuffer s)
    unfold nodeIdBuffer
    rw [a.node]
    exact readable h (by unfold Region.Valid;decide +kernel) (fun _ q => .inl (.inr (.inl q)))
  · change Writable _ (headerBuffer s)
    unfold headerBuffer
    rw [a.out]
    exact writeable h (by unfold Region.Valid;decide +kernel) (fun _ q => .inl q)
  · change Writable _ (stackBuffer s)
    unfold stackBuffer
    rw [a.top]
    exact writeable h (by unfold Region.Valid;decide +kernel) (fun _ q => .inr q)
  · change ∀ q, (scope .node s input.inbound.size).exclusive q → ¬(scope .node s input.inbound.size).shared q
    rw [a.loan_eq]
    exact separate
  · change (headerBuffer s).Disjoint (stackBuffer s)
    unfold headerBuffer stackBuffer Region.Disjoint
    rw [a.out,a.top]
    intro p hp
    change (0x60088 ≤ p.toNat ∧ p.toNat < 0x60088+1064) ∧
      (0xe0000-2640 ≤ p.toNat ∧ p.toNat < 0xe0000) at hp
    omega

end Discv5.OnDatagram.RISCV64.Example
