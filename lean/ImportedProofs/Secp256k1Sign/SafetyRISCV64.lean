import ImportedProofs.Secp256k1Sign.EffectsRISCV64

namespace Discv5.IDSign.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform SamePermission KeepsEager
  NativeEffects applyPeer PeerLocalPath VirtualState)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {entered m previous final : RegisterMachine} {s domain challenge ephemeral before prior : CPU}
    {scope : BorrowScope}


open Crypto.HMACSHA256.RISCV64 (within_scope)
open Discv5.Reseed.RISCV64 (nativeObservation)
open Discv5.IDVerify.RISCV64 (observation_disjoint)
open Discv5.Copy.RISCV64 (Placement)

variable {schedule : MemorySchedule scope.protected} {trace : List Access}
  {cost : Nat} {done : RegisterMachine} {after : CPU}
  {p : Placement}

theorem Execution.within
    (h : Execution layout ordinary linked env tick entered s schedule trace cost done after)
    (entry : Resources layout ordinary p entered linked s scope)
    (visible : ∀ a, scope.protected a → layout.observed a) :
    ∀ a ∈ trace, a.Within layout.observed := by
  obtain ⟨start,_,events,out,early,fin,rfl,_,_⟩ := h
  obtain ⟨_,body,complete⟩ := fin.run
  obtain ⟨_,run,_⟩ := body.native
  obtain ⟨_,arguments,_⟩ := start.issued.issue.run
  have grants := run.protected_access entry.signer.protectedBytes body.run.2.2.2.2
  intro a ha
  simp only [report,List.mem_append] at ha
  rcases ha with (((earlier | setup) | branch) | signer) | tail
  · exact early.within a earlier
  · exact arguments.within a setup
  · exact start.issued.issue.seen a branch
  · obtain ⟨raw,member,actual⟩ := List.mem_flatMap.mp signer
    obtain ⟨step,executed,listed⟩ := List.mem_flatten.mp member
    have bytes := within_scope (grants step executed raw listed a actual)
    exact fun i hi => visible _ (bytes i hi)
  · exact complete.suffix.within a tail

theorem Execution.race_free
    (h : Execution layout ordinary linked env tick entered s schedule trace cost done after)
    (entry : Resources layout ordinary p entered linked s scope)
    (visible : ∀ a, scope.protected a → layout.observed a) :
    ∀ peer : PeerWrite layout ordinary, ∀ a ∈ trace,
      a.Within (fun address => layout.backing address ≠ peer.physical) :=
  fun peer a ha => observation_disjoint (h.within entry visible a ha) peer

theorem Execution.first_return
    (h : Execution layout ordinary linked env tick entered s schedule trace cost done after)
    (entry : Resources layout ordinary p entered linked s scope)
    (visible : ∀ a, scope.protected a → layout.observed a)
    (apart : ¬ layout.observed (s.reg 1)) :
    done.regs.get? .PC = some (s.reg 1) ∧ ∀ width, 0 < width → Access.fetch (s.reg 1) width ∉ trace := by
  refine ⟨h.post.1.regs.pc.trans (congrArg some h.post.2.2.2.abi.continuation),?_⟩
  intro width positive seen
  have hit := h.within entry visible (.fetch (s.reg 1) width) seen 0 positive
  exact apart (by simpa using hit)

end Discv5.IDSign.RISCV64
