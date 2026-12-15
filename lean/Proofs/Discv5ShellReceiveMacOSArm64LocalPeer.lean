import Proofs.Discv5ShellReceiveMacOSArm64PeerFrame
import Proofs.Discv5ShellReceiveMacOSArm64Linked

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

theorem linked_peer_coverage :
    Linked.words.all (fun word => ((decode word).map supportedKind).getD false) = true :=
  by decide +kernel

theorem linked_supported {word : BitVec 32} {instruction : Instr}
    (member : word ∈ Linked.words) (decoded : decode word = some instruction) :
    supportedKind instruction = true := by
  have found := List.all_eq_true.mp linked_peer_coverage _ member
  rwa [decoded] at found

theorem linked_retirement_commutes (program : Program) (s : State) (a : Address) (b : BitVec 8)
    {word : BitVec 32} {instruction : Instr}
    (member : word ∈ Linked.words) (decoded : decode word = some instruction)
    (reads : ∀ p n, (Discv5.ShellSockaddr.ARM64.observe instruction s).read = some (p, n) →
      Apart a p n)
    (writes : ∀ p n, (Discv5.ShellSockaddr.ARM64.observe instruction s).write = some (p, n) →
      Apart a p n) :
    program.evalInst instruction (patch s a b) = patch (program.evalInst instruction s) a b ∧
      Discv5.ShellSockaddr.ARM64.observe instruction (patch s a b) =
        Discv5.ShellSockaddr.ARM64.observe instruction s :=
  ⟨supported_patch program s a b instruction (linked_supported member decoded) reads writes,
    patch_observe s a b instruction⟩

end Discv5.ShellReceive.MacOS.ARM64
