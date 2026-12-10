import Proofs.Discv5NodeAddX86_64PlatformSpecial
namespace Discv5.NodeAdd.X86_64
open X86
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem caller_supported : ∀ i ∈ Discv5.NodeAdd.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem endpoint_supported : ∀ i ∈ Discv5.ENREndpoint.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem equal_supported : ∀ i ∈ Discv5.Model.ByteEqual.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem find_supported : ∀ i ∈ Discv5.NodeFind.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem fits_supported : ∀ i ∈ Discv5.IPFits.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem bucket_supported : ∀ i ∈ Discv5.Bucket.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem count_supported : ∀ i ∈ Discv5.Model.NodeCount.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem lan_supported : ∀ i ∈ Discv5.IPLAN.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem prefix_supported : ∀ i ∈ Discv5.Model.PrefixEqual.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem distance_supported : ∀ i ∈ Discv5.LogDistance.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem zero_supported : ∀ i ∈ Discv5.Zero.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem copy_supported : ∀ i ∈ Discv5.Copy.X86_64.instructions, platformSupported i = true := by decide +kernel
theorem supported_platform (s : Cpu) (i : Instr) (supported : platformSupported i = true)
    (live : s.ms = none) (clear : s.flags.df = false) :
    platformState (step i s) = platformState s := by
  simp only [platformSupported, Bool.or_eq_true, decide_eq_true_eq] at supported
  rcases supported with (((ordinary | copy) | zero) | scan)
  · simp only [Bool.and_eq_true] at ordinary
    exact ordinary_platform s i ordinary.1
  · subst i; exact copy_platform s live clear
  · subst i; exact zero_platform s live clear
  · subst i; exact bitScan_platform s .rdx .rdx 4

theorem byte_granted_peer_disjoint {g : Grants} {initial : Cpu} {event : Access} {address : Val}
    (grant : ByteGranted g initial event) (outside : PeerOutside initial address) :
    (∀ j < event.length, event.pc + BitVec.ofNat 64 j ≠ address) ∧
    (∀ p n, event.read = some (p,n) → ∀ j < n, p + BitVec.ofNat 64 j ≠ address) ∧
    (∀ p n, event.write = some (p,n) → ∀ j < n, p + BitVec.ofNat 64 j ≠ address) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j fit eq
    obtain ⟨region, member, inside, _⟩ := grant.1 j fit
    exact outside region (by simp [member]) (eq ▸ inside)
  · intro p n read j fit eq
    obtain ⟨region, member, inside, _⟩ := grant.2.1 p n read j fit
    exact outside region (by simp [member]) (eq ▸ inside)
  · intro p n write j fit eq
    obtain ⟨region, member, inside, _⟩ := grant.2.2 p n write j fit
    exact outside region (by simp [member]) (eq ▸ inside)

theorem native_prefix_peer_disjoint {g : Grants} {initial middle : Cpu} {trace : List Access}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial trace middle)
    {address : Val} (outside : PeerOutside initial address) :
    ∀ event ∈ trace,
      (∀ j < event.length, event.pc + BitVec.ofNat 64 j ≠ address) ∧
      (∀ p n, event.read = some (p,n) → ∀ j < n, p + BitVec.ofNat 64 j ≠ address) ∧
      (∀ p n, event.write = some (p,n) → ∀ j < n, p + BitVec.ofNat 64 j ≠ address) := by
  intro event member
  exact byte_granted_peer_disjoint (native_prefix_granted entry path event member) outside

end Discv5.NodeAdd.X86_64
