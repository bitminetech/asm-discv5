import Proofs.Discv5ShellReceiveX86_64WindowsSafety
import Proofs.Discv5ShellSendX86_64LinuxPeerMemory

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)

def Peer (api : APIs) (owner : Cpu) (address : Val) : Prop :=
  (∀ r ∈ linkedCode owner ++ stableData owner ++ ownerWrites owner, ¬r.Contains address) ∧
    address ∉ [api.clock, api.poll, api.receive, api.error, resume owner]

def patch (s : Cpu) (address : Val) (byte : BitVec 8) : Cpu :=
  { s with mem := patchMemory s.mem address byte }

theorem peer_region {api owner address r} (peer : Peer api owner address)
    (member : r ∈ linkedCode owner ++ stableData owner ++ ownerWrites owner)
    (valid : r.Valid) :
    ∀ i < r.size, address ≠ r.base + BitVec.ofNat 64 i := by
  intro i fit equal
  exact peer.1 r member (equal ▸ Discv5.Bucket.X86_64.offset_in valid fit)

theorem peer_read {api owner address g p size} (peer : Peer api owner address)
    (loan : Reads g owner p size) : ∀ i < size, address ≠ p + BitVec.ofNat 64 i := by
  intro i fit equal
  obtain ⟨r, member, inside⟩ := loan.1 i fit
  apply peer.1 r _ (equal ▸ inside)
  simp only [ownerReads, stableData, ownerWrites, List.mem_append, List.mem_cons,
    List.mem_nil_iff, or_false] at member ⊢
  rcases member with (rfl | rfl | rfl | rfl) | iat
  · simp
  · simp
  · simp
  · simp
  · simp [iat]

theorem peer_write {api owner address g p size} (peer : Peer api owner address)
    (loan : Writes g owner p size) : ∀ i < size, address ≠ p + BitVec.ofNat 64 i := by
  intro i fit equal
  obtain ⟨r, member, inside⟩ := loan.1 i fit
  exact peer.1 _ (by simp [member]) (equal ▸ inside)

theorem loaded_patch {s : Cpu} {start address : Val} {text : List UInt8}
    (loaded : Loaded s.mem start text)
    (apart : ∀ i < text.length, address ≠ start + BitVec.ofNat 64 i)
    (byte : BitVec 8) : Loaded (patch s address byte).mem start text := by
  intro i fit
  change (patchMemory s.mem address byte).read _ = _
  rw [patch_outside _ _ _ _ (apart i fit).symm]
  exact loaded i fit

end Discv5.ShellReceive.X86_64.Windows
