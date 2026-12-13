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

theorem Entry.peer {g api table socket deadline owner address}
    (entry : Entry g api table socket deadline owner) (peer : Peer api owner address)
    (byte : BitVec 8) : Entry g api table socket deadline (patch owner address byte) := by
  have region (r : Region) (member : r ∈ linkedCode owner ++ stableData owner ++ ownerWrites owner) :=
    peer_region peer member (entry.regionsValid r member)
  have readQ (p : Val) (member : (⟨p, 8⟩ : Region) ∈ stableData owner) :
      (patch owner address byte).mem.readSize .q p = owner.mem.readSize .q p :=
    patch_readN _ _ _ _ _ (region ⟨p, 8⟩ (by simp [member]))
  have sameResume : resume (patch owner address byte) = resume owner :=
    readQ _ (by simp [patch, stableData, returnWord])
  have endpoint : Discv5.ShellEndpoint.X86_64.ImageLoaded .windows (endpointPC owner.rip)
      (patch owner address byte).mem := by
    rw [Discv5.ShellEndpoint.X86_64.ImageLoaded, ← entry.endpointLoaded]
    unfold Discv5.ShellEndpoint.X86_64.memoryImage
    apply List.map_congr_left
    intro i member
    have fit := List.mem_range.mp member
    have apart := region ⟨endpointPC owner.rip, (Discv5.ShellEndpoint.X86_64.image .windows).length⟩
      (by simp [linkedCode]) i fit
    exact congrArg UInt8.ofBitVec (patch_outside _ _ _ _ apart.symm)
  refine { entry with
    wrapper := loaded_patch entry.wrapper (region ⟨owner.rip, body.length⟩
      (by simp [linkedCode, codeRegions])) byte
    pollThunkLoaded := loaded_patch entry.pollThunkLoaded (region ⟨pollPC owner.rip, 6⟩
      (by simp [linkedCode, codeRegions])) byte
    receiveThunkLoaded := loaded_patch entry.receiveThunkLoaded (region ⟨receivePC owner.rip, 6⟩
      (by simp [linkedCode, codeRegions])) byte
    errorThunkLoaded := loaded_patch entry.errorThunkLoaded (region ⟨errorPC owner.rip, 6⟩
      (by simp [linkedCode, codeRegions])) byte
    clockLoaded := loaded_patch entry.clockLoaded (region (Discv5.ShellNow.X86_64.Windows.text
      (clockPC owner.rip)) (by simp [linkedCode])) byte
    clockThunkLoaded := loaded_patch entry.clockThunkLoaded
      (region (Discv5.ShellNow.X86_64.Windows.importCode (clockPC owner.rip)) (by simp [linkedCode])) byte
    endpointLoaded := endpoint
    clockIAT := (readQ _ (by simp [patch, stableData, Discv5.ShellNow.X86_64.Windows.importSlot])).trans entry.clockIAT
    pollIAT := (readQ _ (by simp [patch, stableData, iatRegions])).trans entry.pollIAT
    receiveIAT := (readQ _ (by simp [patch, stableData, iatRegions])).trans entry.receiveIAT
    errorIAT := (readQ _ (by simp [patch, stableData, iatRegions])).trans entry.errorIAT
    apiCode := by simpa only [sameResume] using entry.apiCode
    apiApart := by simpa only [sameResume] using entry.apiApart
    resumeOutside := by simpa only [sameResume] using entry.resumeOutside
    executableStable := by simpa only [sameResume] using entry.executableStable
    descriptor := ?_
    deadline := (readQ _ (by simp [patch, stableData, deadlineWord])).trans entry.deadline }
  have sameContext : (patchMemory owner.mem address byte).readN owner.regs.rdi 8 =
      owner.mem.readN owner.regs.rdi 8 :=
    patch_readN _ _ _ _ 8 (fun i fit => region (context owner)
      (by simp [stableData]) i (by change i < 64; omega))
  exact sameContext.trans entry.descriptor

end Discv5.ShellReceive.X86_64.Windows
