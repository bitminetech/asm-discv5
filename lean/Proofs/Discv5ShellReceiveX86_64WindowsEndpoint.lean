import Proofs.Discv5ShellReceiveX86_64WindowsReady
import Equal.Discv5ShellEndpointX86_64Windows

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged spillAddress)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private theorem input_region {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (offset size : Nat)
    (openSlot : offset < 304) (fits : offset + size ≤ 304) :
    let sub : Region := ⟨(stack owner).base + BitVec.ofNat 64 offset, size⟩
    sub.Valid ∧ ∀ a, sub.Contains a → (stack owner).Contains a := by
  have outer := entry.regionsValid (stack owner) (by simp [ownerWrites])
  change (stack owner).base.toNat + 304 ≤ 2^64 at outer
  have address : ((stack owner).base + BitVec.ofNat 64 offset).toNat = (stack owner).base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    exact Nat.mod_eq_of_lt (by omega)
  change ((stack owner).base + BitVec.ofNat 64 offset).toNat + size ≤ 2^64 ∧
    ∀ a : Val, ((stack owner).base + BitVec.ofNat 64 offset).toNat ≤ a.toNat ∧
      a.toNat < ((stack owner).base + BitVec.ofNat 64 offset).toNat + size →
        (stack owner).base.toNat ≤ a.toNat ∧ a.toNat < (stack owner).base.toNat + 304
  rw [address]
  exact ⟨by omega, fun _ h => ⟨by omega, by omega⟩⟩

private theorem output_region {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) :
    let sub : Region := ⟨(event owner).base + 16, 32⟩
    sub.Valid ∧ ∀ a, sub.Contains a → (event owner).Contains a := by
  have outer := entry.regionsValid (event owner) (by simp [ownerWrites])
  change (event owner).base.toNat + 1336 ≤ 2^64 at outer
  have address : ((event owner).base + 16#64).toNat = (event owner).base.toNat + 16 := by
    rw [BitVec.toNat_add]
    change ((event owner).base.toNat + 16) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  change ((event owner).base + 16#64).toNat + 32 ≤ 2^64 ∧
    ∀ a : Val, ((event owner).base + 16#64).toNat ≤ a.toNat ∧
      a.toNat < ((event owner).base + 16#64).toNat + 32 →
        (event owner).base.toNat ≤ a.toNat ∧ a.toNat < (event owner).base.toNat + 1336
  rw [address]
  exact ⟨by omega, fun _ h => ⟨by omega, by omega⟩⟩

theorem endpoint_entry {g api table socket deadline owner child}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner child)
    (live : child.ms = none) (pc : child.rip = endpointPC owner.rip)
    (sp : child.regs.rsp = localBase owner - 8#64)
    (source : child.regs.rdi = localBase owner + 48)
    (output : child.regs.rsi = (event owner).base + 16)
    (link : resume child = owner.rip + 0xc8) :
    Discv5.ShellEndpoint.X86_64.Entry .windows ⟨g.executable, g.readable, g.writable⟩ child := by
  let code : Region := ⟨endpointPC owner.rip, (Discv5.ShellEndpoint.X86_64.image .windows).length⟩
  let wrapper : Region := ⟨owner.rip, body.length⟩
  have codeLinked : code ∈ linkedCode owner := by simp [code, linkedCode]
  have wrapperLinked : wrapper ∈ linkedCode owner := by simp [wrapper, linkedCode, codeRegions]
  have codeValid := entry.regionsValid code (by simp [codeLinked])
  have wrapperValid := entry.regionsValid wrapper (by simp [wrapperLinked])
  have atReturn : wrapper.Contains (resume child) := by
    rw [link]
    exact offset_in wrapperValid (i := 0xc8) (by change 0xc8 < body.length; decide)
  have sourceBase : child.regs.rdi = (stack owner).base + BitVec.ofNat 64 104 := by
    rw [source]
    change owner.regs.rsp - 248#64 + 48#64 = owner.regs.rsp - 304#64 + 104#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stackBase : child.regs.rsp = (stack owner).base + BitVec.ofNat 64 48 := by
    rw [sp]
    change owner.regs.rsp - 248#64 - 8#64 = owner.regs.rsp - 304#64 + 48#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have srcRegion : Discv5.ShellEndpoint.X86_64.inputRegion child =
      ⟨(stack owner).base + BitVec.ofNat 64 104, 24⟩ := by
    change (⟨child.regs.rdi, 24⟩ : Region) = _
    rw [sourceBase]
  have retRegion : Discv5.ShellEndpoint.X86_64.returnSlot child =
      ⟨(stack owner).base + BitVec.ofNat 64 48, 8⟩ := by
    change (⟨child.regs.rsp, 8⟩ : Region) = _
    rw [stackBase]
  have outRegion : Discv5.ShellEndpoint.X86_64.outputRegion child =
      ⟨(event owner).base + 16, 32⟩ := by
    change (⟨child.regs.rsi, 32⟩ : Region) = _
    rw [output]
  have childCode : Discv5.ShellEndpoint.X86_64.code .windows child = code := by
    unfold Discv5.ShellEndpoint.X86_64.code
    rw [pc]
  have separated : ¬code.Contains (resume child) := by
    intro hit
    have after := atReturn.1
    change owner.rip.toNat ≤ (resume child).toNat at after
    have before := hit.2
    change (resume child).toNat < (endpointPC owner.rip).toNat +
      (Discv5.ShellEndpoint.X86_64.image .windows).length at before
    rw [endpointPC, BitVec.toNat_sub_of_le entry.codeRoom] at before
    change (resume child).toNat < owner.rip.toNat - 0x3c0 +
      (Discv5.ShellEndpoint.X86_64.image .windows).length at before
    have room := entry.codeRoom
    have len : (Discv5.ShellEndpoint.X86_64.image .windows).length ≤ 0x3c0 := by decide
    omega
  have direction : child.regs.rsp.toNat % 16 = 8 := by
    rw [sp, localBase, BitVec.sub_sub, BitVec.toNat_sub_of_le (by
      change 256 ≤ owner.regs.rsp.toNat
      have := entry.stackRoom
      omega)]
    have := entry.stackRoom
    have := entry.stackAlignment
    change (owner.regs.rsp.toNat - 256) % 16 = 8
    omega
  obtain ⟨srcValid, srcSubset⟩ := input_region entry 104 24 (by decide) (by decide)
  obtain ⟨retValid, retSubset⟩ := input_region entry 48 8 (by decide) (by decide)
  obtain ⟨outValid, outSubset⟩ := output_region entry
  refine ⟨?_, live, childCode.symm ▸ codeValid, srcRegion.symm ▸ srcValid, outRegion.symm ▸ outValid,
    retRegion.symm ▸ retValid, direction, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Discv5.ShellEndpoint.X86_64.ImageLoaded Discv5.ShellEndpoint.X86_64.memoryImage
    rw [pc]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]
    · intro i hi fit
      simp only [List.getElem_map, List.getElem_range]
      have found : i < (Discv5.ShellEndpoint.X86_64.memoryImage .windows (endpointPC owner.rip) owner.mem).length := by
        simpa [Discv5.ShellEndpoint.X86_64.memoryImage] using fit
      have imageWord := congrArg (fun bytes : List UInt8 => bytes[i]!) entry.endpointLoaded
      change (Discv5.ShellEndpoint.X86_64.memoryImage .windows (endpointPC owner.rip) owner.mem)[i]! =
        (Discv5.ShellEndpoint.X86_64.image .windows)[i]! at imageWord
      rw [getElem!_pos _ i found, getElem!_pos _ i fit] at imageWord
      rw [stable]
      · simpa only [Discv5.ShellEndpoint.X86_64.memoryImage, List.getElem_map, List.getElem_range] using imageWord
      · intro target owned
        exact entry.immutable code (by simp [codeLinked]) target owned _ (offset_in codeValid fit)
  · rw [sp, BitVec.sub_add_cancel]
    have readable := (local_read entry 0 1 (by decide)).2 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using readable.2
  · rw [childCode]
    exact entry.execute code codeLinked
  · rw [srcRegion, retRegion]
    intro a hit
    exact entry.reads _ (by simp) _ (hit.elim (srcSubset a) (retSubset a))
  · rw [outRegion]
    exact fun a hit => entry.writes _ (by simp [ownerWrites]) _ (outSubset a hit)
  · rw [childCode, outRegion]
    exact fun a here there => entry.immutable _ (by simp [codeLinked]) _ (by simp [ownerWrites]) a here (outSubset a there)
  · rw [srcRegion, outRegion]
    exact fun a here there => entry.separate _ (srcSubset a here) (outSubset a there)
  · rw [retRegion, outRegion]
    exact fun a here there => entry.separate _ (retSubset a here) (outSubset a there)
  · rw [childCode]
    exact separated
  · exact (entry.execute wrapper wrapperLinked _ atReturn).2
  · exact (entry.execute wrapper wrapperLinked _ atReturn).1

end Discv5.ShellReceive.X86_64.Windows
