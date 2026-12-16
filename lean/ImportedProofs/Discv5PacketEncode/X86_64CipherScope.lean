import ImportedProofs.Discv5PacketEncode.X86_64CipherPublic
import ImportedProofs.Discv5PacketEncode.Workspace

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline (BorrowScope Region Address)

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame} {image : Address → Prop}
  {base link : Address} {s : X86.Cpu}

section
open Crypto.AES128CTR.X86_64

def maskImage (base p : Address) : Prop :=
  codeBytes base p ∨ (literalRegion base).Contains p

theorem MaskSite.regions (site : MaskSite l f link s) (valid : f.Valid)
    (arch : f.isa = .x86_64) :
    expandKeyRegion s = l.maskingBlock ∧
    ctrCounterRegion s = l.counterBlock ∧
    wrapperInputRegion s 520 = f.plain ∧
    wrapperOutputRegion s 520 = f.masked ∧
    wrapperAllocation s = f.ctr := by
  have h := crypto_stack valid arch s site.stack
  refine ⟨?_,?_,?_,?_,h.2.1⟩
  · rw [expandKeyRegion,site.arg0]
    rfl
  · rw [ctrCounterRegion,site.arg1]
    rfl
  · rw [wrapperInputRegion,site.arg2]
    rfl
  · rw [wrapperOutputRegion,site.arg3]
    rfl

theorem mask_scope (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .x86_64) (loaded : ∀ p, maskImage base p → image p) :
    Delegation (packetScope l f image) (wrapperScope base s 520 520) ∧
    ∀ p, (wrapperScope base s 520 520).exclusive p → ¬(wrapperScope base s 520 520).shared p := by
  obtain ⟨ivIn,_,_,keyIn⟩ := w.valid.cipher_regions
  obtain ⟨arg0,arg1,arg2,arg3,stack⟩ := site.regions w.stack arch
  have owned (p : Address) (hit : (wrapperScope base s 520 520).exclusive p) :
      f.stack.Contains p ∧ ¬f.plain.Contains p := by
    change (wrapperAllocation s).Contains p ∨ (wrapperOutputRegion s 520).Contains p at hit
    rw [stack,arg3] at hit
    exact w.mask_exclusive hit
  have read (p : Address) (h : (wrapperScope base s 520 520).shared p) :
      (packetScope l f image).shared p ∨ l.header.Contains p ∨ f.plain.Contains p := by
    rcases h with key | iv | input | text
    · exact .inl (.inr (.inl (keyIn.2 p (arg0 ▸ key))))
    · exact .inr (.inl (ivIn.2 p (arg1 ▸ iv)))
    · exact .inr (.inr (arg2 ▸ input))
    · exact .inl (.inl (loaded p text))
  refine ⟨⟨?_,fun p h => .inl (owned p h).1⟩,?_⟩
  · rintro p (shared | write)
    · rcases read p shared with shared | head | frame
      · exact .inl shared
      · exact .inr (.inr (.inl head))
      · exact .inr (.inl ((w.stack.area_address 2).2.2 p frame))
    · exact .inr (.inl (owned p write).1)
  · intro p write shared
    obtain ⟨inside,apart⟩ := owned p write
    rcases read p shared with hit | hit | hit
    · exact w.stack_shared p inside hit
    · exact w.stack_header p inside hit
    · exact apart hit

end

section
open Crypto.AES128GCMAE.X86_64

def sealImage (base p : Address) : Prop :=
  (Crypto.AES128CTR.X86_64.literalRegion (aesBase base)).Contains p ∨
    ∃ r, (imageRegion base r).Contains p

theorem SealSite.regions (site : SealSite l f link s) (valid : f.Valid)
    (arch : f.isa = .x86_64) :
    keyBuffer s = l.secret ∧
    ivBuffer s = l.nonceBlock ∧
    inputBuffer s l.message.bytes = l.message ∧
    aadBuffer s 536 = l.output ∧
    outputBuffer s 1304 = f.ciphertext ∧
    callStack s = f.gcm ∧ returnSlot s = f.childLink := by
  have h := crypto_stack valid arch s site.stack
  refine ⟨?_,?_,?_,?_,?_,h.1,h.2.2.2.2⟩
  · rw [keyBuffer,site.arg0]
    rfl
  · rw [ivBuffer,site.arg1]
    rfl
  · rw [inputBuffer,site.arg2]
  · rw [aadBuffer,site.arg3]
    rfl
  · rw [outputBuffer,site.arg4]
    rfl

theorem seal_scope (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .x86_64) (loaded : ∀ p, sealImage base p → image p) :
    Delegation (packetScope l f image) (callScope base s l.message.bytes 536 1304) ∧
    ∀ p, (callScope base s l.message.bytes 536 1304).exclusive p → ¬(callScope base s l.message.bytes 536 1304).shared p := by
  obtain ⟨_,nonceIn,aadIn,_⟩ := w.valid.cipher_regions
  obtain ⟨arg0,arg1,arg2,arg3,arg4,stack,slot⟩ := site.regions w.stack arch
  have owned (p : Address) (hit : (callScope base s l.message.bytes 536 1304).exclusive p) :
      f.stack.Contains p ∧ ¬f.childLink.Contains p := by
    change (callStack s).Contains p ∨ (outputBuffer s 1304).Contains p at hit
    rw [stack,arg4] at hit
    exact w.seal_exclusive hit
  have read (p : Address) (h : (callScope base s l.message.bytes 536 1304).shared p) :
      (packetScope l f image).shared p ∨ l.header.Contains p ∨ f.childLink.Contains p := by
    rcases h with key | nonce | msg | aad | ret | text
    · exact .inl (.inr (.inr (.inl (arg0 ▸ key))))
    · exact .inr (.inl (nonceIn.2 p (arg1 ▸ nonce)))
    · exact .inl (.inr (.inr (.inr (arg2 ▸ msg))))
    · exact .inr (.inl (aadIn.2 p (arg3 ▸ aad)))
    · exact .inr (.inr (slot ▸ ret))
    · exact .inl (.inl (loaded p text))
  refine ⟨⟨?_,fun p h => .inl (owned p h).1⟩,?_⟩
  · rintro p (shared | write)
    · rcases read p shared with shared | head | frame
      · exact .inl shared
      · exact .inr (.inr (.inl head))
      · exact .inr (.inl ((w.stack.area_address 1).2.2 p frame))
    · exact .inr (.inl (owned p write).1)
  · intro p write shared
    obtain ⟨inside,apart⟩ := owned p write
    rcases read p shared with hit | hit | hit
    · exact w.stack_shared p inside hit
    · exact w.stack_header p inside hit
    · exact apart hit

end

end Discv5.PacketEncode.X86_64
