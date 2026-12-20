import ImportedProofs.Secp256k1Sign.DigestRunARM64
import ImportedProofs.Secp256k1Sign.KeepARM64

namespace Discv5.IDSign.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (BoundedTrace FetchedTrace readVector_octets octets_congr)
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

variable {layout : LinkLayout} {s out : State}

theorem Hashed.prepared (h : Hashed s out) (entry : CallerEntry layout s) :
    AtSigner out.mem (out.readReg64 .x19) (out.sp + 160#64) (inputs s) := by
  rw [h.key, h.sp]
  constructor
  · change _ = (Discv5.IDVerify.ARM64.readVector s.mem (s.readReg64 .x0) 32).toList
    rw [readVector_octets]
    apply octets_congr
    intro i hi
    apply h.outside
    exact fun hp => entry.keySeparate _ ⟨hp, caller_region_contains_offset (callerKey s)
      entry.keyGrant.valid i hi⟩
  · rw [linked_digest]
    exact digest_octets h.digest

def signSetup (out : State) := runDecoded arguments out

private theorem sign_setup (out : State) :
    (signSetup out).pc = out.pc + 12#64 ∧ (signSetup out).status = out.status ∧
      (signSetup out).mem = out.mem := by
  exact ⟨by change out.pc + 4#64 + 4#64 + 4#64 = _; rw [BitVec.add_assoc,BitVec.add_assoc];rfl, rfl, rfl⟩

def signTrace (layout : LinkLayout) (out : State) : List InstructionObservation :=
  decodedEvents arguments out ++ [instructionObservation (Call.sign.instruction layout) (signSetup out)]

theorem Hashed.issued (h : Hashed s out) (entry : CallerEntry layout s) :
    BoundedTrace (program s.pc layout) out (invoke layout out) 4 (prefixScope layout s) ∧
    FetchedTrace (program s.pc layout) out (signTrace layout out) (invoke layout out) := by
  obtain ⟨pos, live, mem⟩ := sign_setup out
  have atCall : (signSetup out).pc = s.pc + BitVec.ofNat 64 Call.sign.offset := by
    rw [pos, h.pc, BitVec.add_assoc]
    rfl
  have loaded := entry.wrapperPreserved h.outside
  have loaded' : (image layout s.pc).CodeLoaded (signSetup out).mem := mem.symm ▸ loaded
  have ready := live.trans h.live
  have checked := (decoded layout).2.2.2.2.2.1
  have before := fragment_bound checked h.pc loaded ready
    (scope := prefixScope layout s) (fun _ hit => .inl (.inl hit))
    (fun e he item hi j hj => .inl (free_decoded arguments out
      (by decide +kernel) e he item hi j hj))
  have physical := fragment_trace checked h.pc loaded ready
  have fetch : ∀ j < 4, (prefixScope layout s).protected ((signSetup out).pc + BitVec.ofNat 64 j) := by
    rw [atCall]
    exact entry.wrapperFetch 0x88 (by decide)
  have jump := call_bound (layout := layout) .sign atCall loaded' ready fetch
  have actual := call_trace (layout := layout) .sign atCall loaded' ready
  have same : invoke layout out = Call.child layout s.pc .sign (signSetup out) := by
    rw [← call_effect layout .sign s.pc _ atCall, invoke, run_append]
    cases layout <;> rfl
  rw [same]
  exact ⟨before.append jump, physical.append actual⟩

theorem CallerEntry.until_signer (entry : CallerEntry layout s) (images : DigestLinked layout s) :
    ∃ out, BoundedTrace (program s.pc layout) s (invoke layout out)
        (817 + 5 + hashInstructionBound + 4) (prefixScope layout s) ∧ Hashed s out ∧
      Dispatched layout s.pc out (invoke layout out) ∧
      AtSigner (invoke layout out).mem ((invoke layout out).readReg64 .x0)
        ((invoke layout out).readReg64 .x1) (inputs s) := by
  obtain ⟨out, prefixRun, h⟩ := entry.hashPayload images
  have args := dispatch layout s.pc out h.pc
  exact ⟨out, prefixRun.append (h.issued entry).1, h, args, arguments_ready args (h.prepared entry)⟩

end Discv5.IDSign.ARM64
