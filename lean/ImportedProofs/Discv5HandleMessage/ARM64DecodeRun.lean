import ImportedProofs.Discv5HandleMessage.ARM64Hold

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1100000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open Crypto.Baseline (Authority)
open Rlp.Baseline (Event SafeTrace)
open OnPong.ARM64 (Returned)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {auth : Authority} {d : SendMessage.Input}
  {size : RLPDecode.Site.admits .message body}

theorem decode_run (v : l.Valid d) (tag : UInt8)
    (data : Prepared l m body s.mem.read8)
    (entry : Rlp.Baseline.Entry Rlp.ARM64.target .decode (decoder l body size).call pl auth s)
    (separate : ∀ q, ProtectedByte l q → ¬pl.stack.Contains q) :
    ∃ t events, Rlp.ARM64.target.run pl auth (fun _ bytes => bytes)
        (2048 * (1 + body.size)) s = some (t,events) ∧
      Returned s t ∧ events.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl auth [] events ∧
      Rlp.ARM64.target.callsAndEffects .decode s events ∧
      Rlp.ARM64.target.timing s events ∧
      Rlp.ARM64.target.disclosures (decoder l body size).call s t events ∧
      Envelope l t.mem body tag (t.readReg64 .x0).toNat (inspect tag body) ∧
      Retained l s.mem t.mem := by
  have keep : Crypto.Baseline.Preserves (pl.footprint (decoder l body size).call)
      (fun _ bytes => bytes) := fun _ _ _ _ => rfl
  obtain ⟨t,events,run,returned,outcome,budget,safe,effect,timing,disclose,_,_⟩ :=
    parser_progress (tag := tag) v data entry keep
  have abi := parser_abi entry keep run returned
  exact ⟨t,events,run,abi,budget,safe,effect,timing,disclose,outcome,
    retained_of_bytes v (fun q hit => parser_frame entry run q (separate q hit) (hit.safe v).2.2)⟩

end Discv5.HandleMessage.ARM64
